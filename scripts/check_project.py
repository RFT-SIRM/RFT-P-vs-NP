from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_STATUSES = {
    "OPEN_PROBLEM", "INITIALIZED", "NOT_STARTED", "CONJECTURAL",
    "FINITE_TESTED", "PROVED_CLASSICAL", "FORMALIZED", "BLOCKED",
    "REJECTED", "PINNED_NOT_INTEGRATED",
}
LOCAL_LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
LEAN_FORBIDDEN = re.compile(r"\b(sorry|admit)\b")
ERRORS: list[str] = []


def check_claims() -> None:
    data = json.loads((ROOT / "data" / "claims.json").read_text(encoding="utf-8"))
    if data.get("project") != "RFT-P-vs-NP":
        ERRORS.append("claims registry has an unexpected project name")
    if data.get("overall_status") != "OPEN_PROBLEM":
        ERRORS.append("overall status must remain OPEN_PROBLEM")
    ids: set[str] = set()
    for claim in data.get("claims", []):
        claim_id = claim.get("id")
        status = claim.get("status")
        if not claim_id or claim_id in ids:
            ERRORS.append(f"missing or duplicate claim id: {claim_id!r}")
        ids.add(claim_id)
        if status not in ALLOWED_STATUSES:
            ERRORS.append(f"{claim_id}: unsupported status {status!r}")
    if "PNP-001" not in ids:
        ERRORS.append("the PNP-001 open-problem claim is missing")


def check_local_markdown_links() -> None:
    for markdown in ROOT.rglob("*.md"):
        if any(part.startswith(".") for part in markdown.relative_to(ROOT).parts):
            continue
        content = markdown.read_text(encoding="utf-8")
        for match in LOCAL_LINK.finditer(content):
            target = match.group(1).strip()
            if target.startswith(("https://", "http://", "mailto:", "#")):
                continue
            target = target.split("#", 1)[0]
            if not target:
                continue
            candidate = (markdown.parent / target).resolve()
            if not candidate.exists():
                ERRORS.append(f"{markdown.relative_to(ROOT)}: broken local link {target!r}")


def check_badges() -> None:
    badge_dir = ROOT / "docs" / "badges"
    badges = list(badge_dir.glob("*.svg"))
    if len(badges) != 10:
        ERRORS.append(f"expected 10 project badges, found {len(badges)}")
    for badge in badges:
        content = badge.read_text(encoding="utf-8")
        if "<svg" not in content or "</svg>" not in content:
            ERRORS.append(f"invalid SVG wrapper: {badge.relative_to(ROOT)}")


def check_lean_sources() -> None:
    for lean_file in ROOT.rglob("*.lean"):
        content = lean_file.read_text(encoding="utf-8")
        if LEAN_FORBIDDEN.search(content):
            ERRORS.append(f"unfinished Lean proof marker in {lean_file.relative_to(ROOT)}")


def main() -> int:
    check_claims()
    check_local_markdown_links()
    check_badges()
    check_lean_sources()
    if ERRORS:
        print("Project integrity checks failed:")
        for error in ERRORS:
            print(f"- {error}")
        return 1
    print("Project integrity checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
