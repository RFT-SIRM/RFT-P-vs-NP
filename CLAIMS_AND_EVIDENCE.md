# Claims and evidence ledger

## Status vocabulary

- OPEN_PROBLEM — the target question remains unresolved.
- INITIALIZED — scaffolding or source declarations exist; clean formal validation is still pending.
- NOT_STARTED — no work completed for the item.
- CONJECTURAL — proposed statement or proof idea without complete proof.
- FINITE_TESTED — reproducible evidence for a stated finite range only.
- PROVED_CLASSICAL — complete human-readable proof with checked hypotheses.
- FORMALIZED — exact formal definition or proposition is represented in Lean and passes the pinned build; the boundary is stated.
- BLOCKED — a named dependency or gap prevents progress.
- REJECTED — conjecture or route was refuted; counterexample or obstruction retained.
- PINNED_NOT_INTEGRATED — dependency revision is fixed, but no adapter or computation is claimed.

## Promotion rules

A script passing, graph looking plausible, solver handling selected inputs, or Lean declaration existing is not sufficient for a mathematical theorem. Evidence must support the exact statement and all quantifiers.

For formal claims record the exact declaration, proposition or definition, hypotheses, imported declarations, axiom audit, and clean build. For finite claims record the exact range and replay command. For classical proofs retain the full proof and source comparison.

## Current ledger

| ID | Claim | Status | Boundary |
|---|---|---|---|
| PNP-001 | Determine whether P equals NP | OPEN_PROBLEM | No resolution is claimed. |
| BASE-001 | Binary input and language base types exist in Lean | FORMALIZED | Base types passed the pinned Lean build on the scaffold baseline. |
| TM-001 | Deterministic one-tape configuration, transition, and bounded-run semantics are defined in Lean | INITIALIZED | Source declarations and local execution laws are committed; clean Lean validation of this extension is pending. |
| P-001 | P is defined via the selected deterministic machine model and polynomial transition bounds | INITIALIZED | Definition is committed; clean Lean validation is pending. No separation or completeness result is claimed. |
| SAT-001 | SAT is NP-complete under the project encoding | NOT_STARTED | Cook–Levin formalization is absent. |
| ARITHION-001 | ARITHION v0.2.1 is pinned as optional tooling | PINNED_NOT_INTEGRATED | No adapter or P/NP theorem is claimed. |
| BARRIER-001 | Known proof barriers are source-audited | NOT_STARTED | Bibliography exists; theorem-level analysis remains open. |
| CIRCUIT-001 | An unrestricted circuit lower bound sufficient for P != NP is proved | NOT_STARTED | No circuit lower bound is claimed. |
