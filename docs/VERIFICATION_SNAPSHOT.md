# Verification snapshot — deterministic model and P

**Verified source commit:** `58004d6b785bc61404b2498bb9a83fdd6dd51db4`

**GitHub Actions:** [run 52367501595](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52367501595)

## CI result

| Job | Result |
|---|---|
| Lean formal foundation | SUCCESS |
| Project integrity — Python 3.11 | SUCCESS |
| Project integrity — Python 3.13 | SUCCESS |

The Lean job used the pinned Lean 4.37.1 toolchain and pinned Mathlib revision from `lake-manifest.json`. It completed:

- `lake build RFTPvsNP`
- `lake env lean RFTPvsNP/AxiomAudit.lean`

## Axiom audit output

The selected declaration audit reported:

| Declaration | Reported dependencies |
|---|---|
| `RFTPvsNP.languageComplement` | none |
| `RFTPvsNP.run_stays_terminal` | `propext` |
| `RFTPvsNP.mem_P_iff` | `propext`, `Classical.choice` |

These are the exact outputs of the configured Lean audit. They do not imply that every future theorem or the entire project has the same dependency profile.

## Verified scope

The build establishes that the selected declarations compile in the pinned environment. It does not establish a P-versus-NP separation, SAT lower bound, Cook–Levin theorem, or polynomial-time equivalence between this one-tape model and another machine convention.
