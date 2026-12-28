# Verification snapshot — deterministic model, P, and complement closure

**Verified source commit:** e9b1faf42310d7f0ee144a1749601d58280b65db

**GitHub Actions:** [run 52369745768](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52369745768)

## CI result

| Job | Result |
|---|---|
| Lean formal foundation | SUCCESS |
| Project integrity — Python 3.11 | SUCCESS |
| Project integrity — Python 3.13 | SUCCESS |

The Lean job used the pinned Lean 4.37.1 toolchain and the pinned Mathlib revision from lake-manifest.json. It completed lake build RFTPvsNP and lake env lean RFTPvsNP/AxiomAudit.lean.

## Axiom audit output

| Declaration | Reported dependencies |
|---|---|
| languageComplement | none |
| run_stays_terminal | propext |
| mem_P_iff | propext, Classical.choice |
| reject_iff_not_accept | none |
| decidesWithin_complement | propext, Classical.choice |
| InP_complement | propext, Classical.choice |
| P_complement_closed | propext, Classical.choice |

These are the exact outputs for the selected declarations. They do not imply that every future theorem or the entire project has the same dependency profile.

## Verified scope

The build validates the deterministic one-tape machine definitions, the polynomial-time decider contract, and the theorem that the defined class P is closed under language complement. The latter is proved by swapping accepting and rejecting states without changing the transition run or time bound.

This does not establish P = NP or P != NP. It does not yet formalize nondeterministic polynomial time, the verifier characterization, SAT, Cook-Levin, or equivalence with alternative machine conventions.
