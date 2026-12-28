# Verification snapshot — deterministic and nondeterministic foundations

**Verified source commit:** a60dfd69a0fa0bfa7fbfc4fe7a8b0a95cdbf1882

**GitHub Actions:** [run 52373280730](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52373280730)

## CI result

| Job | Result |
|---|---|
| Lean formal foundation | SUCCESS |
| Project integrity — Python 3.11 | SUCCESS |
| Project integrity — Python 3.13 | SUCCESS |

The Lean job used the pinned Lean 4.37.1 toolchain and pinned Mathlib revision. It completed lake build RFTPvsNP and lake env lean RFTPvsNP/AxiomAudit.lean.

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
| NTM.nextConfigurations_nonempty | propext, Classical.choice, Quot.sound |
| NTM.exists_path | propext, Classical.choice, Quot.sound |
| mem_NP_iff | propext, Classical.choice |
| NTMPath.final_eq_dtmRun | propext, Classical.choice, Quot.sound |
| DTM.decidesWithin_asNTM | propext, Classical.choice, Quot.sound |
| P_subset_NP | propext, Classical.choice, Quot.sound |

These are the exact outputs for the selected declarations. They do not imply that every future theorem or the entire project has the same dependency profile.

## Verified scope

The build validates the deterministic one-tape machine definitions, the polynomial-time decider contract, P complement closure, finite-branching nondeterministic transition/path semantics, and the inclusion P subset NP.

The inclusion is proved by embedding a deterministic machine as an NTM with zero or one transition at each step. All paths then have the same endpoint as the deterministic run.

This does not establish P = NP or P != NP. It does not yet prove the polynomial-time verifier characterization, polynomial-time reductions, SAT, Cook-Levin, or equivalence with alternative machine conventions.
