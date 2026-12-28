# Current status

**Snapshot date:** 28 December 2026

## Verified source and CI baseline

The current formal foundation is at commit a60dfd69a0fa0bfa7fbfc4fe7a8b0a95cdbf1882. [GitHub Actions run 52373280730](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52373280730) passed all three jobs:

- Lean formal foundation — success.
- Python 3.11 integrity tests — success.
- Python 3.13 integrity tests — success.

The Lean job built RFTPvsNP and ran RFTPvsNP/AxiomAudit.lean.

## Formal model

The Lean source contains:

- binary inputs and decision languages;
- a deterministic one-tape Turing-machine model with a two-sided tape;
- bounded execution, polynomial time bounds, a decider contract, and P;
- local tape-update and terminal-run lemmas;
- closure of the selected P class under language complement;
- finite-branching nondeterministic one-tape machines;
- exact-length NTM computation paths and a proof that a path exists for every finite budget;
- an all-path terminality contract and existential acceptance defining NP;
- an embedding of each DTM into a singleton-branch NTM;
- a proof that every path of this deterministic embedding agrees with the original DTM run;
- the theorem P_subset_NP.

The inclusion P subset NP is a formal baseline theorem. It is not a proof of P = NP or P != NP.

## Axiom audit

The exact CI output for selected declarations is:

- languageComplement: no axioms.
- run_stays_terminal: propext.
- mem_P_iff: propext, Classical.choice.
- reject_iff_not_accept: no axioms.
- decidesWithin_complement: propext, Classical.choice.
- InP_complement: propext, Classical.choice.
- P_complement_closed: propext, Classical.choice.
- NTM.nextConfigurations_nonempty: propext, Classical.choice, Quot.sound.
- NTM.exists_path: propext, Classical.choice, Quot.sound.
- mem_NP_iff: propext, Classical.choice.
- NTMPath.final_eq_dtmRun: propext, Classical.choice, Quot.sound.
- DTM.decidesWithin_asNTM: propext, Classical.choice, Quot.sound.
- P_subset_NP: propext, Classical.choice, Quot.sound.

These dependencies are recorded rather than describing the development as axiom-free.

## What remains open

- The equivalence between the NTM definition of NP and polynomial-time certificate verification.
- A bit-level encoding of path certificates and a proof of its polynomial length.
- A deterministic verifier implementation and proof of its polynomial runtime.
- Polynomial-time many-one reductions, SAT, and Cook-Levin.
- Equivalence with alternative machine conventions, including multi-tape machines.
- The theorem P = NP or P != NP.

ARITHION v0.2.1 remains pinned as optional exact finite-computation tooling; no P/NP-specific adapter is claimed.

## Next formal task

Build a finite certificate encoding of NTM paths. Prove that an accepting path yields a certificate whose bit length is polynomial in the input length. Then formalize a deterministic verifier and prove its runtime bound in the same machine model. Only after both directions are complete will the project claim the standard verifier characterization of NP.
