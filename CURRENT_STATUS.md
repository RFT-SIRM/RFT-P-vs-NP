# Current status

**Snapshot date:** 28 December 2026

## Repository state

The framework has been initialized from an empty repository. The initial formal source defines only finite binary input strings, decision languages as predicates on those strings, and the language-complement operation.

It does not yet define deterministic or nondeterministic Turing machines, polynomial time, P, NP, verifiers, reductions, SAT, or Cook–Levin.

## Research state

- P versus NP is listed as unsolved by the Clay Mathematics Institute.
- No proof of P = NP or P != NP is claimed by this repository.
- ARITHION v0.2.1 is pinned as optional finite exact-computation tooling; it is not integrated into a P/NP-specific computation.
- The literature map records principal barriers, but the source-by-source theorem audit has not started.
- Candidate proof routes have not been selected.

## Verification state

The first CI run for the scaffold has not yet been recorded. Do not describe this framework as CI-verified until the exact commit's Python and Lean jobs complete successfully.

## Next task

Freeze and formalize machine semantics and polynomial resource bounds. Do not begin a speculative lower-bound proof before P, NP, and the verifier characterization have precise definitions.
