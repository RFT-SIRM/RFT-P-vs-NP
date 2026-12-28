# Current status

**Snapshot date:** 28 December 2026

## Repository and verification baseline

The initial scaffold commit bc80604f156f797a2260dc543fedc5fb89900028 passed all three CI jobs: Lean formal foundation, Python 3.11 integrity tests, and Python 3.13 integrity tests.

## Formal model

The current Lean source contains:

- binary input strings and decision languages;
- a deterministic one-tape machine with finite state and alphabet types;
- a two-sided tape indexed by integers;
- explicit blank, zero, and one input symbols;
- a partial deterministic transition function and terminal accept/reject states;
- configuration update laws for writing, preserving other cells, and moving the head;
- bounded execution and a theorem that terminal configurations remain fixed;
- a polynomial time-bound predicate;
- a decider contract and the corresponding definition of P.

This is a formal machine model and a definition of P. It is not a proof of P != NP, a definition of NP, or a theorem about SAT.

## Research state

- No proof of P = NP or P != NP is claimed.
- ARITHION v0.2.1 is pinned as optional finite exact-computation tooling; no P/NP-specific adapter is claimed.
- The literature map is a starting bibliography; theorem-level source audits remain open.
- Nondeterministic computation, verifier equivalence, polynomial reductions, SAT, and Cook–Levin remain open.

## Current verification

The new deterministic-machine commit is undergoing its Lean build and axiom audit. Its Python 3.11 and 3.13 integrity jobs have passed. The deterministic formalization milestone will be promoted after the Lean job succeeds on the exact final commit.

## Next formal task

Define nondeterministic computation paths with a polynomial bound on every path, then formalize deterministic polynomial-time certificate verification and prove the equivalence between the two definitions of NP.
