# Current status

**Snapshot date:** 28 December 2026

## Verified baseline

The deterministic machine, P definition, and complement-closure result are at commit e9b1faf42310d7f0ee144a1749601d58280b65db. [GitHub Actions run 52369745768](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52369745768) passed all three jobs:

- Lean formal foundation — success.
- Python 3.11 integrity tests — success.
- Python 3.13 integrity tests — success.

The Lean job built RFTPvsNP and executed the axiom audit.

## Formal model

The Lean source contains binary inputs and languages; a deterministic one-tape machine with a finite state/alphabet, two-sided tape, and partial deterministic transitions; explicit blank/zero/one input symbols; tape-update laws; bounded execution; a polynomial time-bound predicate; a decider contract; P relative to this model; and a proof that this P is closed under language complement.

The complement theorem swaps accepting and rejecting states. The transition run and polynomial time bound remain unchanged. This is a standard closure property, not a separation result.

## Axiom audit

The exact CI output for selected declarations is:

- languageComplement: no axioms.
- run_stays_terminal: propext.
- mem_P_iff: propext, Classical.choice.
- reject_iff_not_accept: no axioms.
- decidesWithin_complement: propext, Classical.choice.
- InP_complement: propext, Classical.choice.
- P_complement_closed: propext, Classical.choice.

These dependencies are recorded; the development is not described as axiom-free.

## Research state

- No proof of P = NP or P != NP is claimed.
- ARITHION v0.2.1 is pinned as optional exact finite-computation tooling; no P/NP-specific adapter is claimed.
- The literature map is a starting bibliography; theorem-level source audits remain open.
- Nondeterministic computation, verifier equivalence, polynomial reductions, SAT, and Cook-Levin remain open.

## Next formal task

Formalize finite-branching nondeterministic computation with a polynomial bound applying to every computation path. Then prove both directions of the equivalence with polynomial-time certificate verification.
