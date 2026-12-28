# Current status

**Snapshot date:** 28 December 2026

## Verified repository baseline

The deterministic formalization commit `58004d6b785bc61404b2498bb9a83fdd6dd51db4` passed all three jobs in [GitHub Actions run 52367501595](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52367501595):

- Lean formal foundation — success.
- Python 3.11 integrity tests — success.
- Python 3.13 integrity tests — success.

The Lean job built `RFTPvsNP` and executed `RFTPvsNP/AxiomAudit.lean`.

## Formal model

The Lean source contains:

- finite binary input strings and decision languages;
- a deterministic one-tape machine with finite state and alphabet types;
- a two-sided tape indexed by integers;
- explicit blank, zero, and one input symbols;
- a partial deterministic transition function and distinct terminal accept/reject states;
- configuration update laws for writing the scanned cell, preserving other cells, and moving the head;
- bounded execution and a theorem that terminal configurations remain fixed;
- a polynomial time-bound predicate;
- a decider contract and the definition of P relative to this machine model.

The definition of P is formalized. The local semantics and selected helper theorems compile. This is not a proof of P != NP, a definition of NP, or a theorem about SAT.

## Axiom audit

The exact Lean CI output for the selected declarations is:

- `RFTPvsNP.languageComplement`: no axioms.
- `RFTPvsNP.run_stays_terminal`: `propext`.
- `RFTPvsNP.mem_P_iff`: `propext`, `Classical.choice`.

These dependencies are recorded rather than described as axiom-free. The audited theorems are definitions and local semantics lemmas; they do not resolve the target problem.

## Research state

- No proof of P = NP or P != NP is claimed.
- ARITHION v0.2.1 is pinned as optional finite exact-computation tooling; no P/NP-specific adapter is claimed.
- The literature map is a starting bibliography; theorem-level source audits remain open.
- Nondeterministic computation, verifier equivalence, polynomial reductions, SAT, and Cook–Levin remain open.

## Next formal task

Formalize nondeterministic computation using explicit finite branching and a polynomial bound applying to every computation path. Then prove, in both directions, the equivalence between this machine definition of NP and polynomial-time certificate verification.
