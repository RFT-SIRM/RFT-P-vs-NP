# Research programme

## Phase 0 — Source and environment freeze

Repository charter; pinned Lean/Mathlib toolchain; pinned optional ARITHION release; literature map and claim ledger; CI for documentation integrity, Python checks, Lean build, and axiom reporting.

**Exit condition:** clean build and machine-readable snapshot of source pins.

## Phase 1 — Complexity foundations

Formalize finite binary strings and language predicates; deterministic and nondeterministic machine configurations; transition semantics and bounded execution traces; polynomial resource bounds; deciders and acceptance predicates; deterministic polynomial-time languages. Prove elementary closure properties used later.

**Exit condition:** P has a precise Lean definition and the supporting machine semantics are checked.

## Phase 2 — NP and the verifier theorem

Formalize nondeterministic polynomial-time acceptance and deterministic certificate verification. Prove both directions of the equivalence, including witness-length and runtime bounds. Then prove P is a subset of NP.

**Exit condition:** standard P and NP definitions are fixed and the verifier characterization is kernel-checked.

## Phase 3 — SAT and Cook–Levin

Define a canonical formula encoding and satisfiability predicate. Prove well-formedness and evaluation semantics; SAT belongs to NP; Cook–Levin reduction from an arbitrary NP language; two-way correctness; polynomial output-size and construction-time bounds; and P = NP iff SAT belongs to P.

**Exit condition:** NP-completeness is checked under the project’s own encodings.

## Phase 4 — Known-barrier audit

Create theorem-level records for relativization (Baker–Gill–Solovay), natural proofs (Razborov–Rudich), algebrization (Aaronson–Wigderson), and lower bounds relevant to the selected route. For each candidate proof idea, record which barrier it avoids and why. Do not classify a method by intuition alone.

**Exit condition:** a source-pinned barrier matrix rules out known insufficient proof patterns without claiming that the barriers make the problem impossible.

## Phase 5 — Candidate route selection

Evaluate circuit complexity, proof complexity, communication complexity, algebraic methods, and direct algorithms against: implication to SAT not in P or SAT in P; unrestricted versus restricted model; known barriers; exactness; complete classical proof feasibility; formalizability; absence of circular assumptions.

Select one proof-critical direction for the first implementation.

**Exit condition:** one target theorem, complete dependency graph, explicit open lemmas, and reasoned rejection of weaker alternatives.

## Phase 6 — Exact computational support

Use ARITHION only for workloads within its implemented semantics: exact finite arithmetic and matrices; finite combinatorial data and bounded enumeration with precise encodings; canonical finite certificates that can be independently replayed.

If Boolean-circuit or SAT-specific APIs are absent from the pinned release, specify and test a narrow adapter or extension. Do not interpret a rational-equality proof kernel as a general SAT or complexity proof checker.

Every experiment records finite range, encoding, algorithm, exactness, certificate, and non-implications. Finite experiments can refute conjectured lemmas, not prove asymptotic lower bounds by extrapolation.

**Exit condition:** every computation is reproducible and its mathematical role explicit.

## Phase 7 — Formal proof and independent review

Translate the complete critical argument into Lean. Preserve definitions, assumptions, reductions, and polynomial bounds. Audit imported declarations, axioms, and classical dependencies. Reproduce from a clean checkout; compare Lean and human-readable proof line by line.

**Exit condition:** a complete checked proof of one side, source/dependency audit, and independent review package. If no proof is found, publish only verified partial results and keep the main question open.
