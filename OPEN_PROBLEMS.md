# Open problems and proof obligations

## Foundations

1. Choose exact deterministic and nondeterministic Turing-machine models.
2. Define configurations, transitions, halting, acceptance, and bounded execution traces.
3. Define polynomial bounds with explicit constants, exponents, and encoding lengths.
4. Prove polynomial-time robustness across standard machine conventions.

## NP characterization

5. Formalize accepting nondeterministic paths and deterministic verifiers.
6. Prove both directions of the polynomial verifier characterization.
7. Handle delimiters, malformed encodings, witness padding, and witness-length bounds.

## SAT baseline

8. Fix a canonical Boolean formula grammar and bit encoding.
9. Prove SAT belongs to NP.
10. Formalize Cook–Levin, including correctness, output-size, and construction-time bounds.
11. Prove P = NP iff SAT belongs to P.

## Lower-bound route

12. Complete source-level audits of relativization, natural proofs, and algebrization.
13. Identify a theorem-level target strong enough to imply SAT is not in P.
14. Explain why the target is not a lower bound for only a restricted circuit class.
15. Show that the candidate argument has no circular assumption or hidden polynomial-time algorithm.

## Computational support

16. Identify which finite objects fit ARITHION v0.2.1.
17. If Boolean-circuit or SAT-specific support is needed, specify the smallest extension and independent verifier.
18. Define finite certificate format and replay command before running large experiments.
19. State the finite boundary of every calculation.

## Final proof

20. Assemble the complete implication chain to P = NP or P != NP.
21. Formalize every proof-critical step or justify every external theorem.
22. Audit imported theorems, axioms, and encoding conventions.
23. Reproduce from a clean environment and obtain independent expert review.
