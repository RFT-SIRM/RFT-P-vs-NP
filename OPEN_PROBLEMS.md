# Open problems and proof obligations

## Nondeterministic model and NP

1. Define a finite nondeterministic transition relation over the same tape/configuration model.
2. Define finite computation paths, path validity, acceptance, and rejection.
3. State and formalize the convention that acceptance is existential over paths while the polynomial time bound applies to every path.
4. Prove that accepting paths can be encoded as polynomially bounded certificates.
5. Prove the converse: every polynomially bounded certificate verifier induces a polynomially bounded nondeterministic machine.
6. Prove the verifier characterization of NP in both directions, including combined-input runtime and witness-length bounds.

## Reductions and SAT baseline

7. Fix a canonical Boolean formula grammar and binary encoding.
8. Prove SAT belongs to NP under that encoding.
9. Formalize polynomial-time many-one reductions with both correctness directions and explicit output/runtime bounds.
10. Formalize Cook–Levin and its polynomial construction bound.
11. Prove P = NP iff SAT belongs to P using the project definitions.

## Lower-bound route

12. Complete source-level audits of relativization, natural proofs, and algebrization.
13. Identify a theorem-level target strong enough to imply SAT is not in P.
14. Explain why the target is not merely a lower bound for a restricted circuit class.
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
