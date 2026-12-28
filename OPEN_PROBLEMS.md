# Open problems and proof obligations

## NTM certificate and verifier characterization

1. Define a canonical finite encoding of each NTM branch choice.
2. Prove that every accepting computation path has a certificate whose bit length is polynomial in the input length.
3. Define a deterministic verifier for the path certificate in the same machine model.
4. Prove that the verifier accepts exactly valid accepting-path certificates.
5. Give a polynomial runtime bound for that verifier, including tape encoding and certificate parsing.
6. Prove the converse: every polynomially bounded deterministic certificate verifier induces a polynomial-time NTM.
7. Prove both directions of the verifier characterization of NP.

## Machine-model robustness

8. Prove polynomial-time equivalence with a standard multi-tape Turing-machine convention, or pin and audit an established theorem with exact hypotheses.

## Reductions and SAT baseline

9. Fix a canonical Boolean formula grammar and binary encoding.
10. Prove SAT belongs to NP under that encoding.
11. Formalize polynomial-time many-one reductions with two-way correctness and explicit output/runtime bounds.
12. Formalize Cook-Levin and its polynomial construction bound.
13. Prove P = NP iff SAT belongs to P using the project definitions.

## Lower-bound route

14. Complete source-level audits of relativization, natural proofs, and algebrization.
15. Identify a theorem-level target strong enough to imply SAT is not in P.
16. Explain why the target is not merely a lower bound for a restricted circuit class.
17. Show that the candidate argument has no circular assumption or hidden polynomial-time algorithm.

## Computational support

18. Identify which finite objects fit ARITHION v0.2.1.
19. If Boolean-circuit or SAT-specific support is needed, specify the smallest extension and independent verifier.
20. Define finite certificate format and replay command before running large experiments.
21. State the finite boundary of every calculation.

## Final proof

22. Assemble the complete implication chain to P = NP or P != NP.
23. Formalize every proof-critical step or justify every external theorem.
24. Audit imported theorems, axioms, and encoding conventions.
25. Reproduce from a clean environment and obtain independent expert review.
