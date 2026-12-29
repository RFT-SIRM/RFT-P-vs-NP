# Open problems and proof obligations

## One-tape DTM realization of the functional verifier

1. Instantiate the proved conditional return scan on the actual canonical encoded-input configuration: export the unique `prefixCursor` at position zero and its absence on cells `1..|input|` from the initial/delimiter scan, transfer those facts through `.setDataOrigin`, and apply `VerifierConfiguration.run_returnToPrefixCursor_reaches_copyInput`. Then prove the `.copyInput` loop advances the prefix/data cursors and copies every instance bit until `prefixEnd`, entering `.seekDataCursorForWitness` at position `|input| + 1`. `run_locateDelimiter_preserves_prefixCursor` already proves that the delimiter scan does not alter this marker track. Handle the empty-input case, where the return scan starts at the prefix cursor and `.copyInput` immediately sees `prefixEnd`.
2. At the reached `.seekDataCursorForWitness` phase, prove that `dataCursor` is unique at the head and `rawCursor` is absent globally, then apply `VerifierConfiguration.step_seekDataCursorForWitness` to establish the unique raw cursor. Continue with the raw-cursor clear/restore and work-head clear/move/restore pairs; prove the phase-indexed relation between `workHeadNegative`, the work-head position, and `origin`, together with strict physical separation from `rawCursor` where required. Handle the empty-witness case and the initial overlap of `origin`/`workHead`/`rawCursor` explicitly.
3. Prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness` using the completed reachable marker invariant.
4. Prove a polynomial upper bound on one-tape DTM transitions, including input initialization, tape scans, block parsing, and path replay.
5. Formalize the converse direction needed for the selected NP verifier characterization: every polynomially bounded deterministic certificate verifier induces a polynomial-time NTM under the project machine conventions.

## Machine-model robustness

6. Prove polynomial-time equivalence with a standard multi-tape Turing-machine convention, or pin and audit an established theorem with exact hypotheses.

## Reductions and SAT baseline

7. Fix a canonical Boolean formula grammar and binary encoding.
8. Prove SAT belongs to NP under that encoding.
9. Formalize polynomial-time many-one reductions with two-way correctness and explicit output/runtime bounds.
10. Formalize Cook-Levin and its polynomial construction bound.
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
