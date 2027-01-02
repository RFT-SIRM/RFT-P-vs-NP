# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Deterministic machine, tape-update, transition, and terminal-run model built in Lean |
| R2 | Polynomial time, deterministic P, and complement closure | COMPLETE | P definition and P-complement theorem passed Lean CI |
| R3 | Nondeterministic model, exact paths, and P subset NP | COMPLETE | Finite-branch NTM, path existence, deterministic embedding, and P_subset_NP passed CI on a60dfd6 |
| R4 | NP certificate/verifier characterization | IN_PROGRESS | The functional verifier and polynomial witness encoding are formalized. The canonical one-tape run reads and decodes the first fixed-width witness symbol, reaches `.checkCertificateAction` at the unique `workHead`, and now proves that the checked simulated state and scanned work symbol equal `M.initialConfig input`, including the empty-input case. The functional NTM verifier separately proves that an accepted canonical certificate with first symbol `some action` uses a transition in `M.transition` and has a nonterminal initial state. The two results are composed to execute the first physical one-tape transition locally. It is joined to the bounded run from the initial tape. Replay of an arbitrary block and of a stop block at any stage is proved, and by induction the structured run accepts every canonical input whose certificate replay ends in the accepting state. The converse direction is proved as well: malformed, truncated and empty witnesses are rejected or accepted correctly, so on canonical inputs the compiled one-tape machine accepts exactly when the functional verifier does. The immediate next step is a polynomial transition bound. |
| R5 | Polynomial-time reductions, SAT encoding, Cook-Levin | NOT_STARTED | NP-completeness and P=NP iff SAT in P |
| R6 | Relativization / natural proofs / algebrization audit | NOT_STARTED | Source-pinned barrier matrix |
| R7 | Candidate route selection | NOT_STARTED | One proof-critical target and dependency graph |
| R8 | Exact computational prototypes | NOT_STARTED | Bounded certificates and scope |
| R9 | Lean formalization of new critical lemmas | NOT_STARTED | Kernel-checked theorem chain |
| R10 | Independent reproduction and closeout | NOT_STARTED | Clean build, axiom audit, external review |

## Immediate order

1. **COMPLETE:** Encode each finite NTM path symbol by an injective fixed-width Boolean block.
2. **COMPLETE:** Prove the exact block width q + g + 4 and a polynomial bound on total witness bits.
3. **COMPLETE:** Add a total decoder for structured fixed-width blocks, reject malformed encodings, and prove verifier soundness/equivalence with accepting NTM paths.
4. **COMPLETE:** Flatten the block certificate into `List Bool`; parse fixed-width blocks with an exact-length prefix decoder; prove flat verifier soundness, accepting-path equivalence, and polynomial witness-size bounds.
5. **COMPLETE:** Define and prove the round trip for the self-delimiting single-string encoding `1^|x| 0 x w`; prove that a time-independent functional verifier accepts exactly the instances with an accepting NTM path, and that accepted encoded witnesses have polynomial length.
6. **COMPLETE:** Define the finite-control one-tape DTM candidate, prove its local step/run simulation against the structured verifier program, formalize the arithmetic head/cursor separation bound, and prove that the unique core-marker layout is preserved by tape-preserving scan phases.
7. **PARTIAL — canonical input copy, first-block read/decoding, arrival at the action-check phase, and physical state/work transfer complete:** The canonical `encodeInputWitness` run is traced through initialization, input copying (including the empty-input branch), witness-cursor handoff, first-block read, and the bounded scan to `.checkCertificateAction`. `CanonicalFirstBlockDecode` proves at that physical endpoint that `simulatedState` and the scanned work symbol equal the initial NTM configuration. The proof carries work-track preservation across marker/cursor changes and block reads; the initial suffix blank invariant covers the empty-suffix case. Separately, `verifyEncodedInputWitness_firstAction_valid` proves that an accepted canonical path certificate with first symbol `some action` uses an enabled NTM transition. These two results are composed for the two local update steps (item 8). A stop symbol is decoded as `none`, not accepted; both directions of acceptance for arbitrary certificates and malformed/truncated/empty-witness behavior are now proved on canonical inputs; the polynomial transition bound remains open.
8. **PARTIAL:** `decodedFirstAction_executes` applies the first decoded action in two one-tape steps at the action-check configuration. `run_encodedInputWitness_executesFirstAction` joins them to one bounded run from the initial tape. `run_encodedInputWitness_returnsAfterFirstAction` returns to the witness cursor. Arbitrary blocks are handled by `run_replayActionBlock` and `run_replayStopBlock`.
9. Establish a global phase-indexed marker/sign invariant, including the physical work-head/raw-cursor ordering during block validation and head transfer.
10. Prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
11. Prove a polynomial transition-time bound, including initialization, tape scans, block parsing, and path replay.
12. Establish the polynomial-time deterministic-verifier / NTM characterization for the selected machine model; then formalize reductions and SAT / Cook-Levin.
13. Audit known barriers before selecting one proof-critical route.
14. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
