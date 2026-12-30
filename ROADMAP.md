# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Deterministic machine, tape-update, transition, and terminal-run model built in Lean |
| R2 | Polynomial time, deterministic P, and complement closure | COMPLETE | P definition and P-complement theorem passed Lean CI |
| R3 | Nondeterministic model, exact paths, and P subset NP | COMPLETE | Finite-branch NTM, path existence, deterministic embedding, and P_subset_NP passed CI on a60dfd6 |
| R4 | NP certificate/verifier characterization | IN_PROGRESS | The functional verifier and polynomial witness encoding are formalized. The actual canonical one-tape execution reaches and reads the first fixed-width witness block. `VerifierControlState.bufferedBlock_eq_of_flatten` reconstructs the exact encoded block from the finite-control buffer, while `CanonicalFirstBlockDecode` preserves the full bounded-run chain from the `encodeInputWitness` initial configuration through the read and decoder result. The first symbol of a flattened `choice :: rest` sequence is decoded exactly, including a stop tag as `none`. Still required: reach `.checkCertificateAction` with proven marker/side-bit premises; validate the action against `M.transition`; prove the terminal stop condition; iterate over later blocks with malformed/truncated/empty-witness handling; establish the global phase-indexed marker/sign and physical cursor/head invariants; prove end-to-end one-tape DTM acceptance equivalence; and prove a polynomial transition bound. |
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
7. **PARTIAL — canonical input copy, witness handoff, first-block read, and first-symbol decoding complete; action validation/replay remain:** The actual canonical `encodeInputWitness` execution is exposed as a bounded-run chain through `.setDataOrigin`, marker initialization, return to `.copyInput`, the finite-list input copy (including its empty-input branch), and `.seekDataCursorForWitness`. It reaches `.readCertificateBlock` at the first witness bit, reads a full block in exactly `2 * (q + g + 4)` structured transitions, restores the unique `rawCursor`, preserves every non-raw marker and raw tape value, and enters `.seekOrigin`. Under the exact flattened-prefix premise, `bufferedBlock_eq_of_flatten` reconstructs the corresponding `NTMActionBitBlock`; `run_encodedInputWitness_decodesFirstPathCertificateStep` packages the full canonical run chain and returns the decoded first symbol. A stop symbol is only decoded as `none`; action validation, stop handling, later blocks, and empty/truncated witness behavior remain open.
8. Prove the `.seekOrigin` and `.seekWorkHead` scans reach the actual `.checkCertificateAction` state from the canonical first-block endpoint. For a transition symbol, connect its decoded action to the scanned work symbol and simulated state, establish membership in `M.transition`, and compose the local work-head update. Prove the stop-symbol branch against the terminal-state/no-successor condition. Then compose later block-read cycles and explicitly handle malformed fields, truncated blocks, empty witness, and empty input.
9. Establish a global phase-indexed marker/sign invariant, including the physical work-head/raw-cursor ordering during block validation and head transfer.
10. Prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
11. Prove a polynomial transition-time bound, including initialization, tape scans, block parsing, and path replay.
12. Establish the polynomial-time deterministic-verifier / NTM characterization for the selected machine model; then formalize reductions and SAT / Cook-Levin.
13. Audit known barriers before selecting one proof-critical route.
14. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
