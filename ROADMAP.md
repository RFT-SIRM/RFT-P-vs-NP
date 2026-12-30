# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Deterministic machine, tape-update, transition, and terminal-run model built in Lean |
| R2 | Polynomial time, deterministic P, and complement closure | COMPLETE | P definition and P-complement theorem passed Lean CI |
| R3 | Nondeterministic model, exact paths, and P subset NP | COMPLETE | Finite-branch NTM, path existence, deterministic embedding, and P_subset_NP passed CI on a60dfd6 |
| R4 | NP certificate/verifier characterization | IN_PROGRESS | The functional verifier and polynomial witness encoding are formalized. The canonical one-tape execution reaches `.readCertificateBlock` with the raw witness track preserved and a pristine finite-control block accumulator. Under the explicit condition `q + g + 4 ≤ |witness|`, `VerifierConfiguration.run_encodedInputWitness_readsFirstBlock` composes the canonical initialization, input-copy and cursor-handoff segments, then reads the first fixed-width block in exactly `2 * (q + g + 4)` structured transitions. It proves exact bit-to-buffer correspondence, unique restoration of `rawCursor`, preservation of all other markers and the complete raw-value track, and transition to `.seekOrigin`. Still required: identify `bufferedBlock` with the flattened certificate block and decode/validate its action or stop symbol; iterate over all blocks with explicit malformed/truncated/empty-witness handling; establish the global phase-indexed marker/sign and physical cursor/head invariants; prove end-to-end one-tape DTM acceptance equivalence; and prove a polynomial transition bound. |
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
7. **PARTIAL — canonical input copy, witness handoff, and first fixed-width block read complete; decode/replay remains:** The actual canonical `encodeInputWitness` execution is exposed as a bounded-run chain through `.setDataOrigin`, marker initialization, return to `.copyInput`, the instantiated finite-list input copy (including the separate empty-input path), and `.seekDataCursorForWitness`. It reaches `.readCertificateBlock` after exactly `|input| + 1` cursor-scan steps, with unique `rawCursor` at `2|input| + 1`, global absence of `dataCursor`, preserved `origin`/`workHead`, and all witness bits still on the raw track. The initial block accumulator is proved pristine at that canonical read state. If `|witness| ≥ q + g + 4`, the first fixed-width block is then read in exactly `2 * (q + g + 4)` structured transitions. The buffer contains `witness[i]` at every block index, the cursor is restored uniquely at the next cell, all non-raw markers and every raw tape value are preserved, and control enters `.seekOrigin`. This does not yet decode `bufferedBlock` as a valid NTM action or replay subsequent blocks. Empty witness and truncated-first-block behavior remain open.
8. Prove that `VerifierControlState.bufferedBlock` reconstructs the encoded block from the first-block buffer; decode transition and stop symbols, connect decoded actions to `M.transition`, and prove malformed-block rejection. Then compose the next block cycles and the terminal empty-witness rule, retaining empty-input and truncated-witness cases.
9. Establish a global phase-indexed marker/sign invariant, including the physical work-head/raw-cursor ordering during block validation and head transfer.
10. Prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
11. Prove a polynomial transition-time bound, including initialization, tape scans, block parsing, and path replay.
12. Establish the polynomial-time deterministic-verifier / NTM characterization for the selected machine model; then formalize reductions and SAT / Cook-Levin.
13. Audit known barriers before selecting one proof-critical route.
14. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
