# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Deterministic machine, tape-update, transition, and terminal-run model built in Lean |
| R2 | Polynomial time, deterministic P, and complement closure | COMPLETE | P definition and P-complement theorem passed Lean CI |
| R3 | Nondeterministic model, exact paths, and P subset NP | COMPLETE | Finite-branch NTM, path existence, deterministic embedding, and P_subset_NP passed CI on a60dfd6 |
| R4 | NP certificate/verifier characterization | IN_PROGRESS | The functional verifier and polynomial witness encoding are formalized. The canonical one-tape run reads and decodes the first fixed-width witness symbol, then reaches `.checkCertificateAction` at the unique `workHead` marker through the bounded `.seekOrigin`/`.seekWorkHead` scan. Independently, the functional NTM verifier now proves that acceptance of the canonical flat/self-delimiting certificate with first symbol `some action` implies that the action belongs to `M.transition` at the original `M.initialConfig input` and that the initial state is nonterminal. Still required: identify the original NTM state/work symbol with the actual one-tape `.checkCertificateAction` state and scanned work cell; only then apply the local work-head update. The stop-symbol branch, later-block replay, malformed/truncated/empty-witness handling, global phase-indexed marker/sign and physical cursor/head invariants, end-to-end one-tape acceptance equivalence, and polynomial transition bound remain open. |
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
7. **PARTIAL — canonical input copy, first-block read/decoding, and arrival at the action-check phase complete; semantic first-action validity complete at the functional NTM level:** The canonical `encodeInputWitness` run is traced through initialization, the finite-list input copy (including its empty-input branch), and witness-cursor handoff. The run reads and decodes the first fixed-width block and then reaches `.checkCertificateAction` at the unique `workHead` marker. Separately, `verifyEncodedInputWitness_firstAction_valid` proves that an accepted canonical encoded path certificate whose first symbol is `some action` must use an action in `M.transition` at `M.initialConfig input`; a successful path replay cannot hide an invalid first action in later symbols. This semantic result is not yet transferred to the physical one-tape configuration: the equality between the initial NTM tape symbol/state and the scanned work-cell/simulated state at `.checkCertificateAction` remains the immediate next proof obligation. A stop symbol is decoded as `none`, not accepted; action execution, later blocks, and malformed/truncated/empty-witness behavior remain open.
8. Prove that the `.checkCertificateAction` simulated state and scanned work symbol equal the state and scanned symbol of `M.initialConfig input` (including empty input). Then apply the already-proved `verifyEncodedInputWitness_firstAction_valid` result to discharge the local action-membership premise, use `step_checkCertificateAction_clearWorkHead`, and compose `step_advanceWorkHead_restoreWorkHead` to execute and restore the first transition.
9. Establish a global phase-indexed marker/sign invariant, including the physical work-head/raw-cursor ordering during block validation and head transfer.
10. Prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
11. Prove a polynomial transition-time bound, including initialization, tape scans, block parsing, and path replay.
12. Establish the polynomial-time deterministic-verifier / NTM characterization for the selected machine model; then formalize reductions and SAT / Cook-Levin.
13. Audit known barriers before selecting one proof-critical route.
14. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
