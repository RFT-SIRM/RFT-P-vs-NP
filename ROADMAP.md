# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Deterministic machine, tape-update, transition, and terminal-run model built in Lean |
| R2 | Polynomial time, deterministic P, and complement closure | COMPLETE | P definition and P-complement theorem passed Lean CI |
| R3 | Nondeterministic model, exact paths, and P subset NP | COMPLETE | Finite-branch NTM, path existence, deterministic embedding, and P_subset_NP passed CI on a60dfd6 |
| R4 | NP certificate/verifier characterization | IN_PROGRESS | The functional verifier and polynomial witness encoding are formalized. The one-tape DTM candidate has local step/run simulation. The canonical `encodeInputWitness` run reaches `.copyInput`; the finite-list copy theorem is instantiated for nonempty input with `tailLength = |input| - 1`, while empty input takes the direct `.prefixEnd` transition. The actual run then reaches `.seekDataCursorForWitness` and `.readCertificateBlock`; the latter is reached after an exact `|input| + 1`-step cursor scan, with unique `rawCursor` at `2|input| + 1`, global absence of `dataCursor`, preservation of `origin`/`workHead`, and every `witness[i]` unchanged on the raw track. The finite-control block accumulator now has kernel-checked sufficient-capacity and consecutive-storage lemmas. Still required: establish pristine block-control fields on the reached canonical state, instantiate fixed-width block reading and decoding there, prove valid-action checks and malformed/truncated-witness rejection, establish phase-indexed marker/sign and physical cursor/head invariants, prove end-to-end one-tape DTM acceptance equivalence, and prove a polynomial transition bound. |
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
7. **PARTIAL — canonical input copy and witness-cursor handoff complete; block-buffer capacity/storage complete; canonical block read remains:** The raw initial configuration has no `origin`, `dataCursor`, or `workHead` markers, and global pre-origin absence is preserved by every successful bounded run. For canonical `encodeInputWitness input witness`, the verifier reaches `.setDataOrigin`, initializes unique core markers, and reaches `.copyInput` at head zero with unique `prefixCursor` at zero, unique `.prefixEnd` at `|input|`, and the complete raw payload `input ++ witness` preserved. The finite-list theorem `run_copyInput_list` is instantiated on this actual state: for nonempty input it copies `|input|` bits in exactly `|input| * (2 * (|input| - 1) + 7)` steps with `tailLength = |input| - 1`; for empty input the zero-length copy is followed by the direct `.prefixEnd` transition. The canonical run reaches `.seekDataCursorForWitness`, then `.readCertificateBlock` after exactly `|input| + 1` steps. At that state, `rawCursor` is unique at `2|input| + 1`, `dataCursor` is absent globally, `origin` and `workHead` are preserved, and all witness bits remain at `2|input| + 1 + i`. The complete raw-value track is proved unchanged across the cursor scan. `VerifierControlState.consumeBlockBits_succeeds` proves successful consumption whenever the bit list fits the remaining block width; `VerifierControlState.consumeBlockBits_stores` proves exact consecutive buffer positions for every successful consume. Preserve the empty-witness case explicitly. Remaining work: establish the canonical read state's initial block-control fields, instantiate `run_readCertificateBlock_bits`, relate the filled buffer to the encoded NTM action, establish the phase-indexed side-of-origin/cursor-separation invariants, prove end-to-end DTM acceptance equivalence, and prove polynomial runtime.
8. Establish the canonical `.readCertificateBlock` control state (`blockOffset = 0`, zeroed buffer, initial simulated state, and nonnegative-side flag); instantiate the fixed-width reader using the capacity/storage lemmas, connect the filled buffer to the encoded action, and prove decoded-action validity plus malformed/truncated/empty-witness rejection.
9. Establish a global phase-indexed marker/sign invariant, including the physical work-head/raw-cursor ordering during block validation and head transfer.
10. Prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
11. Prove a polynomial transition-time bound, including initialization, tape scans, block parsing, and path replay.
12. Establish the polynomial-time deterministic-verifier / NTM characterization for the selected machine model; then formalize reductions and SAT / Cook-Levin.
13. Audit known barriers before selecting one proof-critical route.
14. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
