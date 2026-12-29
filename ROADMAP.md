# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Deterministic machine, tape-update, transition, and terminal-run model built in Lean |
| R2 | Polynomial time, deterministic P, and complement closure | COMPLETE | P definition and P-complement theorem passed Lean CI |
| R3 | Nondeterministic model, exact paths, and P subset NP | COMPLETE | Finite-branch NTM, path existence, deterministic embedding, and P_subset_NP passed CI on a60dfd6 |
| R4 | NP certificate/verifier characterization | IN_PROGRESS | Injective encoding, flat parser, arbitrary-length accepting-path verifier, one-string input/witness format, semantic NTM/functional-verifier equivalence, polynomial witness size, one-tape DTM candidate, local step/run simulation, arithmetic head/cursor separation, conditional scan-phase marker preservation, and global pre-origin marker absence are formalized. The canonical `encodeInputWitness` initial tape reaches `.setDataOrigin` after exactly `2L + |input| + 2` steps, where `L = 2|input| + 1 + |witness|`; the pre-origin invariant supplies global marker absence there, and the next transition creates unique `origin`, `dataCursor`, and `workHead` markers at `|input| + 1`. The delimiter scan preserves the `prefixCursor` marker track, and a conditional `.returnToPrefixCursor` bounded scan reaches `.copyInput` after `distance + 1` steps without modifying the tape. Establishing the marker-layout hypotheses on the actual encoded-input run, proving the `.copyInput` scan to `prefixEnd`, and reaching `.seekDataCursorForWitness`, followed by later transfer hypotheses, phase-indexed marker/sign invariants, end-to-end DTM acceptance equivalence, and polynomial runtime remain |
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
7. **PARTIAL — canonical pre-origin run and marker creation complete; post-origin scan helpers conditional:** The raw initial configuration has no `origin`, `dataCursor`, or `workHead` markers. The four preparatory phases preserve absence at the scanned cell, and induction lifts this to every bounded run. For canonical `encodeInputWitness input witness` of length `L = 2|input| + 1 + |witness|`, the verifier reaches `.setDataOrigin` after exactly `2L + |input| + 2` steps; the global pre-origin invariant proves all three core markers absent at that reached state. The next transition creates unique `origin`, `dataCursor`, and `workHead` markers at `|input| + 1`. The delimiter scan also preserves the `prefixCursor` track pointwise, and `run_returnToPrefixCursor_reaches_copyInput` conditionally proves the backward scan enters `.copyInput` in `distance + 1` steps with no tape changes. Remaining work: export the actual prefix-cursor marker layout from the canonical initial/delimiter scan, transfer it through `.setDataOrigin`, and apply the conditional return-scan theorem. Then prove `.copyInput` advances the prefix/data cursors and copies each input bit until `prefixEnd`, entering `.seekDataCursorForWitness`; establish the reachable data-cursor/raw-cursor-absence hypotheses and the phase-indexed side-of-origin/cursor-separation invariants. Preserve the empty input and empty witness cases explicitly.
8. Use the complete marker invariant to prove that the compiled DTM accepts exactly the strings accepted by `NTM.verifyEncodedInputWitness`.
9. Prove a polynomial transition-time bound, including input initialization, tape scans, block parsing, and path replay.
10. Establish the polynomial-time deterministic-verifier / NTM characterization for the selected machine model.
11. Formalize reductions and SAT / Cook-Levin.
12. Audit known barriers before selecting one proof-critical route.
13. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
