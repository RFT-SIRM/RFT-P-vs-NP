# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Deterministic machine, tape-update, transition, and terminal-run model built in Lean |
| R2 | Polynomial time, deterministic P, and complement closure | COMPLETE | P definition and P-complement theorem passed Lean CI |
| R3 | Nondeterministic model, exact paths, and P subset NP | COMPLETE | Finite-branch NTM, path existence, deterministic embedding, and P_subset_NP passed CI on a60dfd6 |
| R4 | NP certificate/verifier characterization | IN_PROGRESS | Injective encoding, flat parser, arbitrary-length accepting-path verifier, one-string input/witness format, semantic NTM/functional-verifier equivalence, polynomial witness size, a one-tape DTM candidate, local step/run simulation, arithmetic head/cursor separation, conditional scan-phase marker preservation, initial core-marker absence, a local pre-origin non-creation theorem, two local initialization transfers, and local raw-/work-head transfer pairs are formalized; global pre-origin/reachable-layout establishment, a global marker/sign invariant and physical cursor/work-head separation, end-to-end DTM acceptance equivalence, and polynomial runtime remain |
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
7. **PARTIAL:** The raw initial configuration is proved to have no `origin`, `dataCursor`, or `workHead` markers, and a local control-program lemma proves that the four preparatory phases do not create those markers at the scanned cell when they are absent there. The `.setDataOrigin` / `.seekDataCursorForWitness` initialization transfers, the `.readCertificateBlock` / `.setRawCursorAfterRead` raw-cursor pair, and the `.checkCertificateAction` / `.advanceWorkHead` work-head pair are also kernel-checked. Still prove the global pre-origin absence invariant across whole configurations and derive the `.setDataOrigin` preconditions from the initial configuration; then establish all remaining transfer hypotheses, the global side-of-origin invariant for `workHeadNegative`, and a phase-indexed invariant proving `workHead < rawCursor` through every transfer. Handle the zero-length instance explicitly: the initial raw cursor may coincide with `origin` and `workHead`; an empty witness terminates without seeking the work head, while a nonempty witness's first bit moves the cursor to the cell right of that overlap.
8. Use the complete marker invariant to prove that the compiled DTM accepts exactly the strings accepted by `NTM.verifyEncodedInputWitness`.
9. Prove a polynomial transition-time bound, including input initialization, tape scans, block parsing, and path replay.
10. Establish the polynomial-time deterministic-verifier / NTM characterization for the selected machine model.
11. Formalize reductions and SAT / Cook-Levin.
12. Audit known barriers before selecting one proof-critical route.
13. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
