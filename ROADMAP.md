# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Deterministic machine, tape-update, transition, and terminal-run model built in Lean |
| R2 | Polynomial time, deterministic P, and complement closure | COMPLETE | P definition and P-complement theorem passed Lean CI |
| R3 | Nondeterministic model, exact paths, and P subset NP | COMPLETE | Finite-branch NTM, path existence, deterministic embedding, and P_subset_NP passed CI on a60dfd6 |
| R4 | NP certificate/verifier characterization | IN_PROGRESS | Injective fixed-width encoding, total structured-block decoder, sound bit-block verifier, NTM/path equivalence, and polynomial witness bit-length are proved; flat-binary one-tape verifier and polynomial runtime remain |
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
4. Implement a parser from a flat `List Bool` input to the block structure and a path verifier in the selected one-tape DTM model.
5. Prove the parser and verifier run in polynomial time, with all tape and scanning costs explicit.
6. Prove the full polynomial-time deterministic-verifier / NTM characterization.
7. Formalize reductions and SAT / Cook-Levin.
8. Audit known barriers before selecting one proof-critical route.
9. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
