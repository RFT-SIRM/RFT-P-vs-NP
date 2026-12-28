# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Deterministic machine, tape-update, transition, and terminal-run model built in Lean |
| R2 | Polynomial time, deterministic P, and complement closure | COMPLETE | P definition and P-complement theorem passed Lean CI |
| R3 | Nondeterministic model, exact paths, and P subset NP | COMPLETE | Finite-branch NTM, path existence, deterministic embedding, and P_subset_NP passed CI on a60dfd6 |
| R4 | NP certificate/verifier characterization | IN_PROGRESS | Path-certificate encoding, polynomial witness-length bound, deterministic verifier, and both equivalence directions |
| R5 | Polynomial-time reductions, SAT encoding, Cook-Levin | NOT_STARTED | NP-completeness and P=NP iff SAT in P |
| R6 | Relativization / natural proofs / algebrization audit | NOT_STARTED | Source-pinned barrier matrix |
| R7 | Candidate route selection | NOT_STARTED | One proof-critical target and dependency graph |
| R8 | Exact computational prototypes | NOT_STARTED | Bounded certificates and scope |
| R9 | Lean formalization of new critical lemmas | NOT_STARTED | Kernel-checked theorem chain |
| R10 | Independent reproduction and closeout | NOT_STARTED | Clean build, axiom audit, external review |

## Immediate order

1. Encode finite NTM paths as bounded bitstrings.
2. Prove a polynomial witness-length bound.
3. Implement a deterministic path verifier in the same machine model.
4. Prove the verifier's polynomial runtime.
5. Prove both directions of the NTM/verifier characterization.
6. Formalize reductions and SAT / Cook-Levin.
7. Audit known barriers before selecting one proof-critical route.
8. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
