# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | INITIALIZED | Clean CI and source snapshot |
| R1 | Binary language and machine semantics | NOT_STARTED | Lean definitions and execution lemmas |
| R2 | Polynomial time and deterministic P | NOT_STARTED | Decider model and polynomial bounds |
| R3 | Nondeterministic NP and verifier equivalence | NOT_STARTED | Both directions kernel-checked |
| R4 | Reductions, SAT encoding, Cook–Levin | NOT_STARTED | NP-completeness and P=NP iff SAT in P |
| R5 | Relativization / natural proofs / algebrization audit | NOT_STARTED | Source-pinned barrier matrix |
| R6 | Candidate route selection | NOT_STARTED | One proof-critical target and dependency graph |
| R7 | Exact computational prototypes | NOT_STARTED | Bounded certificates and scope |
| R8 | Lean formalization of new critical lemmas | NOT_STARTED | Kernel-checked theorem chain |
| R9 | Independent reproduction and closeout | NOT_STARTED | Clean build, axiom audit, external review |

## Immediate order

1. Confirm initial CI and Lean manifest reproduce.
2. Freeze machine and encoding conventions in docs/FORMAL_MODEL.md.
3. Implement machine model before attempting P/NP theorems.
4. Prove verifier characterization and SAT baseline.
5. Complete barrier audit before selecting a lower-bound route.
6. Select one route and write its proof obligations before adding computational code.

Do not reopen a completed stage without a named discrepancy, changed source pin, or explicit new theorem obligation.
