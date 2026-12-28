# Roadmap

| Stage | Work package | Status | Exit evidence |
|---|---|---|---|
| R0 | Repository framework, pins, evidence rules | COMPLETE | Scaffold CI passed 3/3 on bc80604 |
| R1 | Binary language and deterministic machine semantics | COMPLETE | Machine, tape-update, transition, and terminal-run model built in Lean on 58004d6 |
| R2 | Polynomial time and deterministic P | COMPLETE | Polynomial bound, decider contract, and P definition built in Lean on 58004d6 |
| R3 | Nondeterministic NP and verifier equivalence | NOT_STARTED | Both directions kernel-checked |
| R4 | Reductions, SAT encoding, Cook–Levin | NOT_STARTED | NP-completeness and P=NP iff SAT in P |
| R5 | Relativization / natural proofs / algebrization audit | NOT_STARTED | Source-pinned barrier matrix |
| R6 | Candidate route selection | NOT_STARTED | One proof-critical target and dependency graph |
| R7 | Exact computational prototypes | NOT_STARTED | Bounded certificates and scope |
| R8 | Lean formalization of new critical lemmas | NOT_STARTED | Kernel-checked theorem chain |
| R9 | Independent reproduction and closeout | NOT_STARTED | Clean build, axiom audit, external review |

## Immediate order

1. Define nondeterministic transitions and finite computation paths on the fixed tape model.
2. Specify existential acceptance and the all-path polynomial time convention.
3. Prove the NP verifier characterization in both directions.
4. Formalize polynomial-time reductions and the SAT / Cook–Levin baseline.
5. Complete the barrier audit before selecting one proof-critical route.
6. Add ARITHION adapters only for concrete exact finite workloads with a defined certificate.

A completed stage is not reopened without a named discrepancy, changed source pin, or explicit new theorem obligation.
