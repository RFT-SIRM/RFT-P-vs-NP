# RFT-P-vs-NP

<p align="center">
  <sub>COMPUTATIONAL COMPLEXITY / EXACT COMPUTATION / FORMAL VERIFICATION</sub>
</p>

<p align="center">
  <a href="CHARTER.md"><img src="docs/badges/pnp-status.svg" width="151" height="31" alt="P versus NP open problem"></a>&nbsp;&nbsp;
  <a href="docs/FORMAL_MODEL.md"><img src="docs/badges/formal-core.svg" width="151" height="31" alt="Lean formal foundations"></a>&nbsp;&nbsp;
  <a href="ENGINE_INTEGRATION.md"><img src="docs/badges/arithion.svg" width="151" height="31" alt="ARITHION exact computation integration"></a>&nbsp;&nbsp;
  <a href="LITERATURE_MAP.md"><img src="docs/badges/sat-baseline.svg" width="151" height="31" alt="SAT and Cook Levin baseline"></a>&nbsp;&nbsp;
  <a href="RESEARCH_PROGRAM.md"><img src="docs/badges/circuit-complexity.svg" width="151" height="31" alt="Circuit complexity research track"></a>
</p>

<p align="center">
  <a href="LITERATURE_MAP.md#known-barriers"><img src="docs/badges/barrier-audit.svg" width="151" height="31" alt="Known complexity-theory barriers"></a>&nbsp;&nbsp;
  <a href="METHODOLOGY.md#finite-computation"><img src="docs/badges/finite-certificates.svg" width="151" height="31" alt="Finite computation evidence boundary"></a>&nbsp;&nbsp;
  <a href="METHODOLOGY.md#formal-proof-audit"><img src="docs/badges/axiom-audit.svg" width="151" height="31" alt="Formal proof and axiom audit"></a>&nbsp;&nbsp;
  <a href=".github/workflows/ci.yml"><img src="docs/badges/reproducible-ci.svg" width="151" height="31" alt="Reproducible Lean and Python checks"></a>&nbsp;&nbsp;
  <a href="LICENSE"><img src="docs/badges/license.svg" width="151" height="31" alt="Apache License 2.0"></a>
</p>

## Research objective

Investigate the **P versus NP problem**:

**P ?= NP**

This repository is a rigorous, reproducible research programme. It does not claim a proof of either P = NP or P ≠ NP.

## Formal foundation

The Lean development defines a deterministic one-tape Turing-machine model, bounded execution, polynomial time, and P. It proves closure of P under complement.

The repository also defines a finitely branching nondeterministic Turing-machine model with exact-length computation paths, existential acceptance, and an all-path polynomial time bound. It proves that every deterministic polynomial-time language is in NP by embedding a DTM as a singleton-branch NTM.

The exact Lean build and axiom record is in docs/VERIFICATION_SNAPSHOT.md. The path-certificate/verifier characterization of NP is still open.

## Computational architecture

Lean carries definitions and universal proof obligations. ARITHION is pinned as an optional exact finite-computation layer for supported workloads; it is not treated as a generic theorem prover or SAT solver. Python is used for bounded experiments and independent certificate replay. Every finite computation has an explicit evidence boundary.

## Research programme

The next stage is to encode accepting NTM paths as finite certificates, prove a polynomial witness-length bound, build a deterministic verifier, and prove its polynomial runtime. After that, formalize reductions and SAT / Cook-Levin, audit known barriers, and choose one proof-critical route.

See RESEARCH_PROGRAM.md, CHARTER.md, METHODOLOGY.md, and LITERATURE_MAP.md.

## Current status

**R1-R3 — deterministic and nondeterministic machine foundations, and P subset NP — are formally built and passed CI.** The verifier characterization is the next formal target. No resolution of P versus NP is claimed. The live claim ledger is CLAIMS_AND_EVIDENCE.md.
