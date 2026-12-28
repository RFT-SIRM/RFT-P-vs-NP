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

RFTPvsNP/PathCertificates.lean proves the correspondence between accepted NTM paths and finite transition certificates. RFTPvsNP/BitCertificates.lean adds an injective one-hot bit-block encoding, with exactly q + g + 4 bits per step and a polynomial bound on total witness bit length. RFTPvsNP/BitCertificateVerifier.lean adds a total decoder that rejects malformed blocks, canonical round-trip theorems, a sound verifier over encoded block sequences, equivalence with accepting NTM paths, and a polynomial-size accepted-witness theorem. The witness is still a structured `NTMBitPathCertificate` block list with Boolean fields, not a flattened `List Bool`; no deterministic one-tape parser or polynomial runtime has been proved. The full polynomial-time verifier characterization of NP remains open.

The exact Lean build and axiom record is in docs/VERIFICATION_SNAPSHOT.md.

## Computational architecture

Lean carries definitions and universal proof obligations. ARITHION is pinned as an optional exact finite-computation layer for supported workloads; it is not treated as a generic theorem prover or SAT solver. Python is used for bounded experiments and independent certificate replay. Every finite computation has an explicit evidence boundary.

## Research programme

The next R4 task is to implement a deterministic one-tape parser/verifier for the bit-block certificates and prove its polynomial runtime. After the verifier characterization is complete, formalize reductions and SAT / Cook-Levin, audit known barriers, and choose one proof-critical route.

See RESEARCH_PROGRAM.md, CHARTER.md, METHODOLOGY.md, and LITERATURE_MAP.md.

## Current status

**R1-R3 — deterministic and nondeterministic machine foundations, and P subset NP — are formally built and passed CI. R4 now also includes a formally checked structured bit-block decoder/verifier, malformed-block rejection, verifier soundness and NTM-path equivalence, plus a polynomial accepted-witness size bound. R4 remains in progress because the flat-binary one-tape parser/verifier and its polynomial runtime are not yet proved. No resolution of P versus NP is claimed. The live claim ledger is CLAIMS_AND_EVIDENCE.md.
