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

RFTPvsNP/PathCertificates.lean proves the correspondence between accepted NTM paths and finite transition certificates. RFTPvsNP/BitCertificates.lean adds an injective one-hot encoding with exactly q + g + 4 bits per step. RFTPvsNP/BitCertificateVerifier.lean validates the blocks, flattens them into `List Bool`, and proves parser round trips and exact block lengths. It then encodes an instance and witness as one string `1^|x| 0 x w`; the time-independent `NTM.verifyEncodedInputWitness` parses that string and accepts precisely when the supplied finite witness replays to an accepting NTM path. Lean proves the NTM/verifier equivalence and a polynomial bound on the total encoded witness length.

RFTPvsNP/VerifierTape.lean defines a finite-control one-tape DTM candidate, `NTM.oneTapeVerifier`, and proves that each compiled DTM step and bounded run simulate the corresponding structured verifier program. This is a local machine/program simulation only: end-to-end equivalence between the DTM's acceptance behavior and `NTM.verifyEncodedInputWitness`, plus a polynomial transition-time bound including tape scans, remain open.

The exact Lean build and axiom record is in docs/VERIFICATION_SNAPSHOT.md.

## Computational architecture

Lean carries definitions and universal proof obligations. ARITHION is pinned as an optional exact finite-computation layer for supported workloads; it is not treated as a generic theorem prover or SAT solver. Python is used for bounded experiments and independent certificate replay. Every finite computation has an explicit evidence boundary.

## Research programme

The next R4 task is to prove that the one-tape DTM candidate accepts exactly the strings accepted by the functional single-string verifier, then establish a polynomial transition bound with explicit tape-scan costs. After that characterization is complete, formalize reductions and SAT / Cook-Levin, audit known barriers, and choose one proof-critical route.

See RESEARCH_PROGRAM.md, CHARTER.md, METHODOLOGY.md, and LITERATURE_MAP.md.

## Current status

**R1-R3 — deterministic and nondeterministic machine foundations, and P subset NP — are formally built and passed CI. R4 includes the single-string functional verifier, its NTM acceptance equivalence, and a polynomial encoded-witness-size bound. A one-tape DTM candidate and its local step/run simulation are also formalized. End-to-end DTM/verifier acceptance equivalence and a polynomial DTM transition-time proof remain open. No resolution of P versus NP is claimed. The live claim ledger is CLAIMS_AND_EVIDENCE.md.
