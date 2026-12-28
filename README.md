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
\[
\mathbf P \stackrel{?}{=} \mathbf{NP}.
\]

This repository is a rigorous, reproducible research programme. It does not claim a proof of either \(\mathbf P=\mathbf{NP}\) or \(\mathbf P\ne\mathbf{NP}\).

## Formal foundation

The Lean development defines finite binary inputs and decision languages, a deterministic one-tape Turing-machine model with a two-sided tape, bounded execution, a polynomial time-bound predicate, a decider contract, and P relative to that model. Local tape-update laws and terminal-run stability are formalized; CI verification of the new machine module is in progress.

Nondeterministic computation, the NP verifier equivalence, polynomial reductions, SAT, and Cook–Levin remain the next proof foundations. See [docs/FORMAL_MODEL.md](docs/FORMAL_MODEL.md) and [ROADMAP.md](ROADMAP.md).

## Computational architecture

Lean carries definitions and universal proof obligations. ARITHION is pinned as an optional exact finite-computation layer for supported workloads; it is not treated as a generic theorem prover or SAT solver. Python is used for bounded experiments and independent certificate replay. Every finite computation has an explicit evidence boundary.

## Research programme

The sequence is: fix machine semantics; formalize P and NP; prove the verifier characterization; build SAT and Cook–Levin; audit known barriers; select one proof-critical route; use exact computation only where relevant; formalize the critical argument; and independently reproduce it.

See [RESEARCH_PROGRAM.md](RESEARCH_PROGRAM.md), [CHARTER.md](CHARTER.md), [METHODOLOGY.md](METHODOLOGY.md), and [LITERATURE_MAP.md](LITERATURE_MAP.md).

## Current status

**The deterministic machine and P foundation is committed and undergoing exact CI verification.** No resolution of P versus NP is claimed. The live claim ledger is [CLAIMS_AND_EVIDENCE.md](CLAIMS_AND_EVIDENCE.md).
