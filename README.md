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

This repository establishes a source-first, formally checkable research programme for the **P versus NP problem**:

\[
\mathbf P \stackrel{?}{=} \mathbf{NP}.
\]

The objective is to investigate the problem rigorously, identify a viable proof route, and formalize every new theorem that survives mathematical review. The project currently contains a research framework and a minimal Lean foundation. It does **not** contain a proof of either \(\mathbf P=\mathbf{NP}\) or \(\mathbf P\ne\mathbf{NP}\).

The Clay Mathematics Institute currently lists P versus NP as **unsolved**. Any proposed resolution must be treated as a conjectural argument until its definitions, reductions, resource bounds, and complete proof have been independently checked.

## The role of each component

| Component | Responsibility |
|---|---|
| **Lean 4 + pinned Mathlib** | Formal definitions of machines, languages, polynomial bounds, verifiers, reductions, and theorems. |
| **ARITHION** | Auxiliary exact finite computation and replayable finite certificates where its implemented API is appropriate. |
| **Python research tools** | Bounded experiments, exhaustive small-instance checks, independent certificate replay, and reproducibility. |
| **Literature and proof audit** | Source-pinned reconstruction of Cook–Levin, reductions, circuit models, and known barriers. |

ARITHION is not assumed to be a general theorem prover, a SAT solver, or an automatic method for resolving P versus NP. Its output is supporting evidence only. Universal mathematical claims must be proved in the formal or classical mathematical layer.

## Research route

1. **Freeze the definitions.** Fix binary-string encodings, deterministic and nondeterministic machine models, polynomial time, certificate verification, and many-one reductions.
2. **Prove the baseline.** Formalize \(\mathbf P\subseteq\mathbf{NP}\), the verifier characterization of NP, and the Cook–Levin/SAT completeness bridge.
3. **Map the barriers.** Record exactly what relativization, natural-proofs, and algebrization results rule out, and what they do not rule out.
4. **Select one proof-critical route.** Compare circuit complexity, proof complexity, communication complexity, and other candidate approaches against explicit theorem-level obligations.
5. **Use exact computation selectively.** Generate finite counterexamples, test conjectured inequalities, and verify bounded certificates without extrapolating finite evidence to universal claims.
6. **Formalize new mathematics.** Prove lemmas in Lean with pinned dependencies and inspect the axiom/import closure.
7. **Independent closeout.** Reproduce the argument from a clean environment, audit definitions and source dependencies, and publish only claims supported by the evidence.

The detailed plan and acceptance criteria are in [RESEARCH_PROGRAM.md](RESEARCH_PROGRAM.md) and [ROADMAP.md](ROADMAP.md).

## Evidence rules

- A finite experiment is not a complexity lower bound.
- A faster implementation on tested instances is not a polynomial-time algorithm.
- A circuit lower bound for a restricted circuit class is not a lower bound for unrestricted circuits.
- A reduction must preserve the stated encoding and resource bound.
- A Lean theorem proves only the proposition actually formalized, under its imported definitions and axioms.
- No sorry, unreviewed axiom, hidden hypothesis, or unpinned imported result may support a claimed resolution.
- Failed conjectures and counterexamples remain in the repository.

## Current status

**Research framework initialized; mathematical investigation not yet started.** The formal source currently defines only the binary-input and language base types. P, NP, SAT, machine semantics, and the Cook–Levin theorem remain to be formalized and audited. See [CURRENT_STATUS.md](CURRENT_STATUS.md).

## Reproducibility

The initial formal environment is pinned to Lean 4.37.1 and a fixed Mathlib revision. The optional ARITHION integration is pinned to the released v0.2.1 source commit rather than tracking a moving branch. Python and Lean checks are run separately in CI.

See [ENGINE_INTEGRATION.md](ENGINE_INTEGRATION.md), [METHODOLOGY.md](METHODOLOGY.md), and [LITERATURE_MAP.md](LITERATURE_MAP.md).

## References

- [Clay Mathematics Institute — P vs NP](https://www.claymath.org/millennium/p-vs-np/)
- [Baker, Gill, and Solovay — Relativizations of the P =? NP Question](https://doi.org/10.1137/0204037)
- [Razborov and Rudich — Natural Proofs](https://doi.org/10.1006/jcss.1997.1494)
- [Aaronson and Wigderson — Algebrization](https://doi.org/10.1145/1490270.1490272)
