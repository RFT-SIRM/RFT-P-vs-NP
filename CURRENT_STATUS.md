# Current status

**Snapshot date:** 29 December 2026

**Verified Lean source commit:** `0a16b394e0e2ef7dd5be3b4f3e4d3eb7c3a612df`

**GitHub Actions:** [PR run 52477263974](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52477263974) · [push run 52477253893](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52477253893)

## CI baseline

Both runs passed all three jobs:

- Lean formal foundation — success.
- Project integrity — Python 3.11 — success.
- Project integrity — Python 3.13 — success.

The Lean job built `RFTPvsNP` with the pinned Lean 4.37.1 toolchain and executed `RFTPvsNP/AxiomAudit.lean`. The updated audit includes the path-head and cursor-separation declarations.

## Verified formal scope

The repository has kernel-checked definitions and results for:

- deterministic one-tape machine semantics, bounded execution, polynomial time, P, and complement closure;
- finite-branching NTM semantics, exact-length paths, all-path terminality, NP, and (P \subseteq NP);
- injective finite-alphabet path certificates, fixed-width Boolean block encoding, total parsing, and verifier soundness/completeness;
- self-delimiting one-string input/witness encoding, semantic equivalence with NTM acceptance, and polynomial encoded-witness size;
- a finite-control one-tape DTM candidate, its compiled initial-configuration correspondence, and local step/run simulation;
- the NTM path-head displacement bound, the minimum action-block width (q+g+4\ge 9), and the arithmetic cursor/head separation theorem.

The four new cursor-related declarations are `NTM.nextConfigurations_head_bounds`, `NTMPath.head_bounds`, `NTMActionBitBlock.width_ge_nine`, and `NTMPath.head_before_witness_cursor`. Their exact axiom dependencies are recorded in `docs/VERIFICATION_SNAPSHOT.md`.

## Remaining proof obligations

The functional single-string verifier is formally equivalent to NTM language membership, but the one-tape DTM candidate is not yet proved equivalent to that functional verifier. In particular:

1. Prove the physical marker-position invariant connecting `origin`, `rawCursor`, and `workHead` to the abstract NTM head and block cursor through initialization and each verifier phase.
2. Use that invariant to prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
3. Prove a polynomial bound on DTM transitions, including initialization, tape scans, block parsing, and path replay.

Polynomial-time reductions, SAT, Cook-Levin, machine-model equivalence, and a resolution of P versus NP remain open. No P = NP or P != NP claim is made.

## Next formal task

Formalize the physical marker-position invariant for the structured verifier configuration. The arithmetic cursor-gap result is now available as a lemma; the next proof must connect it to the actual tape markers and program phases rather than treating that correspondence as implicit.
