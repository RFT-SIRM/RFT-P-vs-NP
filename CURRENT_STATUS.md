# Current status

**Snapshot date:** 29 December 2026

**Verified Lean source commit:** `73aa242a95a5f141f15907b57a7583f3b55c507c`

**GitHub Actions:** [PR run 52480840380](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52480840380) · [push run 52480832788](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52480832788)

## CI baseline

Both runs passed all three jobs:

- Lean formal foundation — success.
- Project integrity — Python 3.11 — success.
- Project integrity — Python 3.13 — success.

The Lean job built `RFTPvsNP` with the pinned Lean 4.37.1 toolchain and executed `RFTPvsNP/AxiomAudit.lean`. The audit includes the path-head, cursor-separation, and marker-scan preservation declarations.

## Verified formal scope

The repository has kernel-checked definitions and results for:

- deterministic one-tape machine semantics, bounded execution, polynomial time, P, and complement closure;
- finite-branching NTM semantics, exact-length paths, all-path terminality, NP, and (P \subseteq NP);
- injective finite-alphabet path certificates, fixed-width Boolean block encoding, total parsing, and verifier soundness/completeness;
- self-delimiting one-string input/witness encoding, semantic equivalence with NTM acceptance, and polynomial encoded-witness size;
- a finite-control one-tape DTM candidate, its compiled initial-configuration correspondence, and local step/run simulation;
- the NTM path-head displacement bound, the minimum action-block width (q+g+4\ge 9), and the arithmetic cursor/head separation theorem;
- a core-marker layout with unique physical positions for `origin`, `rawCursor`, and `workHead`, preserved across six tape-preserving scan phases when it already holds.

The four cursor-gap declarations are `NTM.nextConfigurations_head_bounds`, `NTMPath.head_bounds`, `NTMActionBitBlock.width_ge_nine`, and `NTMPath.head_before_witness_cursor`. The marker-scan preservation declarations are `NTM.verifierControlProgram_tape_preserving`, `VerifierConfiguration.step_preserves_tape_of_phase`, `VerifierCoreMarkerLayout.preserved_by_tape_eq`, and `VerifierCoreMarkerLayout.preserved_by_scan_step`. Their exact axiom dependencies are recorded in `docs/VERIFICATION_SNAPSHOT.md`.

## Remaining proof obligations

The functional single-string verifier is formally equivalent to NTM language membership, but the one-tape DTM candidate is not yet proved equivalent to that functional verifier. In particular:

1. Establish the core-marker layout from initialization, including the `origin`/`workHead` creation and `dataCursor` to `rawCursor` transfer; then prove the `rawCursor` and `workHead` transfer microsteps preserve the layout and its separation margin.
2. Use the complete reachable marker invariant to prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
3. Prove a polynomial bound on DTM transitions, including initialization, tape scans, block parsing, and path replay.

Polynomial-time reductions, SAT, Cook-Levin, machine-model equivalence, and a resolution of P versus NP remain open. No P = NP or P != NP claim is made.

## Next formal task

Prove that the marker layout is established at the end of input copying and witness-cursor initialization, then close the three marker-transfer microsteps. The scan-phase preservation lemma is now available, but no reachable-layout theorem is claimed yet.
