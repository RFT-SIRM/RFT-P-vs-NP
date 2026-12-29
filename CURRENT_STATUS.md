# Current status

**Snapshot date:** 29 December 2026

**Verified Lean source commit:** `7797ab6e870fecca955b54f5a8d737bb5ac7c714`

**GitHub Actions:** [push run 52503749522](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52503749522)

## CI baseline

The verified push run passed all three jobs:

- Lean formal foundation — success.
- Project integrity — Python 3.11 — success.
- Project integrity — Python 3.13 — success.

The Lean job built `RFTPvsNP` with the pinned Lean 4.37.1 toolchain and executed `RFTPvsNP/AxiomAudit.lean`. The audit includes the path-head, cursor-separation, marker-scan, initial/pre-origin marker-absence, two initialization-transfer, raw-cursor clear/restore, and work-head clear/move/restore declarations.

## Verified formal scope

The repository has kernel-checked definitions and results for:

- deterministic one-tape machine semantics, bounded execution, polynomial time, P, and complement closure;
- finite-branching NTM semantics, exact-length paths, all-path terminality, NP, and (P \subseteq NP);
- injective finite-alphabet path certificates, fixed-width Boolean block encoding, total parsing, and verifier soundness/completeness;
- self-delimiting one-string input/witness encoding, semantic equivalence with NTM acceptance, and polynomial encoded-witness size;
- a finite-control one-tape DTM candidate, its compiled initial-configuration correspondence, and local step/run simulation;
- the NTM path-head displacement bound, the minimum action-block width (q+g+4\ge 9), and the arithmetic cursor/head separation theorem;
- a core-marker layout with unique physical positions for `origin`, `rawCursor`, and `workHead`, preserved across six tape-preserving scan phases when it already holds;
- proof that the raw initial tape has no `origin`, `dataCursor`, or `workHead` markers, plus a local proof that the four pre-origin control phases do not create those markers at their scanned/written cell when absent there;
- local `.setDataOrigin` creation and `.seekDataCursorForWitness` transfer lemmas, with explicit global absence/uniqueness preconditions and preservation facts;
- local per-bit raw-cursor clearing, pending-head phase, and unique restoration lemmas, with pointwise preservation of all other marker types;
- local work-head clearing/movement after a validated NTM action and unique restoration at the target cell, including the control program's local side-bit update rules.

The initial/pre-origin declarations are `VerifierConfiguration.initial_coreMarkersAbsent`, `VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd`, and `NTM.verifierControlProgram_beforeOrigin_coreMarkersAbsent`. The cursor-gap declarations are `NTM.nextConfigurations_head_bounds`, `NTMPath.head_bounds`, `NTMActionBitBlock.width_ge_nine`, and `NTMPath.head_before_witness_cursor`. The marker-scan preservation declarations are `NTM.verifierControlProgram_tape_preserving`, `VerifierConfiguration.step_preserves_tape_of_phase`, `VerifierCoreMarkerLayout.preserved_by_tape_eq`, and `VerifierCoreMarkerLayout.preserved_by_scan_step`. The initialization-transfer declarations are `VerifierConfiguration.step_setDataOrigin` and `VerifierConfiguration.step_seekDataCursorForWitness`. The per-bit cursor declarations are `VerifierConfiguration.step_readCertificateBlock_clearRawCursor` and `VerifierConfiguration.step_restoreRawCursorAfterRead`. The work-head transfer declarations are `VerifierConfiguration.step_checkCertificateAction_clearWorkHead` and `VerifierConfiguration.step_advanceWorkHead_restoreWorkHead`. Their exact axiom dependencies are recorded in `docs/VERIFICATION_SNAPSHOT.md`.

## Remaining proof obligations

The functional single-string verifier is formally equivalent to NTM language membership, but the one-tape DTM candidate is not yet proved equivalent to that functional verifier. In particular:

1. Lift the initial/local pre-origin marker facts to a configuration-level induction through `.initializeInput`, `.scanInputEnd`, `.returnToPrefix`, and `.locateDelimiter`, and derive the global absence precondition for `.setDataOrigin`. Then prove the remaining initialization, raw-cursor, and work-head transfer hypotheses from reachable runs; establish the global side-of-origin invariant for `workHeadNegative` and `workHeadPosition < rawCursorPosition` through every transfer. The zero-length instance needs a phase-sensitive case because the initial raw cursor may coincide with `origin`/`workHead`.
2. Use the complete reachable marker invariant to prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
3. Prove a polynomial bound on DTM transitions, including initialization, tape scans, block parsing, and path replay.

Polynomial-time reductions, SAT, Cook-Levin, machine-model equivalence, and a resolution of P versus NP remain open. No P = NP or P != NP claim is made.

## Next formal task

First establish the global pre-origin configuration invariant from `VerifierConfiguration.initial_coreMarkersAbsent` and the local preparatory-phase lemma; then derive the global absence assumptions for `.setDataOrigin`. Continue with reachable preconditions for `.seekDataCursorForWitness` and both cursor-transfer pairs, followed by the phase-indexed sign-of-origin and cursor/work-head separation invariants. The local raw- and work-head transitions are kernel-checked; the complete reachable marker invariant is not yet claimed.
