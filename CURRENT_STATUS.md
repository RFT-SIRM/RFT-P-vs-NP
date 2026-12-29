# Current status

**Snapshot date:** 29 December 2026

**Verified Lean source commit:** `f56b27fd78168b621452ea740d6f705ac02474cf`

**GitHub Actions:** [push run 52522918947](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52522918947)

## CI baseline

The verified push run passed all three jobs:

- Lean formal foundation — success.
- Project integrity — Python 3.11 — success.
- Project integrity — Python 3.13 — success.

The Lean job built `RFTPvsNP` with the pinned Lean 4.37.1 toolchain and executed `RFTPvsNP/AxiomAudit.lean`. The audit includes the path-head, cursor-separation, marker-scan, initial/pre-origin marker-absence, bounded-run pre-origin invariant, conditional `.setDataOrigin` precondition derivation, bounded unary-delimiter scan to `.setDataOrigin`, two initialization-transfer, raw-cursor clear/restore, and work-head clear/move/restore declarations.

## Verified formal scope

The repository has kernel-checked definitions and results for:

- deterministic one-tape machine semantics, bounded execution, polynomial time, P, and complement closure;
- finite-branching NTM semantics, exact-length paths, all-path terminality, NP, and (P \subseteq NP);
- injective finite-alphabet path certificates, fixed-width Boolean block encoding, total parsing, and verifier soundness/completeness;
- self-delimiting one-string input/witness encoding, semantic equivalence with NTM acceptance, and polynomial encoded-witness size;
- a finite-control one-tape DTM candidate, its compiled initial-configuration correspondence, and local step/run simulation;
- the NTM path-head displacement bound, the minimum action-block width (q+g+4\ge 9), and the arithmetic cursor/head separation theorem;
- a core-marker layout with unique physical positions for `origin`, `rawCursor`, and `workHead`, preserved across six tape-preserving scan phases when it already holds;
- proof that the raw initial tape has no `origin`, `dataCursor`, or `workHead` markers; local preservation at the scanned cell in the four preparatory phases; and a configuration-level invariant preserved by each successful step and every bounded structured run, including the no-return property after leaving the pre-origin phases;
- a bounded-run lemma for `.locateDelimiter`: when the next `n` raw bits are `true` and the following bit is `false`, the verifier enters `.setDataOrigin` after exactly `n + 1` steps and moves its head to the cell immediately after the delimiter. This result is conditional on the configuration already being in `.locateDelimiter`;
- local `.setDataOrigin` creation and `.seekDataCursorForWitness` transfer lemmas, with explicit global absence/uniqueness preconditions and preservation facts;
- local per-bit raw-cursor clearing, pending-head phase, and unique restoration lemmas, with pointwise preservation of all other marker types;
- local work-head clearing/movement after a validated NTM action and unique restoration at the target cell, including the control program's local side-bit update rules.

The initial/pre-origin declarations are `VerifierConfiguration.initial_coreMarkersAbsent`, `VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd`, `NTM.verifierControlProgram_beforeOrigin_coreMarkersAbsent`, `VerifierConfiguration.step_preserves_coreMarkersAbsent_beforeOrigin`, `NTM.verifierControlProgram_postOrigin_neverPreOrigin`, `VerifierConfiguration.initial_preOriginMarkerInvariant`, `VerifierConfiguration.step_preserves_preOriginMarkerInvariant`, `VerifierConfiguration.run_preserves_preOriginMarkerInvariant`, and `VerifierConfiguration.run_fromInitial_setDataOrigin_coreMarkersAbsent`. The delimiter-scan declaration is `VerifierConfiguration.run_locateDelimiter_reaches_setDataOrigin`. The cursor-gap declarations are `NTM.nextConfigurations_head_bounds`, `NTMPath.head_bounds`, `NTMActionBitBlock.width_ge_nine`, and `NTMPath.head_before_witness_cursor`. The marker-scan preservation declarations are `NTM.verifierControlProgram_tape_preserving`, `VerifierConfiguration.step_preserves_tape_of_phase`, `VerifierCoreMarkerLayout.preserved_by_tape_eq`, and `VerifierCoreMarkerLayout.preserved_by_scan_step`. The initialization-transfer declarations are `VerifierConfiguration.step_setDataOrigin` and `VerifierConfiguration.step_seekDataCursorForWitness`. The per-bit cursor declarations are `VerifierConfiguration.step_readCertificateBlock_clearRawCursor` and `VerifierConfiguration.step_restoreRawCursorAfterRead`. The work-head transfer declarations are `VerifierConfiguration.step_checkCertificateAction_clearWorkHead` and `VerifierConfiguration.step_advanceWorkHead_restoreWorkHead`. Their exact axiom dependencies are recorded in `docs/VERIFICATION_SNAPSHOT.md`.

## Remaining proof obligations

The functional single-string verifier is formally equivalent to NTM language membership, but the one-tape DTM candidate is not yet proved equivalent to that functional verifier. In particular:

1. The `.locateDelimiter` scan is kernel-checked once the control is in that phase and the tape has a unary prefix `1^n` followed by a zero delimiter. The remaining reachability gap is to derive those phase and tape hypotheses from the raw initial configuration through `.initializeInput`, `.scanInputEnd`, and `.returnToPrefix`. Then establish the remaining initialization, raw-cursor, and work-head transfer hypotheses from reachable runs; establish the global side-of-origin invariant for `workHeadNegative` and `workHeadPosition < rawCursorPosition` through every transfer. The zero-length instance still needs an explicit phase-sensitive argument because the initial raw cursor may coincide with `origin`/`workHead`.
2. Use the complete reachable marker invariant to prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
3. Prove a polynomial bound on DTM transitions, including initialization, tape scans, block parsing, and path replay.

Polynomial-time reductions, SAT, Cook-Levin, machine-model equivalence, and a resolution of P versus NP remain open. No P = NP or P != NP claim is made.

## Next formal task

Next prove that the initial finite-control execution reaches `.locateDelimiter` by formalizing the `.initializeInput` → `.scanInputEnd` → `.returnToPrefix` run on an encoded input. The already-checked delimiter scan then yields `.setDataOrigin`, where the bounded-run invariant supplies its global absence precondition. Then prove the reachable preconditions for `.seekDataCursorForWitness` and the raw-/work-head transfer pairs, followed by the phase-indexed sign-of-origin and cursor/work-head separation invariants. The bounded-run pre-origin invariant and the local delimiter segment are complete; the full raw-input-to-`.setDataOrigin` run and post-origin reachable marker invariant are not yet claimed.
