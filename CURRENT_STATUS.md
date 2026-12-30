# Current status

**Snapshot date:** 30 December 2026

**Verified working-branch source commit:** `e385d8fcc3b5540749af8e3b0b8a2dbd0d970163`

**GitHub Actions:** [restored-source push run 52706857779](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52706857779)

## CI baseline

The verified push run passed all three jobs:

- Lean formal foundation — success.
- Project integrity — Python 3.11 — success.
- Project integrity — Python 3.13 — success.

The pinned Lean 4.37.1 job passed `lake build RFTPvsNP` and `lake env lean RFTPvsNP/AxiomAudit.lean`. The audit includes `VerifierConfiguration.run_copyInput_list`, which composes the one-bit cycle over arbitrary finite Boolean lists under explicit marker and raw-source premises. Its recorded dependencies are only `propext`, `Classical.choice`, and `Quot.sound`.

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
- a bounded execution theorem from every nonempty raw input configuration to `.locateDelimiter`: initialization marks the first raw cell, the rightward scan converts the suffix into structured cells, and the return scan finds the first-cell marker. The exact length is `2 * (suffix.length + 1) + 1` steps, and the raw bits are preserved at all input positions;
- a composed bounded run from the canonical `encodeInputWitness input witness` initial tape to `.setDataOrigin`: for encoded length `L = 2|input| + 1 + |witness|`, it takes exactly `2L + |input| + 2` steps, reaches the cell immediately right of the delimiter, and carries the global absence of `origin`, `dataCursor`, and `workHead`;
- the next transition from that reached `.setDataOrigin` configuration is kernel-checked to create unique `origin`, `dataCursor`, and `workHead` markers at position `|input| + 1`;
- the unary delimiter scan preserves the `prefixCursor` marker track and proves that every tape position other than the zero delimiter is unchanged;
- the marker-only raw-field lemma `VerifierTapeSymbol.rawValue_updateCell_of_raw` proves that updates to marker bits preserve the raw value;
- the canonical encoded-input run preserves the entire payload `input ++ witness` at positions `|input| + 1 + i` across delimiter recognition and `.setDataOrigin`; the actual post-origin return scan then reaches `.copyInput` at head position zero, leaves the tape unchanged, and retains `.prefixEnd` at position `|input|`;
- the one-bit `.copyInput` cycle and finite-list induction theorem are kernel-checked. `VerifierConfiguration.run_copyInput_list` composes the cycle for `bits.length` bits in exactly `bits.length * (2 * tailLength + 7)` steps under explicit unique-marker and raw-source premises; it proves each listed bit is copied to the work track, the pre-existing work prefix and remaining raw suffix are preserved, `prefixEnd` is preserved globally, and all bounded steps exist. This theorem is still conditional and has not yet been instantiated on the canonical `.copyInput` configuration;
- local `.setDataOrigin` creation and `.seekDataCursorForWitness` transfer lemmas, with explicit global absence/uniqueness preconditions and preservation facts;
- local per-bit raw-cursor clearing, pending-head phase, and unique restoration lemmas, with pointwise preservation of all other marker types;
- local work-head clearing/movement after a validated NTM action and unique restoration at the target cell, including the control program's local side-bit update rules.

The initial/pre-origin declarations are `VerifierConfiguration.initial_coreMarkersAbsent`, `VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd`, `NTM.verifierControlProgram_beforeOrigin_coreMarkersAbsent`, `VerifierConfiguration.step_preserves_coreMarkersAbsent_beforeOrigin`, `NTM.verifierControlProgram_postOrigin_neverPreOrigin`, `VerifierConfiguration.initial_preOriginMarkerInvariant`, `VerifierConfiguration.step_preserves_preOriginMarkerInvariant`, `VerifierConfiguration.run_preserves_preOriginMarkerInvariant`, and `VerifierConfiguration.run_fromInitial_setDataOrigin_coreMarkersAbsent`. The delimiter-/initialization-scan declarations include `VerifierConfiguration.run_scanInputEnd_reaches_returnToPrefix`, `VerifierConfiguration.run_returnToPrefix_reaches_locateDelimiter`, `VerifierConfiguration.run_initial_reaches_locateDelimiter`, `VerifierConfiguration.run_locateDelimiter_reaches_setDataOrigin`, `VerifierConfiguration.run_locateDelimiter_preserves_prefixCursor`, `VerifierConfiguration.run_locateDelimiter_preserves_tape_offDelimiter`, `VerifierConfiguration.run_encodedInputWitness_reaches_setDataOrigin_coreMarkersAbsent`, `VerifierConfiguration.run_encodedInputWitness_initializesCoreMarkers`, and `VerifierConfiguration.run_encodedInputWitness_reaches_copyInput`. The raw-track helper `VerifierTapeSymbol.rawValue_updateCell_of_raw`, one-bit cycle `VerifierConfiguration.run_copyInput_singleBit_cycle`, and finite-list composition `VerifierConfiguration.run_copyInput_list` are all included in `AxiomAudit`. The cursor-gap declarations are `NTM.nextConfigurations_head_bounds`, `NTMPath.head_bounds`, `NTMActionBitBlock.width_ge_nine`, and `NTMPath.head_before_witness_cursor`. The marker-scan preservation declarations are `NTM.verifierControlProgram_tape_preserving`, `VerifierConfiguration.step_preserves_tape_of_phase`, `VerifierCoreMarkerLayout.preserved_by_tape_eq`, and `VerifierCoreMarkerLayout.preserved_by_scan_step`. The initialization-transfer declarations are `VerifierConfiguration.step_setDataOrigin` and `VerifierConfiguration.step_seekDataCursorForWitness`. The per-bit cursor declarations are `VerifierConfiguration.step_readCertificateBlock_clearRawCursor` and `VerifierConfiguration.step_restoreRawCursorAfterRead`. The work-head transfer declarations are `VerifierConfiguration.step_checkCertificateAction_clearWorkHead` and `VerifierConfiguration.step_advanceWorkHead_restoreWorkHead`. Their exact axiom dependencies are recorded in `docs/VERIFICATION_SNAPSHOT.md`.

## Remaining proof obligations

The functional single-string verifier is formally equivalent to NTM language membership, but the one-tape DTM candidate is not yet proved equivalent to that functional verifier. In particular:

1. The canonical input reaches `.copyInput` with head zero, globally unique `prefixCursor` at zero and `prefixEnd` at `|input|`, unique core markers, and the complete payload `input ++ witness` preserved on the raw track. The finite-list theorem `run_copyInput_list` now proves the repeated copy cycle conditionally. Still needed: instantiate it on this canonical state for nonempty input (the initial data cursor is at `|input| + 1`, so the cycle's `tailLength` parameter is `|input| - 1`), handle the empty-input case separately, and take the `.copyInput` transition at `prefixEnd` into `.seekDataCursorForWitness`. Then establish that phase's bounded scan to the first witness cell, global raw-cursor absence, and the hypotheses of `step_seekDataCursorForWitness`. The phase-indexed side-of-origin invariant for `workHeadNegative`, strict `workHeadPosition < rawCursorPosition` where applicable, end-to-end DTM acceptance equivalence, and a polynomial transition bound remain open. Empty witness must remain explicit.
2. Use the complete reachable marker invariant to prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
3. Prove a polynomial bound on DTM transitions, including initialization, tape scans, block parsing, and path replay.

Polynomial-time reductions, SAT, Cook-Levin, machine-model equivalence, and a resolution of P versus NP remain open. No P = NP or P != NP claim is made.

## Next formal task

The next proof task is to apply `run_copyInput_list` to the canonical `.copyInput` configuration. For nonempty input, instantiate it with `tailLength = input.length - 1`, the unique prefix/data cursors, and the raw input-bit segment; handle empty input separately. Then use the `.prefixEnd` transition to enter `.seekDataCursorForWitness` and prove the bounded scan to the first witness cell, including the global raw-cursor absence precondition. After that, establish the phase-indexed work-head/sign invariant and strict cursor/work-head separation, then prove end-to-end DTM acceptance equivalence and a polynomial transition bound.
