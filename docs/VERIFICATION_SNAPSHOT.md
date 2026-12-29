# Verification snapshot — single-string verifier and one-tape DTM simulation

**Verified source commit:** `9d0773fa26dccb2f8c6be76a27d2bd8102a45a58`

**GitHub Actions:** [post-merge push run 52583386879](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52583386879)

## CI result

| Job | Result |
|---|---|
| Lean formal foundation | SUCCESS |
| Project integrity — Python 3.11 | SUCCESS |
| Project integrity — Python 3.13 | SUCCESS |

The Lean job used the pinned Lean 4.37.1 toolchain and pinned Mathlib revision. It completed `lake build RFTPvsNP` and `lake env lean RFTPvsNP/AxiomAudit.lean`. The push run completed all three jobs successfully on the verified source commit: Lean formal foundation, Python 3.11 integrity, and Python 3.13 integrity.

## Axiom audit output

| Declaration | Reported dependencies |
|---|---|
| languageComplement | none |
| run_stays_terminal | propext |
| mem_P_iff | propext, Classical.choice |
| reject_iff_not_accept | none |
| decidesWithin_complement | propext, Classical.choice |
| InP_complement | propext, Classical.choice |
| P_complement_closed | propext, Classical.choice |
| NTM.nextConfigurations_nonempty | propext, Classical.choice, Quot.sound |
| NTM.nextConfigurations_head_bounds | propext, Classical.choice, Quot.sound |
| NTMPath.head_bounds | propext, Classical.choice, Quot.sound |
| NTMActionBitBlock.width_ge_nine | propext, Classical.choice, Quot.sound |
| NTMPath.head_before_witness_cursor | propext, Classical.choice, Quot.sound |
| NTM.exists_path | propext, Classical.choice, Quot.sound |
| mem_NP_iff | propext, Classical.choice |
| NTMPath.final_eq_dtmRun | propext, Classical.choice, Quot.sound |
| DTM.decidesWithin_asNTM | propext, Classical.choice, Quot.sound |
| P_subset_NP | propext, Classical.choice, Quot.sound |
| NTM.certificateStep_sound | propext, Classical.choice, Quot.sound |
| NTM.exists_certificateStep | propext, Classical.choice, Quot.sound |
| NTM.replayPathCertificate_sound | propext, Classical.choice, Quot.sound |
| NTMPath.exists_pathCertificate | propext, Classical.choice, Quot.sound |
| NTM.acceptingPath_iff_verifyPathCertificate | propext, Classical.choice, Quot.sound |
| NTMDecidesWithin.acceptingCertificate_iff | propext, Classical.choice, Quot.sound |
| NTMDecidesWithin.exists_polynomial_certificate | propext, Classical.choice, Quot.sound |
| NTM.stuck_is_halting | none |
| encodeFinOneHot_injective | propext |
| encodeMoveIndex_injective | propext, Classical.choice, Quot.sound |
| encodeNTMActionBitBlock_injective | propext, Classical.choice, Quot.sound |
| NTM.encodePathCertificate_injective | propext, Classical.choice, Quot.sound |
| NTM.encodePathCertificate_length | propext |
| NTM.encodePathCertificate_bitLength | propext |
| NTMDecidesWithin.exists_polynomial_bit_certificate | propext, Classical.choice, Quot.sound |
| decodeFinOneHot_encodeFinOneHot | propext, Classical.choice, Quot.sound |
| decodeMoveIndex_encodeMoveIndex | propext |
| decodeNTMActionBitBlock_encode | propext, Classical.choice, Quot.sound |
| NTM.decodeBitPathCertificate_encode | propext, Classical.choice, Quot.sound |
| NTM.decodeBitPathCertificate_length | propext, Classical.choice |
| NTM.verifyBitPathCertificate_encode | propext, Classical.choice, Quot.sound |
| NTM.verifyBitPathCertificate_sound | propext, Classical.choice, Quot.sound |
| NTM.acceptingPath_iff_verifyBitPathCertificate | propext, Classical.choice, Quot.sound |
| NTMDecidesWithin.acceptingBitCertificate_iff | propext, Classical.choice, Quot.sound |
| NTMDecidesWithin.exists_polynomial_verified_bit_witness | propext, Classical.choice, Quot.sound |
| decodeFinOneHot_sound | propext, Classical.choice, Quot.sound |
| decodeFinBitsPrefix_encode_append | propext, Quot.sound |
| decodeFlatNTMActionBitBlockPrefix_flatten_append | propext, Quot.sound |
| encodeFinBits_length | propext |
| flattenNTMActionBitBlock_length | propext, Classical.choice, Quot.sound |
| NTM.flattenBitPathCertificate_length | propext, Classical.choice, Quot.sound |
| NTM.decodeFlatBitPathCertificateAux_flatten | propext, Classical.choice, Quot.sound |
| NTM.decodeFlatBitPathCertificate_flatten | propext, Classical.choice, Quot.sound |
| NTM.verifyFlatBitPathCertificate_flatten | propext, Classical.choice, Quot.sound |
| NTM.verifyFlatBitPathCertificate_sound | propext, Classical.choice, Quot.sound |
| NTM.acceptingPath_iff_verifyFlatBitPathCertificate | propext, Classical.choice, Quot.sound |
| NTMDecidesWithin.acceptingFlatBitCertificate_iff | propext, Classical.choice, Quot.sound |
| NTMDecidesWithin.exists_polynomial_flat_verified_bit_witness | propext, Classical.choice, Quot.sound |
| NTM.nextConfigurations_eq_singleton_of_halting | propext, Classical.choice |
| NTMPath.append | propext, Classical.choice |
| NTMPath.split | propext, Classical.choice |
| NTMPath.final_eq_of_halting | propext, Classical.choice |
| NTMDecidesWithin.acceptingPath_anyLength_iff | propext, Classical.choice, Quot.sound |
| NTM.verifyFlatBitPathWitness_sound | propext, Classical.choice, Quot.sound |
| NTM.acceptingPath_iff_verifyFlatBitPathWitness | propext, Classical.choice, Quot.sound |
| NTMDecidesWithin.acceptingFlatBitPathWitness_iff | propext, Classical.choice, Quot.sound |
| NTM.verifyEncodedInputWitness_encode | propext, Classical.choice, Quot.sound |
| NTMDecidesWithin.acceptingEncodedInputWitness_iff | propext, Classical.choice, Quot.sound |
| NTMDecidesWithin.exists_polynomial_encoded_input_witness | propext, Classical.choice, Quot.sound |
| VerifierTapeCell.hasMarker_setMarker_same | propext |
| VerifierTapeCell.hasMarker_setMarker_other | propext, Classical.choice, Quot.sound |
| VerifierControlState.get_setBlockBit_same | propext |
| VerifierControlState.get_setBlockBit_other | propext |
| VerifierControlState.consumeBlockBit_stores | propext, Classical.choice, Quot.sound |
| VerifierControlState.resetBlock_offset | propext |
| VerifierControlState.resetBlock_buffer | propext |
| decodeVerifierControlState_encode | propext, Classical.choice, Quot.sound |
| encodeVerifierControlState_injective | propext, Classical.choice, Quot.sound |
| compileVerifierProgram_transition | propext, Classical.choice, Quot.sound |
| compileVerifierProgram_initialState | propext, Classical.choice, Quot.sound |
| decodeVerifierTapeSymbol_zeroInput | propext, Classical.choice, Quot.sound |
| decodeVerifierTapeSymbol_oneInput | propext, Classical.choice, Quot.sound |
| decodeVerifierTapeSymbol_blankInput | propext, Classical.choice, Quot.sound |
| NTM.verifierControlProgram | propext, Classical.choice, Quot.sound |
| NTM.oneTapeVerifier | propext, Classical.choice, Quot.sound |
| NTM.oneTapeVerifier_initialState | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.ext | propext, Quot.sound |
| NTM.decodeVerifierConfiguration_initial | propext, Classical.choice, Quot.sound |
| NTM.oneTapeVerifier_acceptingState_decoded | propext, Classical.choice, Quot.sound |
| NTM.oneTapeVerifier_rejectingState_decoded | propext, Classical.choice, Quot.sound |
| NTM.oneTapeVerifier_step_simulation | propext, Classical.choice, Quot.sound |
| NTM.oneTapeVerifier_run_simulation | propext, Classical.choice, Quot.sound |
| NTM.verifierControlProgram_tape_preserving | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_preserves_tape_of_phase | propext, Classical.choice, Quot.sound |
| VerifierCoreMarkerLayout.preserved_by_tape_eq | propext, Classical.choice, Quot.sound |
| VerifierCoreMarkerLayout.preserved_by_scan_step | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.initial_coreMarkersAbsent | propext, Classical.choice, Quot.sound |
| VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd | propext, Classical.choice, Quot.sound |
| NTM.verifierControlProgram_beforeOrigin_coreMarkersAbsent | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_preserves_coreMarkersAbsent_beforeOrigin | propext, Classical.choice, Quot.sound |
| NTM.verifierControlProgram_postOrigin_neverPreOrigin | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.initial_preOriginMarkerInvariant | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_preserves_preOriginMarkerInvariant | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_preserves_preOriginMarkerInvariant | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_fromInitial_setDataOrigin_coreMarkersAbsent | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_locateDelimiter_reaches_setDataOrigin | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_add_of_all_prefix_steps | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_scanInputEnd_reaches_returnToPrefix | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_returnToPrefix_reaches_locateDelimiter | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_initial_reaches_locateDelimiter | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_locateDelimiter_preserves_prefixCursor | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_returnToPrefixCursor_reaches_copyInput | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_encodedInputWitness_reaches_setDataOrigin_coreMarkersAbsent | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_encodedInputWitness_initializesCoreMarkers | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_setDataOrigin | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_seekDataCursorForWitness | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_readCertificateBlock_clearRawCursor | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_restoreRawCursorAfterRead | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_checkCertificateAction_clearWorkHead | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_advanceWorkHead_restoreWorkHead | propext, Classical.choice, Quot.sound |
| decodeVerifierTapeSymbol_encode | propext, Classical.choice, Quot.sound |
| encodeVerifierTapeSymbol_injective | propext, Classical.choice, Quot.sound |

These are the exact outputs for the selected declarations. The standard Lean dependencies shown above are recorded, not hidden. No custom axioms are introduced by this layer.

## Verified scope

The build validates:
- the deterministic one-tape machine definitions, polynomial-time decider contract, and P complement closure;
- finite-branch NTM transition/path semantics and the inclusion P subset NP;
- finite path-certificate construction, deterministic typed replay, and both path/certificate correspondence directions;
- an injective fixed-width Boolean block encoding of each path certificate;
- a total structural decoder for one-hot fields and stop-symbol payloads, with malformed-block rejection;
- canonical block/path encode-decode round trips and successful-parse length preservation;
- a flat `List Bool` serializer and fuel-bounded parser for fixed-width certificate blocks;
- exact flattening length `(q + g + 4) × T` for T path steps and parser round trips;
- soundness and completeness of the exact-step flat functional verifier against accepting NTM paths;
- equivalence between arbitrary finite accepting NTM paths and the time-independent flat-witness verifier;
- the self-delimiting single-string format `1^|x| 0 x w`, its decode round trip, and exact length `2|x| + 1 + |w|`;
- semantic equivalence between NTM language membership and acceptance by the one-string functional verifier;
- a polynomial bit-length bound for accepted flat witnesses and for the complete encoded instance/witness string;
- construction of the selected one-tape DTM candidate and its finite-control/tape alphabet encoding;
- the initial-configuration correspondence and one-step/bounded-run simulation between the compiled DTM and the structured verifier program;
- a one-step NTM head-displacement bound and its accumulation over arbitrary finite paths;
- the lower bound q + g + 4 >= 9 for every action block and the resulting strict arithmetic separation between the abstract witness-cursor offset and the simulated NTM head after any positive number of path steps;
- a structured core-marker layout requiring unique physical positions for `origin`, `rawCursor`, and `workHead`, with the raw cursor to the right of the work-head marker;
- the unchanged-symbol transition law for six scan phases, the resulting whole-tape preservation theorem, and conditional preservation of the core-marker layout across those successful scan steps;
- the raw initial configuration's global absence of `origin`, `dataCursor`, and `workHead` markers; the local pre-origin write-preservation lemma; one-step and bounded-run preservation of the global pre-origin marker invariant; derivation of the global `.setDataOrigin` absence precondition whenever a bounded run reaches that phase; and the conditional bounded scan from a `.locateDelimiter` configuration across `1^n 0` into `.setDataOrigin` in exactly `n + 1` steps;
- a bounded initial-to-`.locateDelimiter` execution for every nonempty raw bit string: the first cell is marked, the suffix is converted while preserving its raw values, the control returns left to the first-cell marker, and the run reaches `.locateDelimiter` in exactly `2 * (suffix.length + 1) + 1` steps;
- the full canonical `encodeInputWitness` bounded run to `.setDataOrigin`: for encoded length `L = 2|input| + 1 + |witness|`, exactly `2L + |input| + 2` steps reach that phase at position `|input| + 1`, with `origin`, `dataCursor`, and `workHead` absent globally; the next transition initializes all three uniquely at that same position;
- the bounded `.locateDelimiter` scan preserves the `prefixCursor` marker track pointwise at every tape position;
- the conditional bounded `.returnToPrefixCursor` scan enters `.copyInput` after exactly `distance + 1` steps when the marker is present at the starting cell and absent on the cells to its right; the tape is unchanged, and the helper is not yet instantiated on the actual canonical reached configuration;
- the `.setDataOrigin` local creation of unique `origin`/`dataCursor`/`workHead` markers under global absence preconditions;
- the `.seekDataCursorForWitness` local transfer from a unique `dataCursor` to a unique `rawCursor`, with global removal of `dataCursor` and preservation of `origin`/`workHead`;
- the per-bit `.readCertificateBlock` transition to a pending cursor at the new control head, with global removal of `rawCursor` and pointwise preservation of every other marker;
- the `.setRawCursorAfterRead` restoration of a unique `rawCursor`, with pointwise preservation of every other marker and the correct block-completion phase;
- the `.checkCertificateAction` work-head clear/move step after a validated nonterminal NTM action, with work-track update, block reset, side-bit update, global removal of `workHead`, and preservation of every other marker;
- the `.advanceWorkHead` restoration of a unique `workHead` marker at the target cell, with the control program's side-bit reset rule and pointwise preservation of every other marker.

## Remaining boundary

The time-independent functional verifier receives one `List Bool` containing both the instance and witness in self-delimiting form. Its semantic equivalence with the NTM decider and polynomial witness-size bound are kernel-checked. A one-tape DTM candidate is compiled from a finite-control verifier program, and the DTM is proved to simulate that program step by step and for bounded runs. The path head/cursor separation theorem establishes the abstract arithmetic bound. The physical core-marker layout is defined and is conditionally stable across six tape-preserving scan phases. The pre-origin layer is now global over bounded structured runs: the raw initial configuration has no core markers; the four local preparation phases preserve their absence at the scanned cell; the invariant is preserved by every successful step and cannot be re-entered after leaving the pre-origin phases; consequently, any bounded run whose control phase is `.setDataOrigin` has no `origin`, `dataCursor`, or `workHead` markers anywhere on the tape. This derives the global absence precondition required by `VerifierConfiguration.step_setDataOrigin`, conditional on the phase being reached. The initial-to-`.locateDelimiter` execution is now separately kernel-checked for every nonempty raw input string: it performs the first-cell initialization, scans the remaining bits to the first blank, returns to the unique first-cell `prefixCursor`, reaches `.locateDelimiter` after exactly `2 * (suffix.length + 1) + 1` steps, and preserves every raw input bit. The delimiter-scan segment is also formalized: from a configuration already in `.locateDelimiter`, `VerifierConfiguration.run_locateDelimiter_reaches_setDataOrigin` consumes `n` raw one-bits and the following zero in exactly `n + 1` steps, enters `.setDataOrigin`, and advances the control head past the delimiter. The local `.setDataOrigin` lemma creates unique `origin`, `dataCursor`, and `workHead` markers; `.seekDataCursorForWitness` transfers a unique `dataCursor` to a unique `rawCursor` and preserves `origin`/`workHead` under its explicit hypotheses. The per-bit raw-cursor pair and work-head transfer pair are kernel-checked under their stated local hypotheses. The canonical encoded-input bounded-run theorem does prove that the intended verifier execution reaches `.setDataOrigin` in exactly `2L + |input| + 2` steps and satisfies the global marker-absence precondition there; the next transition creates unique `origin`, `dataCursor`, and `workHead` markers. Two further scan lemmas are now formalized conditionally: the unary delimiter pass preserves the `prefixCursor` marker track, and the leftward `.returnToPrefixCursor` pass reaches `.copyInput` after `distance + 1` steps without changing the tape when the prefix-cursor position/absence hypotheses hold. The canonical composed theorem does not yet export that marker layout, so the return-scan lemma has not yet been applied to the actual reached configuration. The `.copyInput` loop to `prefixEnd`, reachable `.seekDataCursorForWitness` preconditions, later cursor/work-head transfer invariants, the global sign/position invariant, strict physical `workHead`/`rawCursor` separation, end-to-end acceptance equivalence, and the polynomial DTM transition bound remain open.

The work-head pair is also kernel-checked: `.checkCertificateAction` accepts only a decoded action allowed by the transition relation from a nonterminal simulated state, updates the simulated work symbol, clears the old `workHead`, moves the physical head by the selected action, resets the block buffer, preserves all other markers, and applies the control program's side-bit rule; `.advanceWorkHead` restores a unique `workHead` at the target cell, preserves all other markers, and resets the side bit exactly when that target is `origin`. The work-head lemmas are conditional on a unique marker at the scanned cell and global marker absence before restoration. They do not prove the global relation between `workHeadNegative` and the work-head's position relative to `origin`, nor the physical inequality `workHead < rawCursor` through the transfer. For an empty instance, the initial raw cursor may coincide with `origin` and `workHead`; an empty witness terminates without seeking the work head, while a nonempty witness moves the cursor to the cell right of the overlap on its first read/restore pair. The pre-origin global-absence invariant and `.setDataOrigin` precondition are closed for bounded runs and have now been applied to the actual canonical encoded-input execution. The next transition also creates unique `origin`, `dataCursor`, and `workHead` markers. The conditional return-to-prefix helper and delimiter prefix-cursor preservation helper are formalized, but their bridge to the actual encoded-input marker layout and the `.copyInput` loop remain open. Applying the `.seekDataCursorForWitness` preconditions, establishing the phase-indexed global marker/sign invariant and strict physical `workHead`/`rawCursor` separation, end-to-end acceptance equivalence, and the polynomial DTM transition bound also remain open. The polynomial-time DTM verifier characterization of NP therefore remains open.

This does not establish P = NP or P != NP. Polynomial-time reductions, SAT, Cook-Levin, and the proof-critical lower-bound/algorithmic route also remain open.
