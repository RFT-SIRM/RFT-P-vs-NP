# Verification snapshot — canonical one-tape state/work transfer

**Snapshot date:** 30 December 2026

**Verified Lean source commit:** `3c8a6b3dc86b93a74bc66c6bee3f26df2f146356`

**GitHub Actions:** [push run #641](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52765708048)

## CI result

| Job | Result |
|---|---|
| Lean formal foundation | SUCCESS |
| Project integrity — Python 3.11 | SUCCESS |
| Project integrity — Python 3.13 | SUCCESS |

The pinned Lean 4.37.1 toolchain and pinned Mathlib revision completed `lake build RFTPvsNP` and `lake env lean RFTPvsNP/AxiomAudit.lean`. Push run #641 passed all three jobs on commit `3c8a6b3dc86b93a74bc66c6bee3f26df2f146356`: Lean formal foundation, Python 3.11 integrity, and Python 3.13 integrity. The audit includes `VerifierTapeSymbol.workValue_updateCell_of_work` and the first-action semantic chain. The new helper and semantic declarations report only `propext`, `Classical.choice`, and `Quot.sound`; no project-defined axioms were introduced.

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
| `NTM.certificateStep_some_action_valid` | propext, Classical.choice, Quot.sound |
| `NTM.replayPathCertificate_cons_some_action_valid` | propext, Classical.choice, Quot.sound |
| `NTM.verifyFlatBitPathWitness_encodePathCertificate` | propext, Classical.choice, Quot.sound |
| `NTM.verifyFlatBitPathWitness_firstAction_valid` | propext, Classical.choice, Quot.sound |
| `NTM.verifyEncodedInputWitness_firstAction_valid` | propext, Classical.choice, Quot.sound |
| `VerifierTapeSymbol.workValue_updateCell_of_work` | propext, Classical.choice, Quot.sound |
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
| `encodeFinBits_getElem?_eq`, flattened-block tag/state/symbol/movement index lemmas | propext, Classical.choice, Quot.sound |
| `VerifierControlState.bufferedBlock_eq_of_flatten` | propext, Classical.choice, Quot.sound |
| `list_take_append_left_eq` | propext |
| `NTM.flattenBitPathCertificate_take_cons` and `NTM.flattenBitPathCertificate_encodePathCertificate_take_head` | propext, Classical.choice, Quot.sound |
| `CanonicalFirstBlockDecode` | propext, Classical.choice, Quot.sound |
| `VerifierConfiguration.run_encodedInputWitness_readsFirstBlock` | propext, Classical.choice, Quot.sound |
| `VerifierConfiguration.run_encodedInputWitness_decodesFirstBlock` | propext, Classical.choice, Quot.sound |
| `VerifierConfiguration.run_encodedInputWitness_decodesFirstPathCertificateStep` | propext, Classical.choice, Quot.sound |
| `VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack` | propext, Classical.choice, Quot.sound |
| `VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality` | propext, Classical.choice, Quot.sound |
| `VerifierConfiguration.step_seekOrigin_reaches_seekWorkHead` | propext, Classical.choice, Quot.sound |
| `VerifierConfiguration.step_seekWorkHead_reaches_checkCertificateAction` | propext, Classical.choice, Quot.sound |
| `VerifierConfiguration.run_seekOrigin_reaches_seekWorkHead` | propext, Classical.choice, Quot.sound |
| `VerifierConfiguration.run_seekOriginAndSeekWorkHead_reaches_checkCertificateAction` | propext, Classical.choice, Quot.sound |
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
| VerifierControlState.consumeBlockBits_succeeds | propext, Classical.choice, Quot.sound |
| VerifierControlState.consumeBlockBits_stores | propext, Classical.choice, Quot.sound |
| VerifierControlState.initialBlockAccumulator | propext |
| NTM.verifierControlProgram_preserves_initialBlockAccumulator | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_preserves_initialBlockAccumulator | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_preserves_initialBlockAccumulator | propext, Classical.choice, Quot.sound |
| NTM.verifierControlProgram_afterFirstCertificateRead_neverBefore | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.step_afterFirstCertificateRead_neverBefore | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_beforeFirstCertificateRead_of_final | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_preserves_initialBlockAccumulator_of_beforeFirstEndpoint | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_seekDataCursorForWitness_preserves_initialBlockAccumulator | propext, Classical.choice, Quot.sound |
| list_length_take_eq_of_le | propext, Classical.choice, Quot.sound |
| list_getElem?_take_of_lt | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_encodedInputWitness_readsFirstBlock | propext, Classical.choice, Quot.sound |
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
| VerifierTapeSymbol.rawValue_updateCell_of_raw | propext, Classical.choice, Quot.sound |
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
| VerifierConfiguration.run_locateDelimiter_preserves_tape_offDelimiter | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_returnToPrefixCursor_reaches_copyInput | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_copyInput_singleBit_cycle | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_copyInput_list | propext, Classical.choice, Quot.sound |
| list_getElem?_append_right_of_ge | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_seekDataCursorForWitness_reaches_readCertificateBlock | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_encodedInputWitness_reaches_seekDataCursorForWitness | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_encodedInputWitness_reaches_readCertificateBlock | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_encodedInputWitness_reaches_setDataOrigin_coreMarkersAbsent | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_encodedInputWitness_initializesCoreMarkers | propext, Classical.choice, Quot.sound |
| VerifierConfiguration.run_encodedInputWitness_reaches_copyInput | propext, Classical.choice, Quot.sound |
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
- the bounded `.locateDelimiter` scan preserves the `prefixCursor` marker track pointwise and changes no tape position other than the zero delimiter;
- the conditional bounded `.returnToPrefixCursor` scan reaches `.copyInput` in exactly `distance + 1` steps, without changing the tape; this helper is now instantiated on the actual canonical execution;
- preservation of the raw value under marker-only updates, and preservation of the payload `input ++ witness` at positions `|input| + 1 + i` through the canonical delimiter scan, the `.setDataOrigin` write, and the return-to-prefix scan;
- the actual canonical `run_encodedInputWitness_reaches_copyInput` result: phase `.copyInput`, head zero, `.prefixEnd` at `|input|`, unique core markers established by the preceding initialization transition, and raw payload preserved at every payload position;
- the one-bit `.copyInput` cycle and the finite-list induction theorem `VerifierConfiguration.run_copyInput_list`, which composes `n` cycles in exactly `n * (2 * tailLength + 7)` steps under explicit cursor/raw-source premises; it proves that every source bit is present on the work track, the previous work prefix and remaining raw suffix are preserved, `prefixEnd` is preserved globally, the `origin` and `workHead` marker tracks are preserved globally, and every bounded step exists;
- the canonical `run_encodedInputWitness_reaches_seekDataCursorForWitness` theorem instantiates the list copy: for nonempty input, `tailLength = |input| - 1`; for empty input, the zero-length copy takes the direct `.prefixEnd` transition. The resulting configuration enters `.seekDataCursorForWitness` with unique `dataCursor`, `origin`, and `workHead` markers at `|input| + 1`, no `rawCursor` marker present, and every witness bit still at raw-track position `2|input| + 1 + i`;
- `run_seekDataCursorForWitness_reaches_readCertificateBlock` proves the exact `distance + 1`-step scan. It reaches `.readCertificateBlock` with unique `rawCursor` at the target, global absence of `dataCursor`, preservation of unique `origin` and `workHead`, and the entire raw-value track unchanged;
- the actual canonical `run_encodedInputWitness_reaches_readCertificateBlock` theorem composes those results: the head and unique `rawCursor` are at `2|input| + 1`, `dataCursor` is absent globally, `origin` and `workHead` are preserved, and every `witness[i]` remains on the raw track at position `2|input| + 1 + i`.
- `VerifierControlState.consumeBlockBits_succeeds` proves a Boolean list can be consumed whenever its length fits the remaining fixed-width block capacity; `VerifierControlState.consumeBlockBits_stores` proves that successful consumption stores every bit at its consecutive offset and preserves prior writes. Both declarations are in `AxiomAudit` and have only `propext`, `Classical.choice`, and `Quot.sound` dependencies.
- `VerifierConfiguration.run_encodedInputWitness_readsFirstBlock` composes the actual canonical pre-read bounded-run segments, proves the canonical read state has an initial block accumulator, then instantiates the fixed-width reader for a witness with at least one complete block. It proves exactly `2 * (q + g + 4)` structured transitions, exact witness-bit positions in the final buffer, unique restoration of `rawCursor`, preservation of all other markers and the raw-value track, and transition to `.seekOrigin`. It also carries unique `origin` and `workHead` markers at `|input| + 1` at the read endpoint. Its axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
- the flattened-block index lemmas identify the tag at index 0, the q state bits at indices 1 through q, the g symbol bits immediately after the state field, and the three movement bits at the end of the block;
- `VerifierControlState.bufferedBlock_eq_of_flatten` reconstructs the complete `NTMActionBitBlock` from matching finite-control buffer positions;
- `CanonicalFirstBlockDecode` packages the canonical run from the encoded initial configuration through input-prefix copying, witness-cursor handoff, and complete first-block reading, together with the per-step progress facts, cursor restoration, preserved raw values, exact buffer content, and unique `origin`/`workHead` marker positions;
- `VerifierConfiguration.run_encodedInputWitness_decodesFirstBlock` adds exact block reconstruction and `decodeNTMActionBitBlock` round-trip under the explicit full-block and flattened-prefix premises;
- `VerifierConfiguration.run_encodedInputWitness_decodesFirstPathCertificateStep` instantiates the decoder result on the first symbol of flattened `choice :: rest` and retains the subsequent bounded scan to `.checkCertificateAction`. This is phase reachability only: it does not prove terminal acceptance or NTM transition membership;

- the `.setDataOrigin` local creation of unique `origin`/`dataCursor`/`workHead` markers under global absence preconditions, while preserving the raw value at the write position;
- the `.seekDataCursorForWitness` local transfer from a unique `dataCursor` to a unique `rawCursor`, with global removal of `dataCursor` and preservation of `origin`/`workHead`;
- the per-bit `.readCertificateBlock` transition to a pending cursor at the new control head, with global removal of `rawCursor` and pointwise preservation of every other marker;
- the `.setRawCursorAfterRead` restoration of a unique `rawCursor`, with pointwise preservation of every other marker and the correct block-completion phase;
- the `.checkCertificateAction` work-head clear/move step after a validated nonterminal NTM action, with work-track update, block reset, side-bit update, global removal of `workHead`, and preservation of every other marker;
- the `.advanceWorkHead` restoration of a unique `workHead` marker at the target cell, with the control program's side-bit reset rule and pointwise preservation of every other marker.

## Remaining boundary

The time-independent functional verifier receives one `List Bool` containing both the instance and witness in self-delimiting form. Its semantic equivalence with the NTM decider and polynomial witness-size bound are kernel-checked. A one-tape DTM candidate is compiled from a finite-control verifier program, and the DTM is proved to simulate that program step by step and for bounded runs. The path head/cursor separation theorem establishes the abstract arithmetic bound. The physical core-marker layout is defined and is conditionally stable across six tape-preserving scan phases. The pre-origin layer is global over bounded structured runs: the raw initial configuration has no core markers; the four local preparation phases preserve their absence at the scanned cell; the invariant is preserved by every successful step and cannot be re-entered after leaving the pre-origin phases.

The canonical encoded input is traced through the actual one-tape control program. The input-copy list theorem is instantiated on the canonical `.copyInput` state, including the empty-input branch. The subsequent `.seekDataCursorForWitness` scan creates a unique `rawCursor` at the first witness bit, removes `dataCursor` globally, and preserves `origin`, `workHead`, every raw tape value, and the simulated work value. The canonical read state has the pristine block accumulator: `blockOffset = 0`, an all-false `blockBuffer`, `simulatedState = M.initialState`, and `workHeadNegative = false.

For a witness containing at least one complete fixed-width block, `run_encodedInputWitness_readsFirstBlock` instantiates `run_readCertificateBlock_bits` on that canonical state. The first block is read in exactly `2 * (q + g + 4)` successful structured transitions. At the endpoint, the control phase is `.seekOrigin`, the head and unique `rawCursor` are at the next block position, the block offset is full, every stored buffer bit matches the corresponding witness bit, every non-raw marker is unchanged, and the complete raw-value track is unchanged. The theorem explicitly exposes the canonical bounded-run segment chain leading to the read state.

The first fixed-width block is reconstructed as an `NTMActionBitBlock` from its exact flattened positions. Under a complete-block bound and exact first-prefix equality, `run_encodedInputWitness_decodesFirstBlock` proves that the canonical read result's `bufferedBlock` equals the encoded symbol and that the structural decoder returns it. `run_encodedInputWitness_decodesFirstPathCertificateStep` applies this to the first symbol of flattened `choice :: rest`. The canonical package then scans to the unique `origin` marker and through `.seekWorkHead` to `.checkCertificateAction` at the unique `workHead` cell. The endpoint preserves the decoded buffer, simulated state, side bit, and scanned work value. It also proves `checked.control.simulatedState = (M.initialConfig input).state` and `(checked.tape checked.head).workValue M = (M.initialConfig input).tape (M.initialConfig input).head`. The initial suffix blank invariant covers every positive cell, including the empty-suffix case; input copying handles empty and nonempty input. Thus the physical representation bridge is closed.

At the functional NTM level, `certificateStep_some_action_valid` shows that a successful `some action` step requires membership in the current transition set and excludes terminal states. `replayPathCertificate_cons_some_action_valid` lifts this to the first symbol of a successfully replayed nonempty path certificate. `verifyFlatBitPathWitness_encodePathCertificate` connects the typed path verifier with its canonical flattened encoding, and `verifyFlatBitPathWitness_firstAction_valid` derives first-action membership from accepted flat witnesses. Finally, `verifyEncodedInputWitness_firstAction_valid` proves the same fact for the self-delimiting encoded input/witness string used by the functional verifier. `CanonicalFirstBlockDecode` now identifies the one-tape `.checkCertificateAction` simulated state and scanned work symbol with that initial NTM configuration. The immediate next proof is to compose semantic transition membership with those equalities, apply the one-tape action-update lemma, and restore the work-head marker.

The work-head pair is kernel-checked under its stated local hypotheses: `.checkCertificateAction` validates an NTM action, updates the simulated work symbol, clears the old `workHead`, moves the physical head, resets the block buffer, preserves other markers, and applies the side-bit rule; `.advanceWorkHead` restores a unique marker at the target and resets the side bit exactly at `origin`. These local results do not prove the global relation between `workHeadNegative` and the work-head's position relative to `origin`, nor the physical inequality `workHead < rawCursor` through the transfer.
This does not establish P = NP or P != NP. Polynomial-time reductions, SAT, Cook-Levin, and the proof-critical lower-bound/algorithmic route also remain open.
