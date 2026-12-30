# Current status

**Snapshot date:** 30 December 2026

**Verified working-branch source commit:** `99d48d09eaeda9d9f2b3934617ba3c9bf045c22e`

**GitHub Actions:** [witness-handoff push run #480](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52710230914)

## CI baseline

The verified push run #480 passed all three jobs on source commit `99d48d09eaeda9d9f2b3934617ba3c9bf045c22e`:

- Lean formal foundation — success.
- Project integrity — Python 3.11 — success.
- Project integrity — Python 3.13 — success.

The pinned Lean 4.37.1 job passed `lake build RFTPvsNP` and `lake env lean RFTPvsNP/AxiomAudit.lean`. The audit includes `list_getElem?_append_right_of_ge`, the canonical input-copy and witness-cursor handoff theorems, and the raw witness-track preservation theorem through `.readCertificateBlock`. The new helper and the affected cursor-handoff declarations report only `propext`, `Classical.choice`, and `Quot.sound`; no custom axioms are introduced.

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
- the canonical encoded-input run preserves the entire payload `input ++ witness` at positions `|input| + 1 + i` across delimiter recognition, `.setDataOrigin`, and the return to `.copyInput`;
- the one-bit `.copyInput` cycle and finite-list induction theorem are kernel-checked. `VerifierConfiguration.run_copyInput_list` composes the cycle for `bits.length` bits in exactly `bits.length * (2 * tailLength + 7)` steps under explicit unique-marker and raw-source premises; it proves each listed bit is copied to the work track, the pre-existing work prefix and remaining raw suffix are preserved, `prefixEnd` is preserved globally, and all bounded steps exist. The canonical theorem `run_encodedInputWitness_reaches_seekDataCursorForWitness` now instantiates this list theorem: for nonempty input, `tailLength = input.length - 1`; for empty input, it takes the direct `.prefixEnd` transition without a copy cycle;
- the canonical encoded-input run reaches `.seekDataCursorForWitness` after the input-copy phase, with the data cursor uniquely at `|input| + 1` before the scan, no `rawCursor` marker present, and the raw witness suffix still at positions `2 * |input| + 1 + i`;
- `run_seekDataCursorForWitness_reaches_readCertificateBlock` proves that the bounded cursor scan reaches `.readCertificateBlock` after exactly `distance + 1` steps. It establishes a unique `rawCursor` at the target, global absence of `dataCursor`, preservation of `origin` and `workHead`, and preservation of every tape cell's `rawValue`;
- the canonical theorem `run_encodedInputWitness_reaches_readCertificateBlock` composes the prior results: it reaches `.readCertificateBlock` at head `2 * |input| + 1`, has unique `rawCursor` there and no `dataCursor` anywhere, preserves `origin`/`workHead`, and proves every witness bit `witness[i]` remains on the raw track at position `2 * |input| + 1 + i`;
- local `.setDataOrigin` creation and `.seekDataCursorForWitness` transfer lemmas, with explicit global absence/uniqueness preconditions and preservation facts; the latter is now composed into an actual canonical bounded run through `.readCertificateBlock`;
- local per-bit raw-cursor clearing, pending-head phase, and unique restoration lemmas, with pointwise preservation of all other marker types;
- local work-head clearing/movement after a validated NTM action and unique restoration at the target cell, including the control program's local side-bit update rules.

The initial/pre-origin declarations are `VerifierConfiguration.initial_coreMarkersAbsent`, `VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd`, `NTM.verifierControlProgram_beforeOrigin_coreMarkersAbsent`, `VerifierConfiguration.step_preserves_coreMarkersAbsent_beforeOrigin`, `NTM.verifierControlProgram_postOrigin_neverPreOrigin`, `VerifierConfiguration.initial_preOriginMarkerInvariant`, `VerifierConfiguration.step_preserves_preOriginMarkerInvariant`, `VerifierConfiguration.run_preserves_preOriginMarkerInvariant`, and `VerifierConfiguration.run_fromInitial_setDataOrigin_coreMarkersAbsent`. The delimiter-/initialization-scan declarations include `VerifierConfiguration.run_scanInputEnd_reaches_returnToPrefix`, `VerifierConfiguration.run_returnToPrefix_reaches_locateDelimiter`, `VerifierConfiguration.run_initial_reaches_locateDelimiter`, `VerifierConfiguration.run_locateDelimiter_reaches_setDataOrigin`, `VerifierConfiguration.run_locateDelimiter_preserves_prefixCursor`, `VerifierConfiguration.run_locateDelimiter_preserves_tape_offDelimiter`, `VerifierConfiguration.run_encodedInputWitness_reaches_setDataOrigin_coreMarkersAbsent`, `VerifierConfiguration.run_encodedInputWitness_initializesCoreMarkers`, `VerifierConfiguration.run_encodedInputWitness_reaches_copyInput`, `VerifierConfiguration.run_encodedInputWitness_reaches_seekDataCursorForWitness`, `VerifierConfiguration.run_seekDataCursorForWitness_reaches_readCertificateBlock`, and `VerifierConfiguration.run_encodedInputWitness_reaches_readCertificateBlock`. The raw-track helpers `VerifierTapeSymbol.rawValue_updateCell_of_raw` and `list_getElem?_append_right_of_ge`, the per-step and bounded `.seekDataCursorForWitness` raw-value preservation proofs, the one-bit copy cycle, and finite-list composition are all included in `AxiomAudit`. The cursor-gap declarations are `NTM.nextConfigurations_head_bounds`, `NTMPath.head_bounds`, `NTMActionBitBlock.width_ge_nine`, and `NTMPath.head_before_witness_cursor`. The marker-scan preservation declarations are `NTM.verifierControlProgram_tape_preserving`, `VerifierConfiguration.step_preserves_tape_of_phase`, `VerifierCoreMarkerLayout.preserved_by_tape_eq`, and `VerifierCoreMarkerLayout.preserved_by_scan_step`. The initialization-transfer declarations are `VerifierConfiguration.step_setDataOrigin` and `VerifierConfiguration.step_seekDataCursorForWitness`. The per-bit cursor declarations are `VerifierConfiguration.step_readCertificateBlock_clearRawCursor` and `VerifierConfiguration.step_restoreRawCursorAfterRead`. The work-head transfer declarations are `VerifierConfiguration.step_checkCertificateAction_clearWorkHead` and `VerifierConfiguration.step_advanceWorkHead_restoreWorkHead`. Their exact axiom dependencies are recorded in `docs/VERIFICATION_SNAPSHOT.md`.

## Remaining proof obligations

The functional single-string verifier is formally equivalent to NTM language membership. The canonical one-tape execution is now kernel-checked through the first `.readCertificateBlock` phase, and the raw witness track is explicitly preserved through the cursor handoff. The one-tape DTM candidate is still not proved equivalent to the functional verifier. The remaining obligations are:

1. Instantiate `VerifierConfiguration.run_readCertificateBlock_bits` on the canonical `.readCertificateBlock` configuration. Expose and connect the initial block offset/buffer state to the first fixed-width segment of the encoded path witness; prove the actual sequence of reads, block decoding, valid-transition checks, and truncated/malformed-witness rejection. Preserve the empty-witness case explicitly.
2. Establish the global phase-indexed marker/sign invariant for `workHeadNegative`, including the physical ordering of `workHead` and `rawCursor` through origin seeking, work-head movement, and cursor restoration.
3. Use the complete reachable marker invariant and actual block-replay run to prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
4. Prove a polynomial bound on DTM transitions, including input initialization, tape scans, block parsing, and path replay.

Polynomial-time reductions, SAT, Cook-Levin, machine-model equivalence, and a resolution of P versus NP remain open. No P = NP or P != NP claim is made.

## Next formal task

Bridge the actual canonical `.readCertificateBlock` configuration to `VerifierConfiguration.run_readCertificateBlock_bits`: establish the control offset and initial buffer premises, connect each consumed bit to `witness[i]` at the proven raw-track positions, and prove that the fixed-width block decodes to the next NTM action. Then carry that action through the origin/work-head phases while maintaining a global marker/sign invariant; keep malformed, truncated, empty-witness, and empty-input cases explicit.
