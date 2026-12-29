# Current status

**Snapshot date:** 29 December 2026

**Verified Lean source commit:** `9d0773fa26dccb2f8c6be76a27d2bd8102a45a58`

**GitHub Actions:** [post-merge push run 52583386879](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52583386879)

## CI baseline

The verified push run passed all three jobs:

- Lean formal foundation — success.
- Project integrity — Python 3.11 — success.
- Project integrity — Python 3.13 — success.

The Lean job built `RFTPvsNP` with the pinned Lean 4.37.1 toolchain and executed `RFTPvsNP/AxiomAudit.lean`. The audit includes the path-head, cursor-separation, marker-scan, pre-origin invariant, raw-input-to-`.locateDelimiter` scan, canonical encoded-input-to-`.setDataOrigin` bounded run, reachable creation of unique core markers, initialization transfers, raw-cursor clear/restore, and work-head clear/move/restore declarations.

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
- the unary delimiter scan preserves the `prefixCursor` marker track at every tape position;
- from a `.returnToPrefixCursor` configuration with `prefixCursor` at the starting cell and absent on the `distance` cells to its right, the bounded scan reaches `.copyInput` after exactly `distance + 1` steps, at the starting cell, without modifying the tape. This helper is conditional; its marker-layout hypotheses have not yet been established for the actual canonical reached configuration;
- local `.setDataOrigin` creation and `.seekDataCursorForWitness` transfer lemmas, with explicit global absence/uniqueness preconditions and preservation facts;
- local per-bit raw-cursor clearing, pending-head phase, and unique restoration lemmas, with pointwise preservation of all other marker types;
- local work-head clearing/movement after a validated NTM action and unique restoration at the target cell, including the control program's local side-bit update rules.

The initial/pre-origin declarations are `VerifierConfiguration.initial_coreMarkersAbsent`, `VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd`, `NTM.verifierControlProgram_beforeOrigin_coreMarkersAbsent`, `VerifierConfiguration.step_preserves_coreMarkersAbsent_beforeOrigin`, `NTM.verifierControlProgram_postOrigin_neverPreOrigin`, `VerifierConfiguration.initial_preOriginMarkerInvariant`, `VerifierConfiguration.step_preserves_preOriginMarkerInvariant`, `VerifierConfiguration.run_preserves_preOriginMarkerInvariant`, and `VerifierConfiguration.run_fromInitial_setDataOrigin_coreMarkersAbsent`. The delimiter-/initialization-scan declarations are `VerifierConfiguration.run_scanInputEnd_reaches_returnToPrefix`, `VerifierConfiguration.run_returnToPrefix_reaches_locateDelimiter`, `VerifierConfiguration.run_initial_reaches_locateDelimiter`, `VerifierConfiguration.run_locateDelimiter_reaches_setDataOrigin`, `VerifierConfiguration.run_encodedInputWitness_reaches_setDataOrigin_coreMarkersAbsent`, and `VerifierConfiguration.run_encodedInputWitness_initializesCoreMarkers`. Two post-origin scan helpers are also kernel-checked conditionally: `VerifierConfiguration.run_locateDelimiter_preserves_prefixCursor` and `VerifierConfiguration.run_returnToPrefixCursor_reaches_copyInput`. The cursor-gap declarations are `NTM.nextConfigurations_head_bounds`, `NTMPath.head_bounds`, `NTMActionBitBlock.width_ge_nine`, and `NTMPath.head_before_witness_cursor`. The marker-scan preservation declarations are `NTM.verifierControlProgram_tape_preserving`, `VerifierConfiguration.step_preserves_tape_of_phase`, `VerifierCoreMarkerLayout.preserved_by_tape_eq`, and `VerifierCoreMarkerLayout.preserved_by_scan_step`. The initialization-transfer declarations are `VerifierConfiguration.step_setDataOrigin` and `VerifierConfiguration.step_seekDataCursorForWitness`. The per-bit cursor declarations are `VerifierConfiguration.step_readCertificateBlock_clearRawCursor` and `VerifierConfiguration.step_restoreRawCursorAfterRead`. The work-head transfer declarations are `VerifierConfiguration.step_checkCertificateAction_clearWorkHead` and `VerifierConfiguration.step_advanceWorkHead_restoreWorkHead`. Their exact axiom dependencies are recorded in `docs/VERIFICATION_SNAPSHOT.md`.

## Remaining proof obligations

The functional single-string verifier is formally equivalent to NTM language membership, but the one-tape DTM candidate is not yet proved equivalent to that functional verifier. In particular:

1. The canonical `encodeInputWitness input witness` initial tape reaches `.setDataOrigin` in a kernel-checked bounded run of exactly `2L + |input| + 2` steps, where `L = 2|input| + 1 + |witness|`; the pre-origin invariant proves global absence of all three core markers there, and the next step creates their unique positions. The delimiter scan also preserves the `prefixCursor` track. A separate conditional theorem proves that `.returnToPrefixCursor` reaches `.copyInput` after `distance + 1` steps when `prefixCursor` is at the starting cell and absent to its right. Still needed: export those exact marker facts from the canonical initial-to-`.locateDelimiter` / delimiter composition and transfer them through `.setDataOrigin`, apply the conditional return-scan theorem to the actual reached state, then prove the `.copyInput` loop reaches `prefixEnd` and `.seekDataCursorForWitness`. Establish the raw-cursor and work-head transfer hypotheses, phase-indexed side-of-origin invariant for `workHeadNegative`, and `workHeadPosition < rawCursorPosition` where required. Preserve empty-input and empty-witness cases explicitly.
2. Use the complete reachable marker invariant to prove end-to-end acceptance equivalence between `NTM.oneTapeVerifier` and `NTM.verifyEncodedInputWitness`.
3. Prove a polynomial bound on DTM transitions, including initialization, tape scans, block parsing, and path replay.

Polynomial-time reductions, SAT, Cook-Levin, machine-model equivalence, and a resolution of P versus NP remain open. No P = NP or P != NP claim is made.

## Next formal task

The next proof task is to bridge the conditional return-scan theorem to the actual encoded-input configuration: expose the unique `prefixCursor` at position zero and its absence on cells `1..|input|` from the initial/delimiter scan, transfer those facts through `.setDataOrigin`, and apply `run_returnToPrefixCursor_reaches_copyInput`. Then prove the `.copyInput` loop scans to `prefixEnd` and enters `.seekDataCursorForWitness`; the copy loop and the reachable transfer hypotheses remain open.
