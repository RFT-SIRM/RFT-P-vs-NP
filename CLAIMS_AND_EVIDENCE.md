# Claims and evidence ledger

## Status vocabulary

- OPEN_PROBLEM — the target question remains unresolved.
- INITIALIZED — scaffolding exists; no substantive theorem is implied.
- NOT_STARTED — no work completed for the item.
- CONJECTURAL — proposed statement or proof idea without complete proof.
- FINITE_TESTED — reproducible evidence for a stated finite range only.
- PROVED_CLASSICAL — complete human-readable proof with checked hypotheses.
- FORMALIZED — exact formal definition or proposition is represented in Lean, passes the pinned build, and has an explicit evidence boundary.
- BLOCKED — a named dependency or gap prevents progress.
- REJECTED — conjecture or route was refuted; counterexample or obstruction retained.
- PINNED_NOT_INTEGRATED — dependency revision is fixed, but no adapter or computation is claimed.

## Promotion rules

Passing a script, a plausible graph, selected solver results, or the mere presence of a Lean declaration is not sufficient for a mathematical theorem. Evidence must support the exact statement and all quantifiers.

For formal claims record the exact declaration, proposition or definition, hypotheses, imported declarations, axiom audit, and clean build. For finite claims record the exact range and replay command. For classical proofs retain the full proof and source comparison.

## Current ledger

| ID | Claim | Status | Boundary |
|---|---|---|---|
| PNP-001 | Determine whether P equals NP | OPEN_PROBLEM | No resolution is claimed. |
| BASE-001 | Binary input and language base types exist in Lean | FORMALIZED | Base types passed the pinned Lean build. |
| TM-001 | Deterministic one-tape configuration, transition, and bounded-run semantics are defined in Lean | FORMALIZED | Machine definitions and local semantics compile on the pinned toolchain; no multi-tape equivalence theorem. |
| P-001 | P is defined via the selected deterministic machine model and polynomial transition bounds | FORMALIZED | Definition and decider contract compile; no separation or completeness result. |
| P-COMP-001 | The selected class P is closed under language complement | FORMALIZED | P_complement_closed is kernel-checked. |
| NTM-001 | Finitely branching nondeterministic machine and exact-length path semantics are defined | FORMALIZED | NTMPath, successor existence, and all-path terminality contract compile; no verifier equivalence yet. |
| NP-DEF-001 | NP is defined by polynomially bounded finite-branching NTM acceptance | FORMALIZED | Machine-based definition; every accepted input has a polynomial-size single-string binary witness accepted by a time-independent functional verifier. A one-tape DTM candidate, local simulation, arithmetic head/cursor separation, scan-phase marker preservation, and two conditional initialization-transfer lemmas are formalized. The initialization lemmas prove the `.setDataOrigin` marker creation when the three markers were globally absent, and the `.seekDataCursorForWitness` transfer when the data cursor is unique and the raw cursor absent. Reachability of those hypotheses, per-bit cursor transfer, work-head transfer, end-to-end DTM acceptance equivalence, and the polynomial transition bound remain open. |
| P-NP-001 | P is a subset of NP | FORMALIZED | P_subset_NP is kernel-checked by singleton-branch embedding of DTM into NTM. |
| BIT-CERT-001 | NTM path certificates admit an injective fixed-width Boolean block encoding with polynomial total bit length | FORMALIZED | Each symbol uses q + g + 4 bits; path encoding is injective and has exact bit length (q + g + 4) × path length. This proves witness size, not deterministic verifier runtime. |
| BIT-VERIFIER-001 | Structured bit-block certificates admit total decoding and a sound verifier equivalent to accepting NTM paths | FORMALIZED | Canonical decode/encode round trips, malformed-block rejection, verifier soundness and both equivalence directions are kernel-checked; accepted witnesses retain a polynomial bit-length bound. Input remains a structured block list, not a flat `List Bool`. |
| FLAT-VERIFIER-001 | Flat Boolean path witnesses admit total parsing, sound verification, exact-step completeness, and polynomial witness-size bounds | FORMALIZED | `NTM.decodeFlatBitPathCertificate` parses the flattened fixed-width blocks; `NTM.verifyFlatBitPathCertificate` checks an explicit step count and structured replay. The exact-step soundness/completeness and polynomial flat-witness-size theorems pass the pinned build. |
| ENCODED-VERIFIER-001 | One self-delimiting binary string can encode an instance and an arbitrary-length accepting NTM path witness for a time-independent functional verifier | FORMALIZED | `encodeInputWitness` uses `1^|x| 0 x w`, with exact length `2|x| + 1 + |w|`. `NTM.verifyEncodedInputWitness` takes only the encoded string, parses the instance/witness pair, then verifies any finite accepting path. `NTMDecidesWithin.acceptingEncodedInputWitness_iff` proves semantic equivalence, and `NTMDecidesWithin.exists_polynomial_encoded_input_witness` proves polynomial encoded-witness size. |
| DTM-SIM-001 | The compiled one-tape DTM locally simulates its structured finite-control verifier program | FORMALIZED | `NTM.oneTapeVerifier` is constructed from `NTM.verifierControlProgram`; `NTM.oneTapeVerifier_step_simulation` and `NTM.oneTapeVerifier_run_simulation` are kernel-checked. This does not yet prove equivalence with the functional encoded-witness verifier. |
| CURSOR-GAP-001 | After t > 0 NTM path steps from head position zero, the simulated head lies strictly left of the abstract witness-cursor offset n + t(q + g + 4) | FORMALIZED | `NTM.nextConfigurations_head_bounds`, `NTMPath.head_bounds`, `NTMActionBitBlock.width_ge_nine`, and `NTMPath.head_before_witness_cursor` prove the arithmetic inequality. This is conditional on the abstract cursor offset; the correspondence to physical DTM marker positions remains open. |
| MARKER-SCAN-001 | A unique `origin`, `rawCursor`, and `workHead` layout with `workHead < rawCursor` is preserved by tape-preserving verifier scan phases | FORMALIZED | `NTM.verifierControlProgram_tape_preserving` proves that six scan phases rewrite the scanned symbol unchanged; `VerifierConfiguration.step_preserves_tape_of_phase` proves every tape cell remains unchanged; `VerifierCoreMarkerLayout.preserved_by_scan_step` therefore preserves uniqueness and ordering. The invariant is conditional: establishment from the initial configuration and preservation over cursor/work-head transfer microsteps are not yet proved. |
| MARKER-INIT-001 | Two initialization microsteps create and transfer core marker positions | FORMALIZED | `VerifierConfiguration.step_setDataOrigin` proves that `.setDataOrigin` creates unique `origin`, `dataCursor`, and `workHead` markers at the current cell when none of those markers exists anywhere before the step. `VerifierConfiguration.step_seekDataCursorForWitness` proves that, given a unique `dataCursor` at the head and no `rawCursor` anywhere, the step transfers it to a unique `rawCursor` at the same cell, globally removes `dataCursor`, and preserves `origin`/`workHead` at every tape position. These are local conditional transition lemmas, not proofs that their hypotheses hold on reachable runs. The raw cursor may coincide with `origin`/`workHead` for an empty instance; strict separation is not claimed by this row. |\n| VERIFIER-001 | The selected one-tape DTM accepts exactly the strings accepted by the functional verifier and runs in polynomial time | NOT_STARTED | A DTM candidate, local step/run simulation, arithmetic cursor separation, conditional scan-phase stability, and local initialization-transfer lemmas exist. Reachable-layout establishment, per-bit `rawCursor` transfer, `workHead` clear/move/restore, end-to-end acceptance equivalence with `NTM.verifyEncodedInputWitness`, and a polynomial transition bound including tape scans remain unproved. |
| AXIOM-001 | Selected formal declarations have recorded axiom dependencies | FORMALIZED | AxiomAudit records exact dependencies. The structured-block, flat-Boolean, arbitrary-length path, single-string verifier, DTM simulation, cursor-gap, marker-scan preservation, and two initialization-transfer declarations report only standard Lean dependencies among `propext`, `Classical.choice`, and `Quot.sound`; exact per-declaration output is recorded in `docs/VERIFICATION_SNAPSHOT.md`. No custom axioms are introduced. |
| SAT-001 | SAT is NP-complete under the project encoding | NOT_STARTED | Cook-Levin formalization is absent. |
| ARITHION-001 | ARITHION v0.2.1 is pinned as optional tooling | PINNED_NOT_INTEGRATED | No adapter or P/NP theorem is claimed. |
| BARRIER-001 | Known proof barriers are source-audited | NOT_STARTED | Bibliography exists; theorem-level analysis remains open. |
| CIRCUIT-001 | An unrestricted circuit lower bound sufficient for P != NP is proved | NOT_STARTED | No circuit lower bound is claimed. |
