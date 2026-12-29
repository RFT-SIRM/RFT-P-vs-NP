# Formal problem model

## Binary inputs

Inputs are finite binary strings. Lean represents an input as a list of Booleans and a decision language as a predicate on inputs.

## Deterministic machine model

RFTPvsNP/Machine.lean defines a deterministic one-tape Turing machine with finitely many states, a finite alphabet of at least three symbols, distinguished blank/zero/one symbols, a two-sided tape indexed by integers, a head position, a partial deterministic transition function, and left/stay/right moves. Accept and reject states are distinct and terminal.

The input is written from tape position zero; all other cells are blank. A transition writes the scanned cell and then moves the head. A nonterminal state with no transition is stuck and does not count as a successful decision.

Lean proves the local tape-update laws and that bounded execution leaves a terminal configuration unchanged. This is an explicit one-tape model. Polynomial-time equivalence with alternative machine conventions, including multi-tape machines, is not yet formalized.

## Bounded execution and P

The bounded execution function performs at most t transitions. Once a terminal state or undefined transition is reached, the configuration is frozen for the rest of the budget.

A function T is a polynomial time bound when fixed natural constants c and k exist, c > 0, such that T(n) <= c(n+1)^k for every n.

The decider contract requires every input to reach accept or reject within T(|x|), with acceptance exactly matching language membership. P is defined by existentially quantifying a finite machine and a polynomial time bound satisfying this contract.

This defines P relative to the selected one-tape model. It is not a proof that P differs from NP.

## Complement closure

The theorem P_complement_closed is kernel-checked. Given a machine deciding a language, swapHaltingStates exchanges accepting and rejecting states while preserving the initial state, alphabet, and transition function. The bounded run is unchanged. In a terminal configuration, rejection is equivalent to non-acceptance because the two terminal states are distinct.

Therefore the swapped machine decides the complement with the same time bound. This proves closure of P under language complement for the selected machine model.

## Nondeterministic machine model and NP

RFTPvsNP/Nondeterministic.lean defines a finitely branching one-tape nondeterministic machine. Each state/symbol pair has a finite list of possible transition actions. The tape, input encoding, state/alphabet conventions, and terminal states match the deterministic model.

The successor relation chooses one element of the finite transition list. Terminal configurations self-loop so shorter halting computations can be padded to a common time budget. A stuck nonterminal configuration also self-loops, but it remains nonterminal; the decider contract therefore rejects a machine if any such path is still stuck at the time limit.

NTMPath describes exact-length computation paths. Lean proves that every finite time budget admits at least one path. NTMDecidesWithin requires both:
- every path of the full time-bound length ends in an accepting or rejecting state;
- an input belongs to the language exactly when at least one path ends in the accepting state.

InNP and NP are defined from this finite-branching machine model and polynomial bounds. This is the machine-based definition used by the project. The project also proves equivalence between NTM language membership and existence of a single-string witness accepted by a time-independent functional Lean verifier. The remaining gap is realizing that verifier by a polynomial-time one-tape DTM.

## Path certificates and binary witness size

RFTPvsNP/PathCertificates.lean represents one step of an NTM path by either a stop symbol or a concrete transition action. It proves that replaying a valid certificate yields a genuine NTM path, and that every finite NTM path has a replayable certificate of the same length. For a polynomial-time NTM decider, this gives a polynomial bound on the number of finite-alphabet certificate symbols.

RFTPvsNP/BitCertificates.lean then encodes each symbol by an injective fixed-width Boolean block:
- one tag bit distinguishes a stop symbol from a transition;
- q one-hot bits encode the next state;
- g one-hot bits encode the written tape symbol;
- three one-hot bits encode the head movement.

For a fixed machine with q states and alphabet size g, each block has exactly q + g + 4 bit positions. The encoding of individual symbols and of complete path certificates is injective. A certificate for T path steps therefore has exactly (q + g + 4) × T bits.

Since q and g are constants of the fixed machine, a polynomial NTM time bound T(n) ≤ c(n + 1)^k gives a polynomial bit-length bound for accepting witnesses. The theorem `NTMDecidesWithin.exists_polynomial_bit_certificate` formalizes this implication.

### Structured block decoder and verifier

`RFTPvsNP/BitCertificateVerifier.lean` adds a total decoder for the fixed-width block representation. It scans each finite one-hot field structurally, accepts a transition field only when each state, symbol, and movement field has exactly one set bit, and accepts a stop symbol only when every payload bit is zero. Any malformed block makes the path decoder return `none`.

`NTM.verifyBitPathCertificate` takes the sequence of `NTMActionBitBlock` values, decodes it, and then invokes the existing typed path replay verifier. The Lean development proves canonical encode/decode round trips for symbols and paths, preservation of certificate length on successful decoding, soundness of accepted block sequences, equivalence between accepting NTM paths and accepted block certificates, and a polynomial bit-length bound for accepted witnesses of polynomial-time NTM deciders. The principal declarations are `NTM.decodeBitPathCertificate_encode`, `NTM.verifyBitPathCertificate_sound`, `NTM.acceptingPath_iff_verifyBitPathCertificate`, `NTMDecidesWithin.acceptingBitCertificate_iff`, and `NTMDecidesWithin.exists_polynomial_verified_bit_witness`.

### Flat Boolean witness parser and verifier

The same module serializes each finite field in index order with `encodeFinBits`, then serializes an action block with `flattenNTMActionBitBlock`. A complete path witness is flattened by `NTM.flattenBitPathCertificate` into an ordinary `List Bool`. The parser reads one fixed-width block at a time: `decodeFinBitsPrefix` consumes an exact finite field, `decodeFlatNTMActionBitBlockPrefix` consumes one complete block, and `NTM.decodeFlatBitPathCertificateAux` uses a decreasing block-count fuel bounded by the input length. The public `NTM.decodeFlatBitPathCertificate` rejects incomplete block fields and any block whose decoded one-hot/stop payload is malformed.

The development proves that the field and block parsers recover their canonical encodings, that every path flattening has exactly `(q + g + 4) × number-of-blocks` bits, and that parsing a flattened path recovers the original block sequence. `NTM.verifyFlatBitPathCertificate` accepts a flat witness only when parsing succeeds, the decoded block count equals the requested step count, and the structured path replay verifier accepts. The checked results include `NTM.verifyFlatBitPathCertificate_sound`, `NTM.acceptingPath_iff_verifyFlatBitPathCertificate`, `NTMDecidesWithin.acceptingFlatBitCertificate_iff`, and `NTMDecidesWithin.exists_polynomial_flat_verified_bit_witness`.

**Evidence boundary:** `NTM.verifyFlatBitPathCertificate` is the exact-step functional layer. The next layer removes the externally supplied step count and packages the input and witness into one string.

### Single-string functional verifier

`encodeInputWitness input witness` produces the self-delimiting binary string `1^|input| 0 input witness`. The unary prefix determines the input length; the first `|input|` payload bits are the instance and the remaining bits are the flat path witness. `decodeInputWitness` is total and rejects an unterminated length prefix or a truncated instance. Theorems `decodeInputWitness_encode` and `encodeInputWitness_length` prove the round trip and the exact length formula `2 * input.length + 1 + witness.length`.

`NTM.verifyEncodedInputWitness` now receives only `encoded : List Bool`; it does not receive a time-bound function or an externally supplied step count. It decodes the pair and runs `NTM.verifyFlatBitPathWitness`, which accepts exactly when all witness blocks parse and replay as a finite accepting NTM path.

The key semantic step is `NTMDecidesWithin.acceptingPath_anyLength_iff`. Under the NTM decider contract, every path at the time bound ends in an accepting state, rejecting state, or stuck state. Both terminal and stuck configurations have only their self-loop successor. Therefore a longer accepting path can be cut at the time bound without changing its endpoint, while a shorter accepting path can be padded at the accepting state. This proves that accepting paths of arbitrary finite length are equivalent to acceptance at the declared time bound. Consequently, `NTMDecidesWithin.acceptingEncodedInputWitness_iff` proves that language membership is equivalent to existence of a single encoded string accepted by the time-independent functional verifier.

Finally, `NTMDecidesWithin.exists_polynomial_encoded_input_witness` combines the polynomial path-witness bound with the exact encoding-length formula to prove that every accepted instance has a polynomial-length encoded witness.

**Evidence boundary:** this is a total Lean function over a finite binary list. Its semantic correspondence with the NTM decider and polynomial witness-size bound are kernel-checked. A separate one-tape DTM candidate is now defined below, but its acceptance behavior has not yet been proved equivalent to this functional verifier, and its polynomial transition bound remains open.
### One-tape DTM candidate and local simulation

`RFTPvsNP/VerifierTape.lean` defines a finite tape alphabet with raw-input, work-symbol, and marker fields, together with a finite control-state record for parsing and replaying path-witness blocks. `NTM.verifierControlProgram` is the structured one-cell transition program; `compileVerifierProgram` encodes that finite program as the repository's deterministic one-tape machine, and `NTM.oneTapeVerifier` selects the resulting DTM.

The checked simulation results include `NTM.decodeVerifierConfiguration_initial`, `NTM.oneTapeVerifier_step_simulation`, and `NTM.oneTapeVerifier_run_simulation`. They show that the compiled DTM's initial tape and bounded transitions decode to the structured program's initial configuration and bounded execution. This is a local implementation/simulation result. It does **not** yet prove that the machine accepts exactly when `NTM.verifyEncodedInputWitness` accepts, nor does it provide a polynomial upper bound on DTM transitions or tape scans.

A separate arithmetic result bounds the simulated NTM head and the abstract witness cursor. Every NTM transition changes the head by at most one cell, so after t steps from head position zero the head is at most t. Since accepting and rejecting states are distinct, q >= 2; the model also requires g >= 3. Therefore each action block has width q + g + 4 >= 9. For t > 0, the abstract cursor offset n + t(q + g + 4), where n is the instance length, is strictly greater than the final NTM head position. The declarations are `NTM.nextConfigurations_head_bounds`, `NTMPath.head_bounds`, `NTMActionBitBlock.width_ge_nine`, and `NTMPath.head_before_witness_cursor`.

This proves the arithmetic separation needed by the intended rightward return scan, conditional on the cursor being at that abstract offset and the physical work-head marker matching the NTM head. The source now also defines `VerifierCoreMarkerLayout`: unique physical positions for `origin`, `rawCursor`, and `workHead`, together with the ordering `workHeadPosition < rawCursorPosition`. For the six tape-preserving scan phases (`returnToPrefix`, `returnToPrefixCursor`, `seekDataCursor`, `seekOrigin`, `seekWorkHead`, and `returnToWitnessCursor`), Lean proves that the control program emits the scanned symbol unchanged, that the structured configuration step leaves every tape cell unchanged, and that an existing `VerifierCoreMarkerLayout` is carried to the next configuration with the same marker positions, uniqueness facts, and ordering. The declarations are `NTM.verifierControlProgram_tape_preserving`, `VerifierConfiguration.step_preserves_tape_of_phase`, `VerifierCoreMarkerLayout.preserved_by_tape_eq`, and `VerifierCoreMarkerLayout.preserved_by_scan_step`.

`VerifierConfiguration.step_setDataOrigin` now proves a local initialization fact: if `origin`, `dataCursor`, and `workHead` are all absent globally before a `.setDataOrigin` step, the resulting cell contains all three and each marker is globally unique. `VerifierConfiguration.step_seekDataCursorForWitness` proves a second local fact: if the `dataCursor` is unique at the current head and no `rawCursor` exists, the step moves the cursor marker to `rawCursor` at the same cell, removes `dataCursor` globally, and preserves `origin` and `workHead` at every position. Both declarations are in `RFTPvsNP/AxiomAudit.lean`; the pinned CI audit reports only `propext`, `Classical.choice`, and `Quot.sound` for each.

`VerifierConfiguration.initial_coreMarkersAbsent` proves that the raw input configuration starts with no `origin`, `dataCursor`, or `workHead` marker anywhere on the tape. `VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd` proves that the delimiter-marking write leaves every other marker flag unchanged. `NTM.verifierControlProgram_beforeOrigin_coreMarkersAbsent` proves that, in `.initializeInput`, `.scanInputEnd`, `.returnToPrefix`, and `.locateDelimiter`, a successful local transition cannot create any of the three core markers on the scanned/written symbol when they are absent there before the step. These are deliberately local facts: no configuration-level induction through the entire preparation sequence has yet been established, so the global absence precondition for `.setDataOrigin` is not yet derived from the initial state.

`VerifierConfiguration.step_readCertificateBlock_clearRawCursor` formalizes the first per-bit transfer. Under `.readCertificateBlock`, a readable raw bit, successful `consumeBlockBit`, and the condition that any existing `rawCursor` marker is located at the scanned head, it proves that the step moves the control head right, enters `.setRawCursorAfterRead`, leaves no `rawCursor` marker anywhere, and preserves every non-raw marker at every tape position. The uniqueness premise does not itself prove that a marker exists or that the premise holds on reachable runs; it is intended to be supplied by the phase-indexed reachable invariant.

`VerifierConfiguration.step_restoreRawCursorAfterRead` formalizes the second half. If the `rawCursor` is absent globally in `.setRawCursorAfterRead`, the step places it at the current control-head cell and proves it is globally unique; it preserves all other markers and selects `.seekOrigin` exactly when the fixed-width block has just completed, otherwise returning to `.readCertificateBlock`. These two local lemmas are kernel-checked, but the complete reachable invariant and its hypotheses remain open.

`VerifierConfiguration.step_checkCertificateAction_clearWorkHead` formalizes the first work-head transfer. Under `.checkCertificateAction`, a decoded action that is allowed by the current NTM transition relation, a nonterminal simulated state, and a unique work-head marker at the scanned cell, it proves that the work track is updated, the old `workHead` marker is removed globally, the physical head moves by the selected action, the other marker tracks are unchanged, the block buffer is reset, and `workHeadNegative` follows the program's local rule: when the old work-head cell is `origin`, it is true exactly for a left move; otherwise the previous side bit is retained.

`VerifierConfiguration.step_advanceWorkHead_restoreWorkHead` formalizes the second work-head transfer. Assuming the work-head marker is absent globally in `.advanceWorkHead`, it proves that the marker is restored uniquely at the current physical head, the control returns to `.returnToWitnessCursor`, all other marker tracks remain unchanged, and the side bit is reset to false exactly when the target cell is `origin`; otherwise it is carried forward. The two local lemmas match the program's clear/move/restore behavior, but do not by themselves prove the side-of-origin invariant `workHeadNegative ↔ workHeadPosition < originPosition`, establish the hypotheses from reachable configurations, or prove that the work-head remains left of `rawCursor` throughout the transfer.

For a zero-length instance, the raw cursor may initially coincide with `origin` and `workHead`. An empty witness terminates in `.readCertificateBlock` without seeking the work head. For a nonempty witness, the first raw bit is advanced to the next physical cell by the read/restore pair, removing the initial overlap before the machine seeks the simulated work head. Reachable establishment of all marker preconditions, the phase-indexed global marker/sign invariant, end-to-end acceptance equivalence, and the polynomial DTM transition bound remain open.


## Deterministic machines embed into NP

Deterministic machines are embedded as nondeterministic machines with zero or one successor for each state/symbol pair. Lean proves that every path in this embedding has exactly the same endpoint as the original deterministic run. It follows that
[
mathbf Psubseteqmathbf{NP}.
]

This is a kernel-checked inclusion theorem for the project’s selected machine definitions. It does not prove the reverse inclusion or decide whether P equals NP.

## Reductions and SAT

A polynomial-time many-one reduction from A to B is a polynomial-time computable mapping f with x in A iff f(x) is in B. Output-size and construction-time bounds are part of the statement.

SAT will use a canonical Boolean-formula encoding and explicit malformed-input rejection. Cook-Levin requires two-way correctness and polynomial resource bounds. The equivalence P = NP iff SAT is in P will be proved locally after those foundations exist.

## Circuit complexity

A Boolean circuit family is non-uniform; P/poly is distinct from uniform P. A proof that NP is not contained in P/poly would imply P != NP because P is contained in P/poly. This is stronger than P != NP, not equivalent to it. Every lower bound must state its basis, size/depth measure, uniformity, and encoding.

## Formalization order

1. Binary inputs and languages.
2. Deterministic machine configurations and transitions.
3. Bounded execution, deciders, polynomial bounds, P, and complement closure.
4. Nondeterministic paths, all-path time bounds, NP, and P subset NP.
5. Polynomial-time verifier characterization of NP.
6. Polynomial-time reductions.
7. SAT encoding and Cook-Levin.
8. One proof-critical lower-bound or algorithmic route.

Items 1-4 and the functional single-string verifier equivalence are represented in Lean. The end-to-end polynomial-time one-tape DTM verifier characterization, reductions, and SAT foundation remain open.
