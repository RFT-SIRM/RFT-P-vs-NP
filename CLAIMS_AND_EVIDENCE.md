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
| NP-DEF-001 | NP is defined by polynomially bounded finite-branching NTM acceptance | FORMALIZED | Machine-based definition; accepted paths have injectively encoded polynomial-size flat Boolean witnesses accepted by the functional verifier. Equivalence with polynomial-time deterministic one-tape verifiers remains open. |
| P-NP-001 | P is a subset of NP | FORMALIZED | P_subset_NP is kernel-checked by singleton-branch embedding of DTM into NTM. |
| BIT-CERT-001 | NTM path certificates admit an injective fixed-width Boolean block encoding with polynomial total bit length | FORMALIZED | Each symbol uses q + g + 4 bits; path encoding is injective and has exact bit length (q + g + 4) × path length. This proves witness size, not deterministic verifier runtime. |
| BIT-VERIFIER-001 | Structured bit-block certificates admit total decoding and a sound verifier equivalent to accepting NTM paths | FORMALIZED | Canonical decode/encode round trips, malformed-block rejection, verifier soundness and both equivalence directions are kernel-checked; accepted witnesses retain a polynomial bit-length bound. Input remains a structured block list, not a flat `List Bool`. |
| FLAT-VERIFIER-001 | Flat Boolean path witnesses admit total parsing, sound verification, exact-step completeness, and polynomial witness-size bounds | FORMALIZED | `NTM.decodeFlatBitPathCertificate` parses the flattened fixed-width blocks; `NTM.verifyFlatBitPathCertificate` checks the exact step count and structured replay. Theorems `NTM.verifyFlatBitPathCertificate_sound`, `NTM.acceptingPath_iff_verifyFlatBitPathCertificate`, `NTMDecidesWithin.acceptingFlatBitCertificate_iff`, and `NTMDecidesWithin.exists_polynomial_flat_verified_bit_witness` pass the pinned build. The input string and witness are still separate verifier arguments; this is not a one-tape machine execution or runtime theorem. |
| VERIFIER-001 | A deterministic one-tape machine reads a single binary encoding of the input and witness, parses it, and verifies the path in polynomial time | NOT_STARTED | The current flat verifier is a Lean function over separate `input` and `List Bool` witness arguments. A single self-delimiting input/witness encoding, DTM implementation, and explicit polynomial runtime proof remain open. |
| AXIOM-001 | Selected formal declarations have recorded axiom dependencies | FORMALIZED | AxiomAudit records exact dependencies. The new structured and flat Boolean decoder/verifier declarations report only standard Lean dependencies among `propext`, `Classical.choice`, and `Quot.sound`; exact per-declaration output is recorded in `docs/VERIFICATION_SNAPSHOT.md`. No custom axioms are introduced. |
| SAT-001 | SAT is NP-complete under the project encoding | NOT_STARTED | Cook-Levin formalization is absent. |
| ARITHION-001 | ARITHION v0.2.1 is pinned as optional tooling | PINNED_NOT_INTEGRATED | No adapter or P/NP theorem is claimed. |
| BARRIER-001 | Known proof barriers are source-audited | NOT_STARTED | Bibliography exists; theorem-level analysis remains open. |
| CIRCUIT-001 | An unrestricted circuit lower bound sufficient for P != NP is proved | NOT_STARTED | No circuit lower bound is claimed. |
