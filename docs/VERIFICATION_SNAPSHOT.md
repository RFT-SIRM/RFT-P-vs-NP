# Verification snapshot — structured bit-block decoder and verifier

**Verified Lean source commit:** `244069d009e1d303b4d57a70267828a963e440a7`

**GitHub Actions:** [PR run 52391487934](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52391487934) · [push run 52391477980](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52391477980)

## CI result

| Job | Result |
|---|---|
| Lean formal foundation | SUCCESS |
| Project integrity — Python 3.11 | SUCCESS |
| Project integrity — Python 3.13 | SUCCESS |

The Lean job used the pinned Lean 4.37.1 toolchain and pinned Mathlib revision. It completed `lake build RFTPvsNP` and `lake env lean RFTPvsNP/AxiomAudit.lean`. Both the pull-request run and the push run completed all three jobs successfully.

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

These are the exact outputs for the selected declarations. The standard Lean dependencies shown above are recorded, not hidden. No custom axioms are introduced by this layer.

## Verified scope

The build validates:
- the deterministic one-tape machine definitions, polynomial-time decider contract, and P complement closure;
- finite-branch NTM transition/path semantics and the inclusion P subset NP;
- finite path-certificate construction, deterministic typed replay, and both path/certificate correspondence directions;
- an injective fixed-width Boolean block encoding of each path certificate;
- a total structural decoder for one-hot fields and stop-symbol payloads, with malformed-block rejection;
- canonical block/path encode-decode round trips and successful-parse length preservation;
- soundness of the block verifier and equivalence between accepted block certificates and accepting NTM paths;
- the exact bit-length formula (q + g + 4) × T for T path steps;
- the polynomial bit-length bound for accepted witnesses of polynomial-time NTM deciders.

## Remaining boundary

The decoder and verifier operate on `NTMBitPathCertificate q g`, a structured list of blocks with finite Boolean fields. This is not a flattened `List Bool` input representation. The project has not yet implemented a deterministic one-tape machine that parses a flat binary string and replays the path, nor proved a polynomial runtime bound for such a machine. The complete polynomial-time verifier characterization of NP therefore remains open.

This does not establish P = NP or P != NP. Polynomial-time reductions, SAT, Cook-Levin, and the proof-critical lower-bound/algorithmic route also remain open.
