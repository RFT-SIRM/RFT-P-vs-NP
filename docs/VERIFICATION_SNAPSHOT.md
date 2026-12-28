# Verification snapshot — flat Boolean certificate parser and verifier

**Verified source commit:** `7f087c11ce43924c8336291af325d3e6e38cc705`

**GitHub Actions:** [PR run 52397336748](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52397336748) · [push run 52397326900](https://github.com/RFT-SIRM/RFT-P-vs-NP/actions/runs/52397326900)

## CI result

| Job | Result |
|---|---|
| Lean formal foundation | SUCCESS |
| Project integrity — Python 3.11 | SUCCESS |
| Project integrity — Python 3.13 | SUCCESS |

The Lean job used the pinned Lean 4.37.1 toolchain and pinned Mathlib revision. It completed `lake build RFTPvsNP` and `lake env lean RFTPvsNP/AxiomAudit.lean`. Both the pull-request run and the push run completed all three jobs successfully. Python integrity jobs passed on Python 3.11 and Python 3.13 in both runs.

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
- soundness and completeness of the flat functional verifier against accepting NTM paths;
- a polynomial bit-length bound for accepted flat witnesses of polynomial-time NTM deciders.

## Remaining boundary

The flat verifier receives the original instance and the flat Boolean witness as separate arguments. A single self-delimiting binary encoding of both arguments has not yet been defined. The verified parser/verifier functions are not an execution of the selected deterministic one-tape machine, and no DTM implementation or polynomial runtime bound has been proved. The complete polynomial-time deterministic-verifier characterization of NP therefore remains open.

This does not establish P = NP or P != NP. Polynomial-time reductions, SAT, Cook-Levin, and the proof-critical lower-bound/algorithmic route also remain open.
