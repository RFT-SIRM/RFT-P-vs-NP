import Mathlib
import RFTPvsNP.BitCertificates

namespace RFTPvsNP

/-- Check whether every bit in a finite field is zero by a structural scan. -/
def allFalseFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, bits =>
      if bits 0 then false else allFalseFin n (fun i => bits i.succ)

/-- A constant-zero finite field passes the structural zero scan. -/
theorem allFalseFin_const_false (n : Nat) :
    allFalseFin n (fun _ => false) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [allFalseFin, ih]

/--
Decode a one-hot field by scanning its finite positions from left to right.
The decoder returns an index exactly when one position is true.
-/ 
def decodeFinOneHot : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, bits =>
      if bits 0 then
        if allFalseFin n (fun i => bits i.succ) then some 0 else none
      else
        (decodeFinOneHot n (fun i => bits i.succ)).map Fin.succ

/-- Every canonical one-hot field decodes to its original index. -/
@[simp]
theorem decodeFinOneHot_encodeFinOneHot {n : Nat} (index : Fin n) :
    decodeFinOneHot n (encodeFinOneHot index) = some index := by
  induction n with
  | zero =>
      exact Fin.elim0 index
  | succ n ih =>
      cases index using Fin.cases with
      | zero =>
          simp [decodeFinOneHot, encodeFinOneHot,
            allFalseFin_const_false]
      | succ index =>
          have hNotZero : (0 : Fin (n + 1)) ≠ Fin.succ index := by
            intro h
            have hVal := congrArg Fin.val h
            simp at hVal
          have hTail :
              (fun i : Fin n => decide (i = index)) =
                encodeFinOneHot index := rfl
          simp [decodeFinOneHot, encodeFinOneHot, hNotZero,
            hTail, ih index]

/--
A successful one-hot decode proves that the entire field is the canonical
one-hot encoding of the returned index. Thus malformed multi-hot, empty,
and wrong-width fields cannot be decoded as an index.
-/
theorem allFalseFin_eq_true_iff (n : Nat) (bits : Fin n → Bool) :
    allFalseFin n bits = true ↔ ∀ i, bits i = false := by
  induction n with
  | zero =>
      simp [allFalseFin]
  | succ n ih =>
      constructor
      · intro h i
        cases i using Fin.cases with
        | zero =>
            cases hbit : bits 0 with
            | false => rfl
            | true => simp [allFalseFin, hbit] at h
        | succ i =>
            have hzero : bits 0 = false := by
              cases hbit : bits 0 with
              | false => rfl
              | true => simp [allFalseFin, hbit] at h
            have htail : allFalseFin n (fun j => bits j.succ) = true := by
              simpa [allFalseFin, hzero] using h
            exact (ih (fun j => bits j.succ)).1 htail i
      · intro h
        have hzero : bits 0 = false := h 0
        have htail : ∀ j : Fin n, bits j.succ = false := fun j => h j.succ
        have htailZero : allFalseFin n (fun j => bits j.succ) = true :=
          (ih (fun j => bits j.succ)).2 htail
        simp [allFalseFin, hzero, htailZero]

theorem decodeFinOneHot_sound {n : Nat} (bits : Fin n → Bool)
    (index : Fin n)
    (hDecode : decodeFinOneHot n bits = some index) :
    bits = encodeFinOneHot index := by
  induction n with
  | zero =>
      exact Fin.elim0 index
  | succ n ih =>
      cases index using Fin.cases with
      | zero =>
          have hzero : bits 0 = true := by
            cases hbit : bits 0 with
            | true => rfl
            | false =>
                cases hrec : decodeFinOneHot n (fun i => bits i.succ) with
                | none => simp [decodeFinOneHot, hbit, hrec] at hDecode
                | some decoded => simp [decodeFinOneHot, hbit, hrec] at hDecode
          have htail : allFalseFin n (fun i => bits i.succ) = true := by
            cases hfield : allFalseFin n (fun i => bits i.succ) with
            | true => rfl
            | false => simp [decodeFinOneHot, hzero, hfield] at hDecode
          have hall := (allFalseFin_eq_true_iff n _).1 htail
          funext position
          cases position using Fin.cases with
          | zero => simpa [encodeFinOneHot] using hzero
          | succ position => simp [encodeFinOneHot, hall position]
      | succ index =>
          have hzero : bits 0 = false := by
            cases hbit : bits 0 with
            | false => rfl
            | true =>
                cases hfield : allFalseFin n (fun i => bits i.succ) with
                | false => simp [decodeFinOneHot, hbit, hfield] at hDecode
                | true =>
                    have hBad : (0 : Fin (n + 1)) = Fin.succ index := by
                      simpa [decodeFinOneHot, hbit, hfield] using hDecode
                    have hval := congrArg Fin.val hBad
                    simp at hval
          have htail : decodeFinOneHot n (fun i => bits i.succ) = some index := by
            cases hdecoded : decodeFinOneHot n (fun i => bits i.succ) with
            | none => simp [decodeFinOneHot, hzero, hdecoded] at hDecode
            | some decoded =>
                have hEq : Fin.succ decoded = Fin.succ index := by
                  simpa [decodeFinOneHot, hzero, hdecoded] using hDecode
                have hIndex : decoded = index := by
                  apply Fin.ext
                  have hval := congrArg Fin.val hEq
                  simpa using hval
                subst decoded
                rfl
          have hfields :
              (fun i : Fin n => bits i.succ) = encodeFinOneHot index :=
            ih (fun i => bits i.succ) index htail
          have hnotZero : (0 : Fin (n + 1)) ≠ Fin.succ index := by
            intro h
            have hval := congrArg Fin.val h
            simp at hval
          funext position
          cases position using Fin.cases with
          | zero => simpa [encodeFinOneHot, hnotZero] using hzero
          | succ position =>
              have hAt := congrFun hfields position
              simpa [encodeFinOneHot] using hAt

/-- Serialize a finite Boolean field in its canonical index order. -/
def encodeFinBits : (n : Nat) → (Fin n → Bool) → List Bool
  | 0, _ => []
  | n + 1, bits => bits 0 :: encodeFinBits n (fun i => bits i.succ)

/-- The function assembled from a head bit and its finite tail is exact. -/
theorem finCases_eta {n : Nat} (bits : Fin (n + 1) → Bool) :
    Fin.cases (bits 0) (fun i => bits i.succ) = bits := by
  funext i
  cases i using Fin.cases <;> rfl

/--
Read exactly n bits from the front of a Boolean list, returning the decoded
finite field and the unconsumed suffix. Short inputs are rejected.
-/
def decodeFinBitsPrefix :
    (n : Nat) → List Bool → Option ((Fin n → Bool) × List Bool)
  | 0, input => some (Fin.elim0, input)
  | n + 1, [] => none
  | n + 1, bit :: rest =>
      (decodeFinBitsPrefix n rest).map fun result =>
        (Fin.cases bit result.1, result.2)

/-- A serialized finite field is read back exactly, preserving its suffix. -/
theorem decodeFinBitsPrefix_encode_append (n : Nat)
    (bits : Fin n → Bool) (suffix : List Bool) :
    decodeFinBitsPrefix n (encodeFinBits n bits ++ suffix) =
      some (bits, suffix) := by
  induction n generalizing suffix with
  | zero =>
      have hBits : (Fin.elim0 : Fin 0 → Bool) = bits := by
        funext i
        exact Fin.elim0 i
      simp [encodeFinBits, decodeFinBitsPrefix, hBits]
  | succ n ih =>
      simp only [encodeFinBits, List.cons_append, decodeFinBitsPrefix]
      rw [ih (fun i => bits i.succ) suffix]
      simp [finCases_eta]

/-- Flatten one fixed-width transition block into a contiguous bit string. -/
def flattenNTMActionBitBlock (q g : Nat)
    (block : NTMActionBitBlock q g) : List Bool :=
  block.tag ::
    (encodeFinBits q block.stateBits ++
      encodeFinBits g block.symbolBits ++
      encodeFinBits 3 block.moveBits)

/--
Parse one fixed-width action block from the front of a flat binary input.
Exactly q + g + 4 bits are consumed; the remaining suffix is returned.
-/
def decodeFlatNTMActionBitBlockPrefix (q g : Nat) :
    List Bool → Option (NTMActionBitBlock q g × List Bool)
  | [] => none
  | tag :: payload =>
      match decodeFinBitsPrefix q payload with
      | none => none
      | some (stateBits, rest₁) =>
          match decodeFinBitsPrefix g rest₁ with
          | none => none
          | some (symbolBits, rest₂) =>
              match decodeFinBitsPrefix 3 rest₂ with
              | none => none
              | some (moveBits, rest₃) =>
                  some ({ tag, stateBits, symbolBits, moveBits }, rest₃)

/-- Flattening a block and parsing it consumes precisely that block. -/
theorem decodeFlatNTMActionBitBlockPrefix_flatten_append
    (q g : Nat) (block : NTMActionBitBlock q g)
    (suffix : List Bool) :
    decodeFlatNTMActionBitBlockPrefix q g
        (flattenNTMActionBitBlock q g block ++ suffix) =
      some (block, suffix) := by
  cases block with
  | mk tag stateBits symbolBits moveBits =>
      simp [flattenNTMActionBitBlock,
        decodeFlatNTMActionBitBlockPrefix,
        decodeFinBitsPrefix_encode_append, List.cons_append,
        List.append_assoc]

/-- Flatten a sequence of bit blocks into one ordinary Boolean input string. -/
def NTM.flattenBitPathCertificate (M : NTM q g) :
    NTMBitPathCertificate q g → List Bool
  | [] => []
  | block :: rest =>
      flattenNTMActionBitBlock q g block ++ M.flattenBitPathCertificate rest

/-- Parse a flat binary input using a decreasing block-count fuel. -/
def NTM.decodeFlatBitPathCertificateAux (M : NTM q g) :
    Nat → List Bool → Option (NTMBitPathCertificate q g)
  | 0, [] => some []
  | 0, _ :: _ => none
  | Nat.succ _, [] => some []
  | Nat.succ fuel, input =>
      match decodeFlatNTMActionBitBlockPrefix q g input with
      | none => none
      | some (block, rest) =>
          match M.decodeFlatBitPathCertificateAux fuel rest with
          | none => none
          | some blocks => some (block :: blocks)

/-- Parse a flat binary input into a sequence of fixed-width certificate blocks. -/
def NTM.decodeFlatBitPathCertificate (M : NTM q g) (input : List Bool) :
    Option (NTMBitPathCertificate q g) :=
  M.decodeFlatBitPathCertificateAux input.length input

/-- The flat encoding length is exactly the number of fields in the block. -/
theorem encodeFinBits_length (n : Nat) (bits : Fin n → Bool) :
    (encodeFinBits n bits).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encodeFinBits, ih]

/-- Every flattened action block has exactly q + g + 4 bits. -/
theorem flattenNTMActionBitBlock_length (q g : Nat)
    (block : NTMActionBitBlock q g) :
    (flattenNTMActionBitBlock q g block).length =
      NTMActionBitBlock.width q g := by
  simp [flattenNTMActionBitBlock, NTMActionBitBlock.width,
    encodeFinBits_length, List.length_append]
  omega

/-- A flat path encoding has exactly one fixed-width block per step. -/
theorem NTM.flattenBitPathCertificate_length (M : NTM q g)
    (blocks : NTMBitPathCertificate q g) :
    (M.flattenBitPathCertificate blocks).length =
      NTMActionBitBlock.width q g * blocks.length := by
  induction blocks with
  | nil =>
      rfl
  | cons block rest ih =>
      simp [NTM.flattenBitPathCertificate,
        flattenNTMActionBitBlock_length, ih,
        NTMActionBitBlock.width, Nat.mul_succ]
      omega

/-- The fuel parser decodes every flat encoding with sufficient block fuel. -/
theorem NTM.decodeFlatBitPathCertificateAux_flatten (M : NTM q g)
    (fuel : Nat) (blocks : NTMBitPathCertificate q g)
    (hBound : (M.flattenBitPathCertificate blocks).length ≤ fuel) :
    M.decodeFlatBitPathCertificateAux fuel
      (M.flattenBitPathCertificate blocks) = some blocks := by
  induction blocks generalizing fuel with
  | nil =>
      cases fuel <;> rfl
  | cons block rest ih =>
      have hWidth : 0 < NTMActionBitBlock.width q g := by
        simp [NTMActionBitBlock.width]
      cases fuel with
      | zero =>
          rw [NTM.flattenBitPathCertificate_length M (block :: rest)] at hBound
          simp only [List.length_cons, Nat.mul_succ] at hBound
          omega
      | succ fuel =>
          have hRestBound :
              (M.flattenBitPathCertificate rest).length ≤ fuel := by
            rw [NTM.flattenBitPathCertificate_length M rest]
            rw [NTM.flattenBitPathCertificate_length M (block :: rest)] at hBound
            simp only [List.length_cons, Nat.mul_succ] at hBound
            omega
          change
            (match decodeFlatNTMActionBitBlockPrefix q g
                (flattenNTMActionBitBlock q g block ++
                  M.flattenBitPathCertificate rest) with
            | none => none
            | some (parsed, suffix) =>
                match M.decodeFlatBitPathCertificateAux fuel suffix with
                | none => none
                | some parsedRest => some (parsed :: parsedRest)) =
              some (block :: rest)
          rw [decodeFlatNTMActionBitBlockPrefix_flatten_append]
          simp [ih fuel hRestBound]

/-- Flattening a block certificate and parsing it recovers every block. -/
theorem NTM.decodeFlatBitPathCertificate_flatten (M : NTM q g)
    (blocks : NTMBitPathCertificate q g) :
    M.decodeFlatBitPathCertificate (M.flattenBitPathCertificate blocks) =
      some blocks := by
  unfold NTM.decodeFlatBitPathCertificate
  exact M.decodeFlatBitPathCertificateAux_flatten
    (M.flattenBitPathCertificate blocks).length blocks (by omega)

/-- Decode the three canonical movement indices. -/
def decodeMoveIndex (index : Fin 3) : Move :=
  if index.val = 0 then .left
  else if index.val = 1 then .stay
  else .right

@[simp]
theorem decodeMoveIndex_encodeMoveIndex (movement : Move) :
    decodeMoveIndex (encodeMoveIndex movement) = movement := by
  cases movement <;> simp [decodeMoveIndex, encodeMoveIndex]

/-- Test whether every bit in a finite field is zero. -/
def NTMActionBitBlock.fieldIsZero {n : Nat} (bits : Fin n → Bool) : Bool :=
  decide (∀ i, bits i = false)

/--
Decode and validate one fixed-width action block.

A zero tag is the stop symbol and is accepted only if every payload bit is
zero. A one tag requires valid one-hot state, tape-symbol, and movement
fields. Every malformed block is rejected.
-/ 
def decodeNTMActionBitBlock (q g : Nat)
    (block : NTMActionBitBlock q g) :
    Option (Option (NTMAction q g)) :=
  if block.tag then
    match decodeFinOneHot q block.stateBits,
        decodeFinOneHot g block.symbolBits,
        decodeFinOneHot 3 block.moveBits with
    | some nextState, some writtenSymbol, some movement =>
        some (some (nextState, writtenSymbol, decodeMoveIndex movement))
    | _, _, _ => none
  else if
      NTMActionBitBlock.fieldIsZero block.stateBits &&
      NTMActionBitBlock.fieldIsZero block.symbolBits &&
      NTMActionBitBlock.fieldIsZero block.moveBits then
    some none
  else
    none

/-- Canonically encoded transition and stop symbols decode exactly. -/
theorem decodeNTMActionBitBlock_encode (q g : Nat)
    (choice : Option (NTMAction q g)) :
    decodeNTMActionBitBlock q g (encodeNTMActionBitBlock q g choice) =
      some choice := by
  cases choice with
  | none =>
      simp [decodeNTMActionBitBlock, encodeNTMActionBitBlock,
        NTMActionBitBlock.fieldIsZero]
  | some action =>
      simp [decodeNTMActionBitBlock, encodeNTMActionBitBlock,
        decodeMoveIndex_encodeMoveIndex]

/--
Decode a sequence of fixed-width path-certificate blocks.
The decoder is total: any malformed block makes the entire parse fail.
-/ 
def NTM.decodeBitPathCertificate (M : NTM q g) :
    NTMBitPathCertificate q g → Option (NTMPathCertificate q g)
  | [] => some []
  | block :: rest =>
      match decodeNTMActionBitBlock q g block,
          M.decodeBitPathCertificate rest with
      | some choice, some certificate => some (choice :: certificate)
      | _, _ => none

/-- Every canonically encoded path certificate parses back to itself. -/
theorem NTM.decodeBitPathCertificate_encode (M : NTM q g)
    (certificate : NTMPathCertificate q g) :
    M.decodeBitPathCertificate (M.encodePathCertificate certificate) =
      some certificate := by
  induction certificate with
  | nil =>
      rfl
  | cons choice rest ih =>
      simp [NTM.encodePathCertificate, NTM.decodeBitPathCertificate,
        decodeNTMActionBitBlock_encode, ih]

/-- Successful block parsing preserves the number of certificate steps. -/
theorem NTM.decodeBitPathCertificate_length (M : NTM q g)
    (bits : NTMBitPathCertificate q g)
    (certificate : NTMPathCertificate q g)
    (hDecode : M.decodeBitPathCertificate bits = some certificate) :
    certificate.length = bits.length := by
  induction bits generalizing certificate with
  | nil =>
      simp [NTM.decodeBitPathCertificate] at hDecode
      subst certificate
      rfl
  | cons block rest ih =>
      cases hBlock : decodeNTMActionBitBlock q g block with
      | none =>
          simp [NTM.decodeBitPathCertificate, hBlock] at hDecode
      | some choice =>
          cases hRest : M.decodeBitPathCertificate rest with
          | none =>
              simp [NTM.decodeBitPathCertificate, hBlock, hRest] at hDecode
          | some tail =>
              have hEq : choice :: tail = certificate := by
                simpa [NTM.decodeBitPathCertificate, hBlock, hRest]
                  using hDecode
              subst certificate
              simp [ih tail hRest]

/--
A deterministic typed replay verifier whose public witness argument is
the encoded bit-block certificate, not the underlying typed action list.
Malformed bit blocks are rejected before replay.
-/ 
def NTM.verifyBitPathCertificate (M : NTM q g)
    (input : Input) (bits : NTMBitPathCertificate q g) : Bool :=
  match M.decodeBitPathCertificate bits with
  | none => false
  | some certificate => M.verifyPathCertificate input certificate

/-- Encoding followed by bit-block verification agrees with typed replay. -/
theorem NTM.verifyBitPathCertificate_encode (M : NTM q g)
    (input : Input) (certificate : NTMPathCertificate q g) :
    M.verifyBitPathCertificate input (M.encodePathCertificate certificate) =
      M.verifyPathCertificate input certificate := by
  simp [NTM.verifyBitPathCertificate, NTM.decodeBitPathCertificate_encode]

/--
Soundness of the bit-block verifier: if it accepts, the decoded certificate
describes an accepting NTM path of exactly one step per supplied block.
-/ 
theorem NTM.verifyBitPathCertificate_sound (M : NTM q g)
    (input : Input) (bits : NTMBitPathCertificate q g)
    (hVerify : M.verifyBitPathCertificate input bits = true) :
    ∃ final,
      NTMPath M bits.length (M.initialConfig input) final ∧
        final.state = M.acceptingState := by
  unfold NTM.verifyBitPathCertificate at hVerify
  cases hDecode : M.decodeBitPathCertificate bits with
  | none =>
      simp [hDecode] at hVerify
  | some certificate =>
      have hTyped : M.verifyPathCertificate input certificate = true := by
        simpa [hDecode] using hVerify
      have hAcceptingPath :
          ∃ final,
            NTMPath M certificate.length (M.initialConfig input) final ∧
              final.state = M.acceptingState :=
        (NTM.acceptingPath_iff_verifyPathCertificate
          M input certificate.length).2
          ⟨certificate, rfl, hTyped⟩
      obtain ⟨final, hPath, hAccept⟩ := hAcceptingPath
      have hLength :=
        M.decodeBitPathCertificate_length bits certificate hDecode
      refine ⟨final, ?_, hAccept⟩
      simpa [hLength] using hPath

/--
An accepting NTM path exists iff an encoded bit-block certificate of the
same number of steps is accepted by the bit-block verifier.
-/ 
theorem NTM.acceptingPath_iff_verifyBitPathCertificate
    (M : NTM q g) (input : Input) (steps : Nat) :
    (∃ final,
      NTMPath M steps (M.initialConfig input) final ∧
        final.state = M.acceptingState) ↔
    ∃ bits : NTMBitPathCertificate q g,
      bits.length = steps ∧
        M.verifyBitPathCertificate input bits = true := by
  constructor
  · rintro ⟨final, hPath, hAccept⟩
    obtain ⟨certificate, hLength, hReplay⟩ :=
      NTMPath.exists_pathCertificate M hPath
    have hTyped : M.verifyPathCertificate input certificate = true := by
      simp [NTM.verifyPathCertificate, hReplay, hAccept]
    refine ⟨M.encodePathCertificate certificate, ?_, ?_⟩
    · calc
        (M.encodePathCertificate certificate).length = certificate.length :=
          NTM.encodePathCertificate_length M certificate
        _ = steps := hLength
    · simpa [NTM.verifyBitPathCertificate_encode] using hTyped
  · rintro ⟨bits, hLength, hVerify⟩
    obtain ⟨final, hPath, hAccept⟩ :=
      M.verifyBitPathCertificate_sound input bits hVerify
    refine ⟨final, ?_, hAccept⟩
    simpa [hLength] using hPath

/--
For an NTM decider, language membership is equivalent to acceptance by the
bit-block verifier on a certificate with exactly the machine's time-bound
number of blocks.
-/ 
theorem NTMDecidesWithin.acceptingBitCertificate_iff
    (M : NTM q g) (L : Language) (time : Nat → Nat)
    (hDecides : NTMDecidesWithin M L time) (input : Input) :
    L input ↔
      ∃ bits : NTMBitPathCertificate q g,
        bits.length = time input.length ∧
          M.verifyBitPathCertificate input bits = true := by
  exact (hDecides input).2.trans
    (NTM.acceptingPath_iff_verifyBitPathCertificate
      M input (time input.length))

/--
Every accepted input of a polynomial-time NTM has an accepted bit-block
witness whose total bit length is polynomially bounded. This theorem
concerns the block verifier; it does not yet bound a one-tape DTM runtime.
-/ 
theorem NTMDecidesWithin.exists_polynomial_verified_bit_witness
    (M : NTM q g) (L : Language) (time : Nat → Nat)
    (hPolynomial : IsPolynomialTimeBound time)
    (hDecides : NTMDecidesWithin M L time)
    (input : Input) (hMem : L input) :
    ∃ bits : NTMBitPathCertificate q g,
      ∃ c k : Nat,
        0 < c ∧
        NTMBitPathCertificate.bitLength bits ≤
          c * (input.length + 1) ^ k ∧
        M.verifyBitPathCertificate input bits = true := by
  obtain ⟨bits, c, k, hPositive, hBound, certificate, hEncoding, hVerify⟩ :=
    NTMDecidesWithin.exists_polynomial_bit_certificate
      M L time hPolynomial hDecides input hMem
  have hDecode :
      M.decodeBitPathCertificate bits = some certificate := by
    rw [← hEncoding]
    exact NTM.decodeBitPathCertificate_encode M certificate
  refine ⟨bits, c, k, hPositive, hBound, ?_⟩
  simp [NTM.verifyBitPathCertificate, hDecode, hVerify]

/-- Verify a flat binary path witness with an exact step count. -/
def NTM.verifyFlatBitPathCertificate (M : NTM q g)
    (input : Input) (steps : Nat) (flat : List Bool) : Bool :=
  match M.decodeFlatBitPathCertificate flat with
  | none => false
  | some blocks =>
      decide (blocks.length = steps) &&
        M.verifyBitPathCertificate input blocks

/-- Canonically flattened blocks preserve bit-block verification. -/
theorem NTM.verifyFlatBitPathCertificate_flatten (M : NTM q g)
    (input : Input) (steps : Nat)
    (blocks : NTMBitPathCertificate q g)
    (hLength : blocks.length = steps) :
    M.verifyFlatBitPathCertificate input steps
      (M.flattenBitPathCertificate blocks) =
        M.verifyBitPathCertificate input blocks := by
  simp [NTM.verifyFlatBitPathCertificate,
    NTM.decodeFlatBitPathCertificate_flatten, hLength]

/-- Acceptance by the flat verifier implies an accepting NTM path. -/
theorem NTM.verifyFlatBitPathCertificate_sound (M : NTM q g)
    (input : Input) (steps : Nat) (flat : List Bool)
    (hVerify : M.verifyFlatBitPathCertificate input steps flat = true) :
    ∃ final,
      NTMPath M steps (M.initialConfig input) final ∧
        final.state = M.acceptingState := by
  unfold NTM.verifyFlatBitPathCertificate at hVerify
  cases hDecode : M.decodeFlatBitPathCertificate flat with
  | none =>
      simp [hDecode] at hVerify
  | some blocks =>
      by_cases hLength : blocks.length = steps
      · have hBlockVerify :
            M.verifyBitPathCertificate input blocks = true := by
          simpa [hDecode, hLength] using hVerify
        obtain ⟨final, hPath, hAccept⟩ :=
          M.verifyBitPathCertificate_sound input blocks hBlockVerify
        refine ⟨final, ?_, hAccept⟩
        simpa [hLength] using hPath
      · simp [hDecode, hLength] at hVerify

/-- Exact-step accepting NTM paths are equivalent to flat Boolean witnesses. -/
theorem NTM.acceptingPath_iff_verifyFlatBitPathCertificate
    (M : NTM q g) (input : Input) (steps : Nat) :
    (∃ final,
      NTMPath M steps (M.initialConfig input) final ∧
        final.state = M.acceptingState) ↔
    ∃ flat : List Bool,
      M.verifyFlatBitPathCertificate input steps flat = true := by
  constructor
  · intro hPath
    obtain ⟨blocks, hLength, hVerify⟩ :=
      (NTM.acceptingPath_iff_verifyBitPathCertificate
        M input steps).mp hPath
    refine ⟨M.flattenBitPathCertificate blocks, ?_⟩
    rw [NTM.verifyFlatBitPathCertificate_flatten
      M input steps blocks hLength]
    exact hVerify
  · rintro ⟨flat, hVerify⟩
    exact M.verifyFlatBitPathCertificate_sound input steps flat hVerify

/-- For an NTM decider, membership is equivalent to a flat accepted witness. -/
theorem NTMDecidesWithin.acceptingFlatBitCertificate_iff
    (M : NTM q g) (L : Language) (time : Nat → Nat)
    (hDecides : NTMDecidesWithin M L time) (input : Input) :
    L input ↔
      ∃ flat : List Bool,
        M.verifyFlatBitPathCertificate input (time input.length) flat = true := by
  exact (hDecides input).2.trans
    (NTM.acceptingPath_iff_verifyFlatBitPathCertificate
      M input (time input.length))

/--
Every accepted input of a polynomial-time NTM has an accepted flat Boolean
witness of polynomial length. This is a witness-size result, not yet a
deterministic one-tape execution-time bound.
-/
theorem NTMDecidesWithin.exists_polynomial_flat_verified_bit_witness
    (M : NTM q g) (L : Language) (time : Nat → Nat)
    (hPolynomial : IsPolynomialTimeBound time)
    (hDecides : NTMDecidesWithin M L time)
    (input : Input) (hMem : L input) :
    ∃ flat : List Bool,
      ∃ c k : Nat,
        0 < c ∧
        flat.length ≤ c * (input.length + 1) ^ k ∧
        M.verifyFlatBitPathCertificate input (time input.length) flat = true := by
  obtain ⟨c, k, hPositive, hBound⟩ := hPolynomial
  obtain ⟨blocks, hLength, hVerify⟩ :=
    (NTMDecidesWithin.acceptingBitCertificate_iff
      M L time hDecides input).mp hMem
  let width := NTMActionBitBlock.width q g
  have hWidth : 0 < width := by
    dsimp [width, NTMActionBitBlock.width]
    omega
  refine ⟨M.flattenBitPathCertificate blocks, width * c, k,
    Nat.mul_pos hWidth hPositive, ?_, ?_⟩
  · calc
      (M.flattenBitPathCertificate blocks).length =
          width * blocks.length := by
            simp [width, NTM.flattenBitPathCertificate_length]
      _ = width * time input.length := by rw [hLength]
      _ ≤ width * (c * (input.length + 1) ^ k) :=
        Nat.mul_le_mul_left width (hBound input.length)
      _ = (width * c) * (input.length + 1) ^ k := by
        rw [Nat.mul_assoc]
  · rw [NTM.verifyFlatBitPathCertificate_flatten
      M input (time input.length) blocks hLength]
    exact hVerify



/--
Parse a unary natural-number prefix terminated by a zero bit. The fuel
bounds the number of leading one bits inspected.
-/
def decodeUnaryLengthPrefixAux :
    Nat → List Bool → Option (Nat × List Bool)
  | 0, [] => none
  | 0, false :: rest => some (0, rest)
  | 0, true :: _ => none
  | Nat.succ _, [] => none
  | Nat.succ fuel, false :: rest => some (0, rest)
  | Nat.succ fuel, true :: rest =>
      (decodeUnaryLengthPrefixAux fuel rest).map
        (fun result => (result.1 + 1, result.2))

/-- A unary length prefix followed by its payload is decoded exactly. -/
theorem decodeUnaryLengthPrefixAux_replicate_append
    (n fuel : Nat) (suffix : List Bool) (hFuel : n ≤ fuel) :
    decodeUnaryLengthPrefixAux fuel
      (List.replicate n true ++ false :: suffix) =
        some (n, suffix) := by
  induction n generalizing fuel with
  | zero =>
      cases fuel <;> simp [decodeUnaryLengthPrefixAux]
  | succ n ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [List.replicate_succ, List.cons_append,
            decodeUnaryLengthPrefixAux]
          have hTail : n ≤ fuel := by omega
          rw [ih fuel hTail]
          simp

/-- Read exactly n list elements, returning the remaining suffix. -/
def decodeListPrefix :
    Nat → List Bool → Option (List Bool × List Bool)
  | 0, input => some ([], input)
  | Nat.succ _, [] => none
  | Nat.succ n, bit :: rest =>
      (decodeListPrefix n rest).map
        (fun result => (bit :: result.1, result.2))

/-- Reading the exact length of a list recovers it and preserves the suffix. -/
theorem decodeListPrefix_append (input suffix : List Bool) :
    decodeListPrefix input.length (input ++ suffix) =
      some (input, suffix) := by
  induction input with
  | nil => rfl
  | cons bit rest ih =>
      simp [decodeListPrefix, ih]

/--
Encode an instance and its flat certificate as one binary string:
a unary instance-length prefix, a zero delimiter, the instance bits,
then the certificate bits.
-/
def encodeInputWitness (input witness : Input) : List Bool :=
  List.replicate input.length true ++ false :: (input ++ witness)

/-- Decode the self-delimiting instance/witness representation. -/
def decodeInputWitness (encoded : List Bool) :
    Option (Input × List Bool) :=
  match decodeUnaryLengthPrefixAux encoded.length encoded with
  | none => none
  | some (inputLength, payload) =>
      match decodeListPrefix inputLength payload with
      | none => none
      | some (input, witness) => some (input, witness)

/-- Canonical input/witness serialization decodes to the original pair. -/
theorem decodeInputWitness_encode (input witness : Input) :
    decodeInputWitness (encodeInputWitness input witness) =
      some (input, witness) := by
  unfold decodeInputWitness encodeInputWitness
  rw [decodeUnaryLengthPrefixAux_replicate_append
    input.length (List.replicate input.length true ++
      false :: (input ++ witness)).length (input ++ witness)]
  · exact decodeListPrefix_append input witness
  · simp

/-- Exact length of a self-delimiting input/witness encoding. -/
theorem encodeInputWitness_length (input witness : Input) :
    (encodeInputWitness input witness).length =
      2 * input.length + 1 + witness.length := by
  simp [encodeInputWitness, List.length_append]
  omega

/-- Run the flat certificate verifier on a single encoded instance/witness string. -/
def NTM.verifyEncodedInputWitness (M : NTM q g)
    (time : Nat → Nat) (encoded : List Bool) : Bool :=
  match decodeInputWitness encoded with
  | none => false
  | some (input, witness) =>
      M.verifyFlatBitPathCertificate input (time input.length) witness

/-- Canonical input/witness serialization preserves flat verification. -/
theorem NTM.verifyEncodedInputWitness_encode (M : NTM q g)
    (time : Nat → Nat) (input witness : Input) :
    M.verifyEncodedInputWitness time (encodeInputWitness input witness) =
      M.verifyFlatBitPathCertificate input (time input.length) witness := by
  simp [NTM.verifyEncodedInputWitness, decodeInputWitness_encode]

/--
For a fixed instance, acceptance by the NTM decider is equivalent to the
existence of a self-delimiting single-string input/witness encoding accepted
by the functional verifier.
-/
theorem NTMDecidesWithin.acceptingEncodedInputWitness_iff
    (M : NTM q g) (L : Language) (time : Nat → Nat)
    (hDecides : NTMDecidesWithin M L time) (input : Input) :
    L input ↔
      ∃ witness : List Bool,
        M.verifyEncodedInputWitness time
          (encodeInputWitness input witness) = true := by
  constructor
  · intro hMem
    obtain ⟨witness, hVerify⟩ :=
      (NTMDecidesWithin.acceptingFlatBitCertificate_iff
        M L time hDecides input).mp hMem
    exact ⟨witness, by
      rw [NTM.verifyEncodedInputWitness_encode]
      exact hVerify⟩
  · rintro ⟨witness, hVerify⟩
    have hFlat :
        M.verifyFlatBitPathCertificate input (time input.length) witness = true := by
      rw [← NTM.verifyEncodedInputWitness_encode]
      exact hVerify
    exact
      (NTMDecidesWithin.acceptingFlatBitCertificate_iff
        M L time hDecides input).mpr ⟨witness, hFlat⟩


/-- Every natural power of a base at least one is at least one. -/
theorem one_le_pow_of_one_le (base exponent : Nat)
    (hBase : 1 ≤ base) : 1 ≤ base ^ exponent := by
  induction exponent with
  | zero =>
      simp
  | succ exponent ih =>
      rw [pow_succ]
      calc
        1 = 1 * 1 := by omega
        _ ≤ base ^ exponent * base :=
          Nat.mul_le_mul ih hBase

/-- A positive base is bounded above by each of its positive powers. -/
theorem le_pow_succ_of_one_le (base exponent : Nat)
    (hBase : 1 ≤ base) : base ≤ base ^ (exponent + 1) := by
  rw [pow_succ]
  calc
    base = base * 1 := by omega
    _ ≤ base * base ^ exponent :=
      Nat.mul_le_mul_left base
        (one_le_pow_of_one_le base exponent hBase)
    _ = base ^ exponent * base := Nat.mul_comm _ _

/--
The combined self-delimiting instance/witness string has polynomial length
whenever the accepted flat witness has polynomial length.
-/
theorem NTMDecidesWithin.exists_polynomial_encoded_input_witness
    (M : NTM q g) (L : Language) (time : Nat → Nat)
    (hPolynomial : IsPolynomialTimeBound time)
    (hDecides : NTMDecidesWithin M L time)
    (input : Input) (hMem : L input) :
    ∃ encoded : List Bool,
      ∃ c k : Nat,
        0 < c ∧
        encoded.length ≤ c * (input.length + 1) ^ k ∧
        M.verifyEncodedInputWitness time encoded = true := by
  obtain ⟨witness, c, k, hPositive, hWitnessBound, hVerify⟩ :=
    NTMDecidesWithin.exists_polynomial_flat_verified_bit_witness
      M L time hPolynomial hDecides input hMem
  let base := input.length + 1
  have hBase : 1 ≤ base := by
    dsimp [base]
    omega
  have hPowerOne : 1 ≤ base ^ k :=
    one_le_pow_of_one_le base k hBase
  have hPowerGrowth : base ≤ base ^ (k + 1) :=
    le_pow_succ_of_one_le base k hBase
  have hPowerMono : base ^ k ≤ base ^ (k + 1) := by
    rw [pow_succ]
    calc
      base ^ k = base ^ k * 1 := by omega
      _ ≤ base ^ k * base := Nat.mul_le_mul_left (base ^ k) hBase
  have hLinearBound :
      2 * input.length + 1 ≤ 2 * base ^ (k + 1) := by
    have h := Nat.mul_le_mul_left 2 hPowerGrowth
    dsimp [base] at h
    omega
  have hWitnessBound' :
      witness.length ≤ c * base ^ (k + 1) :=
    hWitnessBound.trans (Nat.mul_le_mul_left c hPowerMono)
  refine ⟨encodeInputWitness input witness, 2 + c, k + 1,
    by omega, ?_, ?_⟩
  · rw [encodeInputWitness_length]
    calc
      2 * input.length + 1 + witness.length ≤
          2 * base ^ (k + 1) + c * base ^ (k + 1) :=
        Nat.add_le_add hLinearBound hWitnessBound'
      _ = (2 + c) * base ^ (k + 1) := by ring
  · rw [NTM.verifyEncodedInputWitness_encode]
    exact hVerify

end RFTPvsNP
