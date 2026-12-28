import Mathlib
import RFTPvsNP.PathCertificates

namespace RFTPvsNP

/--
A one-hot binary encoding of a finite index. It contains exactly one set bit,
at the index being encoded. The domain Fin n fixes the block width at n.
-/
def encodeFinOneHot {n : Nat} (index : Fin n) : Fin n → Bool :=
  fun position => decide (position = index)

/-- One-hot encoding is injective. -/
theorem encodeFinOneHot_injective (n : Nat) :
    Function.Injective (@encodeFinOneHot n) := by
  intro i j h
  have hAt : decide (i = j) = true := by
    simpa [encodeFinOneHot] using (congrFun h i).symm
  exact of_decide_eq_true hAt

/-- Give the three head movements distinct finite binary positions. -/
def encodeMoveIndex : Move → Fin 3
  | .left => 0
  | .stay => 1
  | .right => 2

/-- The movement index preserves the distinction between all three moves. -/
theorem encodeMoveIndex_injective :
    Function.Injective encodeMoveIndex := by
  intro first second h
  cases first <;> cases second <;> simp [encodeMoveIndex] at h ⊢

/--
A fixed-width block for one NTM certificate symbol.

The block contains:
* one tag bit distinguishing a stop symbol from a transition;
* q one-hot bits for the next state;
* g one-hot bits for the written tape symbol;
* three one-hot bits for the head movement.

Its exact width is q + g + 4 bits. For a stop symbol, the tag and all
payload bits are zero. For a transition, the tag is one and each payload
field is the one-hot encoding of its component.
-/
structure NTMActionBitBlock (q g : Nat) where
  tag : Bool
  stateBits : Fin q → Bool
  symbolBits : Fin g → Bool
  moveBits : Fin 3 → Bool

/-- Exact number of bit positions in one fixed-width action block. -/
def NTMActionBitBlock.width (q g : Nat) : Nat :=
  q + g + 4

/-- Encode one finite-alphabet path-certificate symbol as a bit block. -/
def encodeNTMActionBitBlock (q g : Nat) :
    Option (NTMAction q g) → NTMActionBitBlock q g
  | none =>
      { tag := false
        stateBits := fun _ => false
        symbolBits := fun _ => false
        moveBits := fun _ => false }
  | some action =>
      { tag := true
        stateBits := encodeFinOneHot action.1
        symbolBits := encodeFinOneHot action.2.1
        moveBits := encodeFinOneHot (encodeMoveIndex action.2.2) }

/-- The fixed-width encoding loses no information about a certificate symbol. -/
theorem encodeNTMActionBitBlock_injective (q g : Nat) :
    Function.Injective (encodeNTMActionBitBlock q g) := by
  intro first second h
  cases first with
  | none =>
      cases second with
      | none => rfl
      | some action =>
          have hTag : false = true :=
            congrArg (fun bits : NTMActionBitBlock q g => bits.tag) h
          cases hTag
  | some firstAction =>
      cases second with
      | none =>
          have hTag : true = false :=
            congrArg (fun bits : NTMActionBitBlock q g => bits.tag) h
          cases hTag
      | some secondAction =>
          have hStateCode :
              encodeFinOneHot firstAction.1 =
                encodeFinOneHot secondAction.1 :=
            congrArg (fun bits : NTMActionBitBlock q g => bits.stateBits) h
          have hSymbolCode :
              encodeFinOneHot firstAction.2.1 =
                encodeFinOneHot secondAction.2.1 :=
            congrArg (fun bits : NTMActionBitBlock q g => bits.symbolBits) h
          have hMoveCode :
              encodeFinOneHot (encodeMoveIndex firstAction.2.2) =
                encodeFinOneHot (encodeMoveIndex secondAction.2.2) :=
            congrArg (fun bits : NTMActionBitBlock q g => bits.moveBits) h
          have hState := encodeFinOneHot_injective q hStateCode
          have hSymbol := encodeFinOneHot_injective g hSymbolCode
          have hMoveIndex := encodeFinOneHot_injective 3 hMoveCode
          have hMove := encodeMoveIndex_injective hMoveIndex
          exact congrArg some (Prod.ext hState (Prod.ext hSymbol hMove))

/-- A path certificate represented as a sequence of fixed-width bit blocks. -/
abbrev NTMBitPathCertificate (q g : Nat) :=
  List (NTMActionBitBlock q g)

/-- Encode every symbol of a path certificate as its fixed-width bit block. -/
def NTM.encodePathCertificate (M : NTM q g) :
    NTMPathCertificate q g → NTMBitPathCertificate q g
  | [] => []
  | choice :: rest =>
      encodeNTMActionBitBlock q g choice :: M.encodePathCertificate rest

/-- The path-level bit encoding is injective. -/
theorem NTM.encodePathCertificate_injective (M : NTM q g) :
    Function.Injective M.encodePathCertificate := by
  intro first second h
  induction first generalizing second with
  | nil =>
      cases second with
      | nil => rfl
      | cons choice rest =>
          simp [NTM.encodePathCertificate] at h
  | cons choice rest ih =>
      cases second with
      | nil =>
          simp [NTM.encodePathCertificate] at h
      | cons other otherRest =>
          simp [NTM.encodePathCertificate] at h
          obtain ⟨hHead, hTail⟩ := h
          have hChoice :=
            encodeNTMActionBitBlock_injective q g hHead
          have hRest := ih hTail
          simp [hChoice, hRest]

/-- Count the bits in a block-structured path certificate exactly. -/
def NTMBitPathCertificate.bitLength
    (bits : NTMBitPathCertificate q g) : Nat :=
  NTMActionBitBlock.width q g * bits.length

/-- Encoding preserves the number of path-certificate symbols. -/
@[simp]
theorem NTM.encodePathCertificate_length (M : NTM q g)
    (certificate : NTMPathCertificate q g) :
    (M.encodePathCertificate certificate).length = certificate.length := by
  induction certificate with
  | nil => rfl
  | cons choice rest ih =>
      simp [NTM.encodePathCertificate, ih]

/--
The encoding has exactly (q + g + 4) bits per path-certificate symbol.
This is an equality, not an asymptotic estimate.
-/
theorem NTM.encodePathCertificate_bitLength (M : NTM q g)
    (certificate : NTMPathCertificate q g) :
    NTMBitPathCertificate.bitLength (M.encodePathCertificate certificate) =
      NTMActionBitBlock.width q g * certificate.length := by
  simp [NTMBitPathCertificate.bitLength]

/--
Every accepted input of a polynomial-time NTM has an injectively encoded
binary path certificate of polynomial total bit length.

The representation is a sequence of fixed-width bit blocks. This theorem
bounds certificate size; it does not yet prove that a one-tape deterministic
Turing machine can parse and verify the blocks in polynomial time.
-/
theorem NTMDecidesWithin.exists_polynomial_bit_certificate
    (M : NTM q g) (L : Language) (time : Nat → Nat)
    (hPolynomial : IsPolynomialTimeBound time)
    (hDecides : NTMDecidesWithin M L time)
    (input : Input) (hMem : L input) :
    ∃ bits : NTMBitPathCertificate q g,
      ∃ c k : Nat,
        0 < c ∧
        NTMBitPathCertificate.bitLength bits ≤
          c * (input.length + 1) ^ k ∧
        ∃ certificate : NTMPathCertificate q g,
          M.encodePathCertificate certificate = bits ∧
          M.verifyPathCertificate input certificate = true := by
  obtain ⟨c, k, hPositive, hBound⟩ := hPolynomial
  obtain ⟨certificate, hLength, hVerify⟩ :=
    (NTMDecidesWithin.acceptingCertificate_iff M L time hDecides input).mp hMem
  let bits : NTMBitPathCertificate q g :=
    M.encodePathCertificate certificate
  let width : Nat := NTMActionBitBlock.width q g
  have hWidth : 0 < width := by
    dsimp [width, NTMActionBitBlock.width]
    omega
  have hCertificateBound :
      certificate.length ≤ c * (input.length + 1) ^ k := by
    calc
      certificate.length = time input.length := hLength
      _ ≤ c * (input.length + 1) ^ k := hBound input.length
  refine ⟨bits, width * c, k, Nat.mul_pos hWidth hPositive, ?_,
    certificate, rfl, hVerify⟩
  calc
    NTMBitPathCertificate.bitLength bits = width * certificate.length := by
      simp [bits, width, NTM.encodePathCertificate_bitLength,
        NTMActionBitBlock.width]
    _ ≤ width * (c * (input.length + 1) ^ k) :=
      Nat.mul_le_mul_left width hCertificateBound
    _ = (width * c) * (input.length + 1) ^ k := by
      rw [Nat.mul_assoc]

end RFTPvsNP
