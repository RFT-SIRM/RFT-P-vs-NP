import Mathlib
import RFTPvsNP.BitCertificateVerifier

namespace RFTPvsNP

/-- Raw input is encoded as none, zero, or one. -/
def encodeRawBit : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

/-- Decode the three raw-input codes. -/
def decodeRawBit : Fin 3 → Option Bool
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some false
  | ⟨2, _⟩ => some true

@[simp]
theorem decodeRawBit_encode (raw : Option Bool) :
    decodeRawBit (encodeRawBit raw) = raw := by
  cases raw with
  | none => rfl
  | some bit => cases bit <;> rfl

/-- The simulated work track uses zero for unset and index+1 for a symbol. -/
def encodeWorkSymbol (symbol : Option (Fin g)) : Fin (g + 1) :=
  match symbol with
  | none => 0
  | some value => ⟨value.val + 1, by omega⟩

/-- Decode the simulated work track. -/
def decodeWorkSymbol (symbol : Fin (g + 1)) : Option (Fin g) :=
  if h : symbol.val = 0 then none
  else some ⟨symbol.val - 1, by omega⟩

@[simp]
theorem decodeWorkSymbol_encode (symbol : Option (Fin g)) :
    decodeWorkSymbol (encodeWorkSymbol symbol) = symbol := by
  cases symbol with
  | none => rfl
  | some value =>
      simp [encodeWorkSymbol, decodeWorkSymbol]

/-- Six named flags carried in the marker field of each physical cell. -/
inductive VerifierMarker where
  | prefixCursor
  | prefixEnd
  | dataCursor
  | rawCursor
  | origin
  | workHead
  deriving DecidableEq, Fintype, Repr

/-- The six flags have fixed bit positions in the marker word. -/
def VerifierMarker.position : VerifierMarker → Fin 6
  | .prefixCursor => 0
  | .prefixEnd => 1
  | .dataCursor => 2
  | .rawCursor => 3
  | .origin => 4
  | .workHead => 5

/-- Distinct marker names have distinct finite positions. -/
theorem VerifierMarker.position_injective :
    Function.Injective VerifierMarker.position := by
  intro first second h
  cases first <;> cases second <;>
    simp [VerifierMarker.position] at h ⊢

/--
One physical tape cell for a one-tape verifier.

The raw track stores the original input bit or a non-input marker.
The work track stores one simulated NTM tape symbol (or an unset marker).
The marker word independently stores six cursor/origin flags.
-/ 
structure VerifierTapeCell (g : Nat) where
  raw : Fin 3
  work : Fin (g + 1)
  markers : Fin 6 → Bool
  deriving DecidableEq, Fintype, Repr

/-- Read one named marker bit from a tape cell. -/
def VerifierTapeCell.hasMarker (cell : VerifierTapeCell g)
    (marker : VerifierMarker) : Bool :=
  cell.markers marker.position

/-- Set or clear one marker bit without changing any other marker. -/
def VerifierTapeCell.setMarker (cell : VerifierTapeCell g)
    (marker : VerifierMarker) (enabled : Bool) : VerifierTapeCell g :=
  { cell with markers := Function.update cell.markers marker.position enabled }

@[simp]
theorem VerifierTapeCell.hasMarker_setMarker_same
    (cell : VerifierTapeCell g) (marker : VerifierMarker) (enabled : Bool) :
    (cell.setMarker marker enabled).hasMarker marker = enabled := by
  simp [VerifierTapeCell.setMarker, VerifierTapeCell.hasMarker]

theorem VerifierTapeCell.hasMarker_setMarker_other
    (cell : VerifierTapeCell g) (marker other : VerifierMarker)
    (enabled : Bool) (hDifferent : other ≠ marker) :
    (cell.setMarker marker enabled).hasMarker other = cell.hasMarker other := by
  have hPosition : other.position ≠ marker.position := by
    intro h
    exact hDifferent (VerifierMarker.position_injective h)
  simp [VerifierTapeCell.setMarker, VerifierTapeCell.hasMarker, hPosition]

/-- The distinguished blank/zero/one symbols plus verifier track cells. -/
inductive VerifierTapeSymbol (g : Nat) where
  | blank
  | inputZero
  | inputOne
  | data (cell : VerifierTapeCell g)
  deriving DecidableEq, Repr

/-- The finite verifier alphabet reserves the first three DTM codes. -/
def VerifierTapeAlphabetSize (g : Nat) : Nat :=
  3 + Fintype.card (VerifierTapeCell g)

/-- Index the structured finite alphabet by a finite coordinate isomorphism. -/
noncomputable def encodeVerifierTapeSymbol (g : Nat) :
    VerifierTapeSymbol g → Fin (VerifierTapeAlphabetSize g)
  | .blank => ⟨0, by simp [VerifierTapeAlphabetSize]⟩
  | .inputZero => ⟨1, by
      have hCard : 0 ≤ Fintype.card (VerifierTapeCell g) := Nat.zero_le _
      simp [VerifierTapeAlphabetSize]
      omega⟩
  | .inputOne => ⟨2, by
      have hCard : 0 ≤ Fintype.card (VerifierTapeCell g) := Nat.zero_le _
      simp [VerifierTapeAlphabetSize]
      omega⟩
  | .data cell =>
      let index := Fintype.equivFin (VerifierTapeCell g) cell
      ⟨3 + index.val, Nat.add_lt_add_left index.isLt 3⟩

/-- Decode a symbol from the finite one-tape verifier alphabet. -/
noncomputable def decodeVerifierTapeSymbol (g : Nat) :
    Fin (VerifierTapeAlphabetSize g) → VerifierTapeSymbol g
  | symbol =>
      if hBlank : symbol.val = 0 then
        .blank
      else if hZero : symbol.val = 1 then
        .inputZero
      else if hOne : symbol.val = 2 then
        .inputOne
      else
        .data
          ((Fintype.equivFin (VerifierTapeCell g)).symm
            ⟨symbol.val - 3, by
              have hIndex := symbol.isLt
              simp [VerifierTapeAlphabetSize] at hIndex
              omega⟩)

/-- The structured tape alphabet round-trips through its finite DTM encoding. -/
@[simp]
theorem decodeVerifierTapeSymbol_encode (g : Nat)
    (symbol : VerifierTapeSymbol g) :
    decodeVerifierTapeSymbol g (encodeVerifierTapeSymbol g symbol) = symbol := by
  cases symbol with
  | blank =>
      simp [decodeVerifierTapeSymbol, encodeVerifierTapeSymbol]
  | inputZero =>
      simp [decodeVerifierTapeSymbol, encodeVerifierTapeSymbol]
  | inputOne =>
      simp [decodeVerifierTapeSymbol, encodeVerifierTapeSymbol]
  | data cell =>
      have hZero :
          3 + (Fintype.equivFin (VerifierTapeCell g) cell).val ≠ 0 := by omega
      have hOne :
          3 + (Fintype.equivFin (VerifierTapeCell g) cell).val ≠ 1 := by omega
      have hTwo :
          3 + (Fintype.equivFin (VerifierTapeCell g) cell).val ≠ 2 := by omega
      simp [encodeVerifierTapeSymbol, decodeVerifierTapeSymbol,
        VerifierTapeAlphabetSize, hZero, hOne, hTwo]

/-- The finite DTM encoding is injective on structured verifier symbols. -/
theorem encodeVerifierTapeSymbol_injective (g : Nat) :
    Function.Injective (encodeVerifierTapeSymbol g) := by
  intro first second h
  have hDecoded :=
    congrArg (decodeVerifierTapeSymbol g) h
  simpa using hDecoded

/-- Reserved symbols retain the DTM's required numeric meanings. -/
theorem encodeVerifierTapeSymbol_blank (g : Nat) :
    (encodeVerifierTapeSymbol g .blank).val = 0 := rfl

theorem encodeVerifierTapeSymbol_zero (g : Nat) :
    (encodeVerifierTapeSymbol g .inputZero).val = 1 := rfl

theorem encodeVerifierTapeSymbol_one (g : Nat) :
    (encodeVerifierTapeSymbol g .inputOne).val = 2 := rfl

/-- Convert an unmarked raw input bit into a structured verifier cell. -/
def VerifierTapeCell.fromRaw (g : Nat) (bit : Option Bool)
    (blank : Fin g) : VerifierTapeCell g :=
  { raw := encodeRawBit bit
    work := encodeWorkSymbol (some blank)
    markers := fun _ => false }

/-- The default structured cell represents a blank raw and unset work position. -/
def VerifierTapeCell.defaultCell (g : Nat) : VerifierTapeCell g :=
  { raw := encodeRawBit none
    work := encodeWorkSymbol none
    markers := fun _ => false }

/-- Read the simulated NTM symbol stored on the work track. -/
def VerifierTapeCell.workSymbol (cell : VerifierTapeCell g)
    (blank : Fin g) : Fin g :=
  (decodeWorkSymbol cell.work).getD blank

/-- Promote an original raw bit to the corresponding simulated tape symbol. -/
def VerifierTapeCell.copyRawToWork (M : DTM q g)
    (cell : VerifierTapeCell g) : VerifierTapeCell g :=
  let raw := decodeRawBit cell.raw
  let symbol := match raw with
    | none => blankSymbol M
    | some bit => encodeBit M bit
  { cell with work := encodeWorkSymbol (some symbol) }

/-- Set the input-prefix cursor marker without modifying other track flags. -/
def VerifierTapeCell.markPrefixCursor (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  cell.setMarker .prefixCursor enabled

/-- Set the prefix-end marker without modifying other track flags. -/
def VerifierTapeCell.markPrefixEnd (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  cell.setMarker .prefixEnd enabled

/-- Set the data cursor marker without modifying other track flags. -/
def VerifierTapeCell.markDataCursor (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  cell.setMarker .dataCursor enabled

/-- Set the witness cursor marker without modifying other track flags. -/
def VerifierTapeCell.markRawCursor (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  cell.setMarker .rawCursor enabled

/-- Set the immutable origin marker without modifying other track flags. -/
def VerifierTapeCell.markOrigin (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  cell.setMarker .origin enabled

/-- Set the simulated NTM tape-head marker without modifying other flags. -/
def VerifierTapeCell.markWorkHead (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  cell.setMarker .workHead enabled

end RFTPvsNP
