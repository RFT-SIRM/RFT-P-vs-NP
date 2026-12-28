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
  cases raw <;> rfl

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

/--
One physical tape cell for a one-tape verifier.

The raw track stores the original input bit or a non-input marker.
The work track stores one simulated NTM tape symbol (or an unset marker).
Six marker bits are reserved for the parser cursor, prefix delimiter,
input-copy cursor, witness cursor, origin, and simulated work head.
-/ 
structure VerifierTapeCell (g : Nat) where
  raw : Fin 3
  work : Fin (g + 1)
  markers : Fin 64
  deriving DecidableEq, Fintype, Repr

/-- Encode a structured cell by mixed-radix finite arithmetic. -/
def encodeVerifierTapeCell (g : Nat) (cell : VerifierTapeCell g) :
    Fin (3 * (g + 1) * 64) :=
  ⟨(cell.raw.val * (g + 1) + cell.work.val) * 64 +
      cell.markers.val, by
    have hRaw := cell.raw.isLt
    have hWork := cell.work.isLt
    have hMarkers := cell.markers.isLt
    omega⟩

/-- Decode a mixed-radix cell code into its raw, work, and marker tracks. -/
def decodeVerifierTapeCell (g : Nat)
    (code : Fin (3 * (g + 1) * 64)) : VerifierTapeCell g :=
  let prefix := code.val / 64
  { raw := ⟨prefix / (g + 1), by
      have hCode := code.isLt
      omega⟩
    work := ⟨prefix % (g + 1), Nat.mod_lt _ (by omega)⟩
    markers := ⟨code.val % 64, Nat.mod_lt _ (by omega)⟩ }

/-- The mixed-radix cell representation has an exact round trip. -/
theorem decodeVerifierTapeCell_encode (g : Nat)
    (cell : VerifierTapeCell g) :
    decodeVerifierTapeCell g (encodeVerifierTapeCell g cell) = cell := by
  cases cell with
  | mk raw work markers =>
      fin_cases raw
      all_goals
        apply VerifierTapeCell.ext
        · apply Fin.ext
          simp [encodeVerifierTapeCell, decodeVerifierTapeCell]
          omega
        · apply Fin.ext
          simp [encodeVerifierTapeCell, decodeVerifierTapeCell]
          omega
        · apply Fin.ext
          simp [encodeVerifierTapeCell, decodeVerifierTapeCell]
          omega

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

/-- Read one named marker bit from a tape cell. -/
def VerifierTapeCell.hasMarker (cell : VerifierTapeCell g)
    (marker : VerifierMarker) : Bool :=
  decide ((cell.markers.val / (2 ^ marker.position.val)) % 2 = 1)

/-- The distinguished blank/zero/one symbols plus verifier track cells. -/
inductive VerifierTapeSymbol (g : Nat) where
  | blank
  | inputZero
  | inputOne
  | data (cell : VerifierTapeCell g)
  deriving DecidableEq, Repr

/-- The finite verifier alphabet preserves the DTM's reserved first three codes. -/
def VerifierTapeAlphabetSize (g : Nat) : Nat :=
  3 + 3 * (g + 1) * 64

/-- Encode a structured verifier symbol into the DTM's finite alphabet. -/
def encodeVerifierTapeSymbol (g : Nat) :
    VerifierTapeSymbol g → Fin (VerifierTapeAlphabetSize g)
  | .blank => ⟨0, by simp [VerifierTapeAlphabetSize]⟩
  | .inputZero => ⟨1, by simp [VerifierTapeAlphabetSize]⟩
  | .inputOne => ⟨2, by simp [VerifierTapeAlphabetSize]⟩
  | .data cell =>
      ⟨3 + (encodeVerifierTapeCell g cell).val, by
        have hCell := (encodeVerifierTapeCell g cell).isLt
        simp [VerifierTapeAlphabetSize]
        omega⟩

/-- Decode a symbol from the finite one-tape verifier alphabet. -/
def decodeVerifierTapeSymbol (g : Nat) :
    Fin (VerifierTapeAlphabetSize g) → VerifierTapeSymbol g
  | symbol =>
      if hBlank : symbol.val = 0 then
        .blank
      else if hZero : symbol.val = 1 then
        .inputZero
      else if hOne : symbol.val = 2 then
        .inputOne
      else
        .data (decodeVerifierTapeCell g
          ⟨symbol.val - 3, by
            have hSymbol := symbol.isLt
            simp [VerifierTapeAlphabetSize] at hSymbol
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
      simp [decodeVerifierTapeSymbol, encodeVerifierTapeSymbol,
        decodeVerifierTapeCell_encode, VerifierTapeAlphabetSize]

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
    markers := 0 }

/-- The default structured cell represents a blank raw and unset work position. -/
def VerifierTapeCell.defaultCell (g : Nat) : VerifierTapeCell g :=
  { raw := encodeRawBit none
    work := encodeWorkSymbol none
    markers := 0 }

/-- Read the simulated NTM symbol stored on the work track. -/
def VerifierTapeCell.workSymbol (cell : VerifierTapeCell g)
    (blank : Fin g) : Fin g :=
  (decodeWorkSymbol cell.work).getD blank

/-- Promote an original raw bit to the corresponding simulated tape symbol. -/
def VerifierTapeCell.copyRawToWork (M : DTM q g)
    (cell : VerifierTapeCell g) : VerifierTapeCell g :=
  let raw := decodeRawBit cell.raw
  let symbol := match raw with
    | none => M.blankSymbol
    | some bit => M.encodeBit bit
  { cell with work := encodeWorkSymbol (some symbol) }

/-- Set the input-prefix cursor marker on a structured cell. -/
def VerifierTapeCell.markPrefixCursor (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with markers := if enabled then 1 else 0 }

/-- Set the prefix-end marker on a structured cell. -/
def VerifierTapeCell.markPrefixEnd (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with markers := if enabled then 2 else 0 }

/-- Set the data cursor marker on a structured cell. -/
def VerifierTapeCell.markDataCursor (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with markers := if enabled then 4 else 0 }

/-- Set the witness cursor marker on a structured cell. -/
def VerifierTapeCell.markRawCursor (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with markers := if enabled then 8 else 0 }

/-- Set the immutable origin marker on a structured cell. -/
def VerifierTapeCell.markOrigin (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with markers := if enabled then 16 else 0 }

/-- Set the simulated NTM tape-head marker on a structured cell. -/
def VerifierTapeCell.markWorkHead (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with markers := if enabled then 32 else 0 }

end RFTPvsNP
