import Mathlib
import RFTPvsNP.BitCertificateVerifier

namespace RFTPvsNP

/--
One physical tape cell for a one-tape verifier.

The raw track preserves the original encoded input. The work track is the
simulated NTM tape. Cursor and origin flags let a single physical head move
between the input parser, the witness reader, and the simulated work head.
-/
structure VerifierTapeCell (g : Nat) where
  raw : Option Bool
  work : Option (Fin g)
  prefixCursor : Bool
  prefixEnd : Bool
  dataCursor : Bool
  rawCursor : Bool
  origin : Bool
  workHead : Bool
  deriving DecidableEq, Fintype, Repr

/-- The distinguished blank/zero/one symbols plus verifier track cells. -/
inductive VerifierTapeSymbol (g : Nat) where
  | blank
  | inputZero
  | inputOne
  | data (cell : VerifierTapeCell g)
  deriving DecidableEq, Fintype, Repr

/-- The finite alphabet size reserves the first three symbols for DTM input. -/
def VerifierTapeAlphabetSize (g : Nat) : Nat :=
  3 + Fintype.card (VerifierTapeCell g)

/-- Encode the verifier's structured tape symbols into the DTM alphabet. -/
def encodeVerifierTapeSymbol (g : Nat) :
    VerifierTapeSymbol g → Fin (VerifierTapeAlphabetSize g)
  | .blank => ⟨0, by simp [VerifierTapeAlphabetSize]⟩
  | .inputZero => ⟨1, by simp [VerifierTapeAlphabetSize]⟩
  | .inputOne => ⟨2, by simp [VerifierTapeAlphabetSize]⟩
  | .data cell =>
      let index := Fintype.equivFin (VerifierTapeCell g) cell
      ⟨3 + index.val, by
        have hIndex := index.isLt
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
      simp [decodeVerifierTapeSymbol, encodeVerifierTapeSymbol,
        VerifierTapeAlphabetSize]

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
  { raw := bit
    work := some blank
    prefixCursor := false
    prefixEnd := false
    dataCursor := false
    rawCursor := false
    origin := false
    workHead := false }

/-- The default structured cell represents a blank raw and work position. -/
def VerifierTapeCell.defaultCell (M : DTM q g) : VerifierTapeCell g :=
  VerifierTapeCell.fromRaw g none M.blankSymbol

/-- Read the simulated NTM symbol stored on the work track. -/
def VerifierTapeCell.workSymbol (cell : VerifierTapeCell g)
    (blank : Fin g) : Fin g :=
  cell.work.getD blank

/-- Promote an original raw bit to the corresponding simulated tape symbol. -/
def VerifierTapeCell.copyRawToWork (M : DTM q g)
    (cell : VerifierTapeCell g) : VerifierTapeCell g :=
  match cell.raw with
  | none => { cell with work := some (M.blankSymbol) }
  | some bit => { cell with work := some (M.encodeBit bit) }

/-- Set the input-prefix cursor marker on a structured cell. -/
def VerifierTapeCell.markPrefixCursor (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with prefixCursor := enabled }

/-- Set the data cursor marker on a structured cell. -/
def VerifierTapeCell.markDataCursor (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with dataCursor := enabled }

/-- Set the witness cursor marker on a structured cell. -/
def VerifierTapeCell.markRawCursor (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with rawCursor := enabled }

/-- Set the immutable origin marker on a structured cell. -/
def VerifierTapeCell.markOrigin (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with origin := enabled }

/-- Set the simulated NTM tape-head marker on a structured cell. -/
def VerifierTapeCell.markWorkHead (cell : VerifierTapeCell g)
    (enabled : Bool) : VerifierTapeCell g :=
  { cell with workHead := enabled }

end RFTPvsNP
