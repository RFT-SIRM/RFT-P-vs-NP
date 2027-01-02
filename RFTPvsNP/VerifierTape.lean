import Mathlib
import RFTPvsNP.BitCertificateVerifier

namespace RFTPvsNP

/--
Every selected NTM has at least two states and an alphabet of at least
three symbols, so each action block contains at least nine bits.
-/
theorem NTMActionBitBlock.width_ge_nine (M : NTM q g) :
    9 ≤ NTMActionBitBlock.width q g := by
  have hAccept : M.acceptingState.val < q := M.acceptingState.isLt
  have hReject : M.rejectingState.val < q := M.rejectingState.isLt
  have hDistinct :
      M.acceptingState.val ≠ M.rejectingState.val := by
    intro hEqual
    exact M.terminalStatesDistinct (Fin.ext hEqual)
  have hStates : 2 ≤ q := by omega
  have hAlphabet : 3 ≤ g := M.alphabetLowerBound
  simp [NTMActionBitBlock.width]
  omega

/--
After t positive-length path steps, a cursor placed at the instance-length
offset and advanced by one complete action block per step is strictly to
the right of the simulated NTM head. The head starts at the origin; it can
move at most one cell per step, whereas each block advances the cursor by
at least nine cells.

This is the arithmetic separation invariant used by the one-tape program's
rightward return scan. The physical marker-position correspondence is a
separate end-to-end simulation obligation.
-/
theorem NTMPath.head_before_witness_cursor
    (M : NTM q g) (instanceLength steps : Nat)
    {cfg final : Configuration q g}
    (hPath : NTMPath M steps cfg final)
    (hStart : cfg.head = 0)
    (hPositive : 0 < steps) :
    final.head <
      (instanceLength : Int) +
        (steps : Int) * (NTMActionBitBlock.width q g : Int) := by
  obtain ⟨_, hHeadUpper⟩ := NTMPath.head_bounds M hPath
  have hWidth := NTMActionBitBlock.width_ge_nine M
  have hOneLtNine : 1 < 9 := by omega
  have hStrictGrowth :
      steps < steps * NTMActionBitBlock.width q g := by
    calc
      steps = steps * 1 := by omega
      _ < steps * 9 :=
        Nat.mul_lt_mul_of_pos_left hOneLtNine hPositive
      _ ≤ steps * NTMActionBitBlock.width q g :=
        Nat.mul_le_mul_left steps hWidth
  have hCursor :
      steps < instanceLength + steps * NTMActionBitBlock.width q g := by
    omega
  have hHead : final.head ≤ (steps : Int) := by
    rw [hStart] at hHeadUpper
    omega
  have hCursorInt :
      (steps : Int) <
        (instanceLength : Int) +
          (steps : Int) * (NTMActionBitBlock.width q g : Int) := by
    exact_mod_cast hCursor
  exact lt_of_le_of_lt hHead hCursorInt


/-- Blank tape symbol under the shared NTM/DTM input convention. -/
def NTM.blankSymbol (M : NTM q g) : Fin g :=
  ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) M.alphabetLowerBound⟩

/-- Encode a raw input bit under the shared machine alphabet convention. -/
def NTM.encodeBit (M : NTM q g) : Bool → Fin g
  | false => ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) M.alphabetLowerBound⟩
  | true => ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) M.alphabetLowerBound⟩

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

/-- Read the original binary input track from a structured tape symbol. -/
def VerifierTapeSymbol.rawValue :
    VerifierTapeSymbol g → Option Bool
  | .blank => none
  | .inputZero => some false
  | .inputOne => some true
  | .data cell => decodeRawBit cell.raw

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
      have hOne :
          3 + (Fintype.equivFin (VerifierTapeCell g) cell).val ≠ 1 := by omega
      have hTwo :
          3 + (Fintype.equivFin (VerifierTapeCell g) cell).val ≠ 2 := by omega
      simp [encodeVerifierTapeSymbol, decodeVerifierTapeSymbol,
        VerifierTapeAlphabetSize, hOne, hTwo]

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
def VerifierTapeCell.copyRawToWork (M : NTM q g)
    (cell : VerifierTapeCell g) : VerifierTapeCell g :=
  let symbol := match decodeRawBit cell.raw with
    | none => M.blankSymbol
    | some bit => M.encodeBit bit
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

/-- View any tape symbol as a structured track cell. -/
def VerifierTapeSymbol.toCell (M : NTM q g)
    (symbol : VerifierTapeSymbol g) : VerifierTapeCell g :=
  match symbol with
  | .blank => VerifierTapeCell.defaultCell g
  | .inputZero =>
      VerifierTapeCell.fromRaw g (some false) M.blankSymbol
  | .inputOne =>
      VerifierTapeCell.fromRaw g (some true) M.blankSymbol
  | .data cell => cell

/-- Read the simulated NTM symbol at a physical tape position. -/
def VerifierTapeSymbol.workValue (M : NTM q g)
    (symbol : VerifierTapeSymbol g) : Fin g :=
  (symbol.toCell M).workSymbol M.blankSymbol

/-- Update the tracks of a tape symbol, preserving its original raw bit. -/
def VerifierTapeSymbol.updateCell (M : NTM q g)
    (symbol : VerifierTapeSymbol g)
    (update : VerifierTapeCell g → VerifierTapeCell g) :
    VerifierTapeSymbol g :=
  .data (update (symbol.toCell M))

/--
A structured cell update that preserves the raw field cannot change the
raw-value interpretation of a tape symbol.
-/
theorem VerifierTapeSymbol.rawValue_updateCell_of_raw
    (M : NTM q g) (symbol : VerifierTapeSymbol g)
    (update : VerifierTapeCell g → VerifierTapeCell g)
    (hRaw : ∀ cell, (update cell).raw = cell.raw) :
    (symbol.updateCell M update).rawValue = symbol.rawValue := by
  cases symbol <;>
    simp [VerifierTapeSymbol.updateCell, VerifierTapeSymbol.rawValue,
      VerifierTapeSymbol.toCell, VerifierTapeCell.defaultCell,
      VerifierTapeCell.fromRaw, hRaw]

/-- Marker-only cell updates do not alter the simulated work symbol. -/
theorem VerifierTapeSymbol.workValue_updateCell_marker
    (M : NTM q g) (symbol : VerifierTapeSymbol g)
    (marker : VerifierMarker) (enabled : Bool) :
    (symbol.updateCell M
      (fun cell => cell.setMarker marker enabled)).workValue M =
        symbol.workValue M := by
  cases symbol <;>
    simp [VerifierTapeSymbol.updateCell, VerifierTapeSymbol.workValue,
      VerifierTapeSymbol.toCell, VerifierTapeCell.defaultCell,
      VerifierTapeCell.fromRaw, VerifierTapeCell.setMarker,
      VerifierTapeCell.workSymbol]

/--
Any structured cell update preserving its work field also preserves the
simulated NTM work symbol represented by the tape symbol.
-/
theorem VerifierTapeSymbol.workValue_updateCell_of_work
    (M : NTM q g) (symbol : VerifierTapeSymbol g)
    (update : VerifierTapeCell g → VerifierTapeCell g)
    (hWork : ∀ cell, (update cell).work = cell.work) :
    (symbol.updateCell M update).workValue M = symbol.workValue M := by
  cases symbol <;>
    simp [VerifierTapeSymbol.updateCell, VerifierTapeSymbol.workValue,
      VerifierTapeSymbol.toCell, VerifierTapeCell.defaultCell,
      VerifierTapeCell.fromRaw, VerifierTapeCell.workSymbol, hWork]

/-- Read one named cursor or origin flag from any tape symbol. -/
def VerifierTapeSymbol.hasMarker (M : NTM q g)
    (symbol : VerifierTapeSymbol g) (marker : VerifierMarker) : Bool :=
  (symbol.toCell M).hasMarker marker

/-- Set one cursor or origin flag without altering the other tracks. -/
def VerifierTapeSymbol.setMarker (M : NTM q g)
    (symbol : VerifierTapeSymbol g) (marker : VerifierMarker)
    (enabled : Bool) : VerifierTapeSymbol g :=
  symbol.updateCell M (fun cell => cell.setMarker marker enabled)


/-- Finite stages of the one-tape certificate verifier. -/
inductive VerifierPhase where
  | initializeInput
  | scanInputEnd
  | returnToPrefix
  | locateDelimiter
  | setDataOrigin
  | copyInput
  | advancePrefixCursor
  | seekDataCursor
  | copyDataBit
  | advanceDataCursor
  | returnToPrefixCursor
  | seekDataCursorForWitness
  | readCertificateBlock
  | setRawCursorAfterRead
  | seekOrigin
  | seekWorkHead
  | checkCertificateAction
  | advanceWorkHead
  | returnToWitnessCursor
  | accept
  | reject
  deriving DecidableEq, Fintype, Repr

/--
Phases in which the verifier scans the tape without changing the scanned
symbol. Marker positions are therefore invariant during these transitions.
-/
def VerifierTapePreservingPhase (phase : VerifierPhase) : Prop :=
  phase = .returnToPrefix ∨
    phase = .returnToPrefixCursor ∨
    phase = .seekDataCursor ∨
    phase = .seekOrigin ∨
    phase = .seekWorkHead ∨
    phase = .returnToWitnessCursor

/--
Finite control data needed by the verifier.

The block buffer accumulates one fixed-width NTM action block.
The block offset ranges from zero through the complete block width.
The simulated state stores the NTM state being replayed.
The work-head side bit records which side of the immutable origin contains
the simulated NTM tape head.
-/
structure VerifierControlState (q g : Nat) where
  phase : VerifierPhase
  simulatedState : Fin q
  blockOffset : Fin (NTMActionBitBlock.width q g + 1)
  blockBuffer : Fin (NTMActionBitBlock.width q g) → Bool
  workHeadNegative : Bool
  deriving DecidableEq, Fintype

/-- Construct the initial finite control for a fixed NTM. -/
def VerifierControlState.initial (M : NTM q g) :
    VerifierControlState q g :=
  { phase := .initializeInput
    simulatedState := M.initialState
    blockOffset := 0
    blockBuffer := fun _ => false
    workHeadNegative := false }

/-- The current buffer interpreted as one fixed-width transition block. -/
def VerifierControlState.bufferedBlock
    (control : VerifierControlState q g) : NTMActionBitBlock q g :=
  { tag := control.blockBuffer ⟨0, by
      simp [NTMActionBitBlock.width]⟩
    stateBits := fun i => control.blockBuffer ⟨i.val + 1, by
      have hi := i.isLt
      simp [NTMActionBitBlock.width]
      omega⟩
    symbolBits := fun i => control.blockBuffer ⟨q + i.val + 1, by
      have hi := i.isLt
      simp [NTMActionBitBlock.width]
      omega⟩
    moveBits := fun i => control.blockBuffer ⟨q + g + i.val + 1, by
      have hi := i.isLt
      simp [NTMActionBitBlock.width]⟩ }

/-- Replace one bit in the finite transition-block buffer. -/
def VerifierControlState.setBlockBit
    (control : VerifierControlState q g)
    (position : Fin (NTMActionBitBlock.width q g))
    (bit : Bool) : VerifierControlState q g :=
  { control with
    blockBuffer := Function.update control.blockBuffer position bit }

/-- Reading the position just written returns the new bit. -/
@[simp]
theorem VerifierControlState.get_setBlockBit_same
    (control : VerifierControlState q g)
    (position : Fin (NTMActionBitBlock.width q g))
    (bit : Bool) :
    (control.setBlockBit position bit).blockBuffer position = bit := by
  simp [VerifierControlState.setBlockBit]

/-- Writing one buffer position preserves every different position. -/
theorem VerifierControlState.get_setBlockBit_other
    (control : VerifierControlState q g)
    (position other : Fin (NTMActionBitBlock.width q g))
    (bit : Bool) (hDifferent : other ≠ position) :
    (control.setBlockBit position bit).blockBuffer other =
      control.blockBuffer other := by
  simp [VerifierControlState.setBlockBit, hDifferent]

/--
Consume the next raw witness bit into the current block buffer.
The operation returns none once the block is already complete.
-/
def VerifierControlState.consumeBlockBit
    (control : VerifierControlState q g) (bit : Bool) :
    Option (VerifierControlState q g) :=
  if hOffset : control.blockOffset.val <
      NTMActionBitBlock.width q g then
    let position : Fin (NTMActionBitBlock.width q g) :=
      ⟨control.blockOffset.val, hOffset⟩
    some
      { control with
        blockBuffer := Function.update control.blockBuffer position bit
        blockOffset :=
          ⟨control.blockOffset.val + 1, by
            have hWidth := control.blockOffset.isLt
            omega⟩ }
  else
    none

/-- A consumed bit is stored at the old buffer offset. -/
theorem VerifierControlState.consumeBlockBit_stores
    (control : VerifierControlState q g) (bit : Bool)
    (hOffset : control.blockOffset.val <
      NTMActionBitBlock.width q g) :
    let position : Fin (NTMActionBitBlock.width q g) :=
      ⟨control.blockOffset.val, hOffset⟩
    ∃ nextControl,
      control.consumeBlockBit bit = some nextControl ∧
        nextControl.blockBuffer position = bit := by
  dsimp [VerifierControlState.consumeBlockBit]
  simp [hOffset]

/--
Consume a finite sequence of witness bits into consecutive block-buffer
positions, returning none if the remaining block width is insufficient.
-/
def VerifierControlState.consumeBlockBits
    (control : VerifierControlState q g) :
    List Bool → Option (VerifierControlState q g)
  | [] => some control
  | bit :: rest =>
      match control.consumeBlockBit bit with
      | none => none
      | some next => next.consumeBlockBits rest

/-- A successful single-bit consume advances the block offset by one. -/
theorem VerifierControlState.consumeBlockBit_offset
    (control : VerifierControlState q g) (bit : Bool)
    (next : VerifierControlState q g)
    (hConsume : control.consumeBlockBit bit = some next) :
    next.blockOffset.val = control.blockOffset.val + 1 := by
  by_cases hOffset :
      control.blockOffset.val < NTMActionBitBlock.width q g
  · simp [VerifierControlState.consumeBlockBit, hOffset] at hConsume
    subst next
    rfl
  · simp [VerifierControlState.consumeBlockBit, hOffset] at hConsume

/-- A successful block consume advances the offset by the number of bits. -/
theorem VerifierControlState.consumeBlockBits_offset
    (control next : VerifierControlState q g) (bits : List Bool)
    (hConsume : control.consumeBlockBits bits = some next) :
    next.blockOffset.val = control.blockOffset.val + bits.length := by
  induction bits generalizing control with
  | nil =>
      simp [VerifierControlState.consumeBlockBits] at hConsume
      cases hConsume
      simp
  | cons bit rest ih =>
      simp only [VerifierControlState.consumeBlockBits] at hConsume
      cases hOne : control.consumeBlockBit bit with
      | none =>
          simp [hOne] at hConsume
      | some intermediate =>
          have hTail :
              intermediate.consumeBlockBits rest = some next := by
            simpa [VerifierControlState.consumeBlockBits, hOne] using hConsume
          have hOneOffset :=
            VerifierControlState.consumeBlockBit_offset
              control bit intermediate hOne
          have hTailOffset := ih intermediate hTail
          have hConsLength : (bit :: rest).length = rest.length + 1 := by
            simp
          rw [hTailOffset, hOneOffset]
          omega

/--
Consuming later bits never changes a buffer position strictly before the
starting block offset. Each write is made at the current cursor and the
cursor advances monotonically.
-/
theorem VerifierControlState.consumeBlockBits_preserves_buffer_below
    (control next : VerifierControlState q g) (bits : List Bool)
    (hConsume : control.consumeBlockBits bits = some next)
    (position : Fin (NTMActionBitBlock.width q g))
    (hBefore : position.val < control.blockOffset.val) :
    next.blockBuffer position = control.blockBuffer position := by
  induction bits generalizing control position with
  | nil =>
      simp [VerifierControlState.consumeBlockBits] at hConsume
      cases hConsume
      rfl
  | cons bit rest ih =>
      simp only [VerifierControlState.consumeBlockBits] at hConsume
      cases hOne : control.consumeBlockBit bit with
      | none =>
          simp [hOne] at hConsume
      | some intermediate =>
          have hTail :
              intermediate.consumeBlockBits rest = some next := by
            simpa [VerifierControlState.consumeBlockBits, hOne] using hConsume
          have hOneOffset :=
            VerifierControlState.consumeBlockBit_offset
              control bit intermediate hOne
          have hOffsetBound :
              control.blockOffset.val < NTMActionBitBlock.width q g := by
            have hPositionBound := position.isLt
            omega
          let writePosition : Fin (NTMActionBitBlock.width q g) :=
            ⟨control.blockOffset.val, hOffsetBound⟩
          have hPositionNe : position ≠ writePosition := by
            intro hEqual
            have hValues := congrArg Fin.val hEqual
            dsimp [writePosition] at hValues
            omega
          have hIntermediate :
              ({ control with
                  blockBuffer := Function.update control.blockBuffer
                    writePosition bit
                  blockOffset := ⟨control.blockOffset.val + 1, by
                    have hWidth := control.blockOffset.isLt
                    omega⟩ } : VerifierControlState q g) = intermediate := by
            simpa [VerifierControlState.consumeBlockBit, hOffsetBound,
              writePosition] using hOne
          have hOneBuffer :
              intermediate.blockBuffer position =
                control.blockBuffer position := by
            rw [← hIntermediate]
            simp [hPositionNe]
          have hBeforeIntermediate :
              position.val < intermediate.blockOffset.val := by
            rw [hOneOffset]
            omega
          have hTailBuffer :=
            ih intermediate hTail position hBeforeIntermediate
          exact hTailBuffer.trans hOneBuffer

/--
If a finite bit list fits in the remaining block width, consuming it cannot
fail. The bound is expressed using the current offset, so this also supports
reading a suffix of a partially filled block.
-/
theorem VerifierControlState.consumeBlockBits_succeeds
    (control : VerifierControlState q g) (bits : List Bool)
    (hBound :
      control.blockOffset.val + bits.length ≤
        NTMActionBitBlock.width q g) :
    ∃ next, control.consumeBlockBits bits = some next := by
  induction bits generalizing control with
  | nil =>
      exact ⟨control, rfl⟩
  | cons bit rest ih =>
      have hOffset :
          control.blockOffset.val < NTMActionBitBlock.width q g := by
        simp only [List.length] at hBound
        omega
      obtain ⟨intermediate, hOne, _⟩ :=
        VerifierControlState.consumeBlockBit_stores
          control bit hOffset
      have hOneOffset :=
        VerifierControlState.consumeBlockBit_offset
          control bit intermediate hOne
      have hRestBound :
          intermediate.blockOffset.val + rest.length ≤
            NTMActionBitBlock.width q g := by
        simp only [List.length] at hBound
        omega
      obtain ⟨next, hTail⟩ := ih intermediate hRestBound
      refine ⟨next, ?_⟩
      simp [VerifierControlState.consumeBlockBits, hOne, hTail]

/--
Every successfully consumed bit is stored at its consecutive offset in the
resulting block buffer. Positions written earlier in the list are protected
from all later writes.
-/
theorem VerifierControlState.consumeBlockBits_stores
    (control next : VerifierControlState q g) (bits : List Bool)
    (hConsume : control.consumeBlockBits bits = some next) :
    ∀ i, ∀ (hi : i < bits.length),
      next.blockBuffer
        ⟨control.blockOffset.val + i, by
          have hOffset :=
            VerifierControlState.consumeBlockBits_offset
              control next bits hConsume
          have hNext := next.blockOffset.isLt
          have hWithin :
              control.blockOffset.val + i < next.blockOffset.val := by
            rw [hOffset]
            omega
          exact Nat.lt_of_lt_of_le hWithin (Nat.le_of_lt_succ hNext)⟩ =
            bits[i]? := by
  induction bits generalizing control next with
  | nil =>
      intro i hi
      simp at hi
  | cons bit rest ih =>
      intro i hi
      simp only [VerifierControlState.consumeBlockBits] at hConsume
      cases hOne : control.consumeBlockBit bit with
      | none =>
          simp [hOne] at hConsume
      | some intermediate =>
          have hTail :
              intermediate.consumeBlockBits rest = some next := by
            simpa [VerifierControlState.consumeBlockBits, hOne] using hConsume
          have hOneOffset :=
            VerifierControlState.consumeBlockBit_offset
              control bit intermediate hOne
          cases i with
          | zero =>
              have hOffsetBound :
                  control.blockOffset.val <
                    NTMActionBitBlock.width q g := by
                have hFinalOffset :=
                  VerifierControlState.consumeBlockBits_offset
                    control next (bit :: rest) hConsume
                have hNext := next.blockOffset.isLt
                simp only [List.length] at hFinalOffset
                omega
              let position : Fin (NTMActionBitBlock.width q g) :=
                ⟨control.blockOffset.val, hOffsetBound⟩
              have hIntermediate :
                  ({ control with
                      blockBuffer := Function.update control.blockBuffer
                        position bit
                      blockOffset := ⟨control.blockOffset.val + 1, by
                        have hWidth := control.blockOffset.isLt
                        omega⟩ } : VerifierControlState q g) =
                    intermediate := by
                simpa [VerifierControlState.consumeBlockBit,
                  hOffsetBound, position] using hOne
              have hStored :
                  intermediate.blockBuffer position = bit := by
                rw [← hIntermediate]
                simp [position]
              have hBefore :
                  position.val < intermediate.blockOffset.val := by
                rw [hOneOffset]
                exact Nat.lt_succ_self _
              have hTailPreserves :=
                VerifierControlState.consumeBlockBits_preserves_buffer_below
                  intermediate next rest hTail position hBefore
              simpa [position] using hTailPreserves.trans hStored
          | succ j =>
              have hj : j < rest.length := by
                simpa using hi
              have hPositionEq :
                  (⟨control.blockOffset.val + (j + 1),
                    by
                      have hFinalOffset :=
                        VerifierControlState.consumeBlockBits_offset
                          control next (bit :: rest) hConsume
                      have hNext := next.blockOffset.isLt
                      simp only [List.length] at hFinalOffset
                      omega⟩ : Fin (NTMActionBitBlock.width q g)) =
                  (⟨intermediate.blockOffset.val + j,
                    by
                      have hFinalOffset :=
                        VerifierControlState.consumeBlockBits_offset
                          intermediate next rest hTail
                      have hNext := next.blockOffset.isLt
                      omega⟩ : Fin (NTMActionBitBlock.width q g)) := by
                apply Fin.ext
                simp [hOneOffset]
                omega
              have hTailStored :=
                ih intermediate next hTail j hj
              rw [hPositionEq]
              exact hTailStored

/-- A consumed bit changes only the buffer and block offset. -/
theorem VerifierControlState.consumeBlockBit_preserves_control_fields
    (control next : VerifierControlState q g) (bit : Bool)
    (hConsume : control.consumeBlockBit bit = some next) :
    next.phase = control.phase ∧
    next.simulatedState = control.simulatedState ∧
    next.workHeadNegative = control.workHeadNegative := by
  by_cases hOffset :
      control.blockOffset.val < NTMActionBitBlock.width q g
  · simp [VerifierControlState.consumeBlockBit, hOffset] at hConsume
    subst next
    exact ⟨rfl, rfl, rfl⟩
  · simp [VerifierControlState.consumeBlockBit, hOffset] at hConsume

/-- A successful sequence of buffer-bit consumptions preserves all other
finite-control fields. -/
theorem VerifierControlState.consumeBlockBits_preserves_control_fields
    (control next : VerifierControlState q g) (bits : List Bool)
    (hConsume : control.consumeBlockBits bits = some next) :
    next.phase = control.phase ∧
    next.simulatedState = control.simulatedState ∧
    next.workHeadNegative = control.workHeadNegative := by
  induction bits generalizing control with
  | nil =>
      simp [VerifierControlState.consumeBlockBits] at hConsume
      cases hConsume
      exact ⟨rfl, rfl, rfl⟩
  | cons bit rest ih =>
      simp only [VerifierControlState.consumeBlockBits] at hConsume
      cases hOne : control.consumeBlockBit bit with
      | none =>
          simp [hOne] at hConsume
      | some intermediate =>
          have hTail :
              intermediate.consumeBlockBits rest = some next := by
            simpa [VerifierControlState.consumeBlockBits, hOne] using hConsume
          have hOneFields :=
            VerifierControlState.consumeBlockBit_preserves_control_fields
              control intermediate bit hOne
          have hTailFields := ih intermediate hTail
          exact ⟨hTailFields.1.trans hOneFields.1,
            hTailFields.2.1.trans hOneFields.2.1,
            hTailFields.2.2.trans hOneFields.2.2⟩

/-- The block reader is complete exactly at the fixed width. -/
def VerifierControlState.blockComplete
    (control : VerifierControlState q g) : Bool :=
  decide (control.blockOffset.val = NTMActionBitBlock.width q g)

/-- Reset the block buffer after a complete certificate symbol. -/
def VerifierControlState.resetBlock
    (control : VerifierControlState q g) :
    VerifierControlState q g :=
  { control with
    blockOffset := 0
    blockBuffer := fun _ => false }

/-- Resetting a block sets its offset to zero. -/
@[simp]
theorem VerifierControlState.resetBlock_offset
    (control : VerifierControlState q g) :
    (control.resetBlock).blockOffset.val = 0 := rfl

/-- Resetting a block clears every buffered bit. -/
@[simp]
theorem VerifierControlState.resetBlock_buffer
    (control : VerifierControlState q g)
    (position : Fin (NTMActionBitBlock.width q g)) :
    (control.resetBlock).blockBuffer position = false := rfl

/-- The number of distinct finite control states for fixed q and g. -/
def VerifierControlState.count (q g : Nat) : Nat :=
  Fintype.card (VerifierControlState q g)

/-- Encode the structured control record as a finite-state index. -/
noncomputable def encodeVerifierControlState :
    VerifierControlState q g →
      Fin (VerifierControlState.count q g) :=
  Fintype.equivFin (VerifierControlState q g)

/-- Decode a finite-state index into the structured verifier control record. -/
noncomputable def decodeVerifierControlState :
    Fin (VerifierControlState.count q g) →
      VerifierControlState q g :=
  (Fintype.equivFin (VerifierControlState q g)).symm

/-- The finite state encoding has an exact round trip. -/
theorem decodeVerifierControlState_encode
    (control : VerifierControlState q g) :
    decodeVerifierControlState (encodeVerifierControlState control) =
      control := by
  exact Equiv.symm_apply_apply _ control

/-- The finite control encoding is injective. -/
theorem encodeVerifierControlState_injective :
    Function.Injective (@encodeVerifierControlState q g) :=
  (Fintype.equivFin (VerifierControlState q g)).injective


/-- The structured finite-state transition table of a one-tape verifier. -/
abbrev VerifierControlProgram (q g : Nat) :=
  VerifierControlState q g →
    VerifierTapeSymbol g →
      Option (VerifierControlState q g × VerifierTapeSymbol g × Move)

/-- The accepting control record of a fixed NTM verifier. -/
def VerifierControlState.accepting (M : NTM q g) :
    VerifierControlState q g :=
  { (VerifierControlState.initial M) with phase := .accept }

/-- The rejecting control record of a fixed NTM verifier. -/
def VerifierControlState.rejecting (M : NTM q g) :
    VerifierControlState q g :=
  { (VerifierControlState.initial M) with phase := .reject }

/--
Compile a finite structured control program into the repository's
deterministic one-tape Turing-machine model.

This construction fixes a finite state index and a finite tape alphabet.
The supplied program remains responsible for the verifier's actual
phase-by-phase transition logic.
-/
noncomputable def compileVerifierProgram (M : NTM q g)
    (program : VerifierControlProgram q g) :
    DTM (VerifierControlState.count q g) (VerifierTapeAlphabetSize g) where
  alphabetLowerBound := by
    simp [VerifierTapeAlphabetSize]
  initialState :=
    encodeVerifierControlState (VerifierControlState.initial M)
  acceptingState :=
    encodeVerifierControlState (VerifierControlState.accepting M)
  rejectingState :=
    encodeVerifierControlState (VerifierControlState.rejecting M)
  terminalStatesDistinct := by
    intro hEqual
    have hControl :=
      encodeVerifierControlState_injective hEqual
    have hPhase :=
      congrArg VerifierControlState.phase hControl
    cases hPhase
  transition := fun state symbol =>
    match program
        (decodeVerifierControlState state)
        (decodeVerifierTapeSymbol g symbol) with
    | none => none
    | some (nextState, writtenSymbol, movement) =>
        some
          (encodeVerifierControlState nextState,
            encodeVerifierTapeSymbol g writtenSymbol,
            movement)

/-- The compiled DTM uses exactly the supplied finite control transition. -/
theorem compileVerifierProgram_transition
    (M : NTM q g) (program : VerifierControlProgram q g)
    (state : Fin (VerifierControlState.count q g))
    (symbol : Fin (VerifierTapeAlphabetSize g)) :
    (compileVerifierProgram M program).transition state symbol =
      (program (decodeVerifierControlState state)
        (decodeVerifierTapeSymbol g symbol)).map
          (fun action =>
            (encodeVerifierControlState action.1,
              encodeVerifierTapeSymbol g action.2.1,
              action.2.2)) := by
  cases hProgram :
      program (decodeVerifierControlState state)
        (decodeVerifierTapeSymbol g symbol) <;>
    simp [compileVerifierProgram, hProgram]

/-- The compiled DTM starts in the structured verifier's initial phase. -/
theorem compileVerifierProgram_initialState
    (M : NTM q g) (program : VerifierControlProgram q g) :
    decodeVerifierControlState
      (compileVerifierProgram M program).initialState =
        VerifierControlState.initial M := by
  exact decodeVerifierControlState_encode (VerifierControlState.initial M)

/-- The DTM's reserved input-zero symbol decodes to the raw-zero constructor. -/
theorem decodeVerifierTapeSymbol_zeroInput (g : Nat) :
    decodeVerifierTapeSymbol g
      ⟨1, by simp [VerifierTapeAlphabetSize]; omega⟩ =
        VerifierTapeSymbol.inputZero := by
  simp [decodeVerifierTapeSymbol, VerifierTapeAlphabetSize]

/-- The DTM's reserved input-one symbol decodes to the raw-one constructor. -/
theorem decodeVerifierTapeSymbol_oneInput (g : Nat) :
    decodeVerifierTapeSymbol g
      ⟨2, by simp [VerifierTapeAlphabetSize]; omega⟩ =
        VerifierTapeSymbol.inputOne := by
  simp [decodeVerifierTapeSymbol, VerifierTapeAlphabetSize]

/-- A blank DTM tape cell decodes to the verifier's blank symbol. -/
theorem decodeVerifierTapeSymbol_blankInput (g : Nat) :
    decodeVerifierTapeSymbol g
      ⟨0, by simp [VerifierTapeAlphabetSize]⟩ =
        VerifierTapeSymbol.blank := by
  simp [decodeVerifierTapeSymbol, VerifierTapeAlphabetSize]


/--
The local transition program for the one-tape NTM path verifier.

The raw track is converted to structured cells, the unary length prefix is
paired with a cursor over the instance, and the instance is copied to the
work track. The witness cursor then reads fixed-width blocks. For each
transition block, the program seeks the origin and simulated work head,
checks the chosen NTM transition, updates the work track, moves the work-head
marker, and returns to the witness cursor.
-/
def NTM.verifierControlProgram (M : NTM q g) :
    VerifierControlProgram q g :=
  fun control symbol =>
    let cell := symbol.toCell M
    let rejectControl := VerifierControlState.rejecting M
    match control.phase with
    | .initializeInput =>
        match symbol with
        | .inputZero =>
            let initialCell :=
              (VerifierTapeCell.fromRaw g (some false)
                (M.blankSymbol)).markPrefixCursor true
            some ({ control with phase := .scanInputEnd },
              .data initialCell, .right)
        | .inputOne =>
            let initialCell :=
              (VerifierTapeCell.fromRaw g (some true)
                (M.blankSymbol)).markPrefixCursor true
            some ({ control with phase := .scanInputEnd },
              .data initialCell, .right)
        | _ => some (rejectControl, symbol, .stay)
    | .scanInputEnd =>
        match symbol with
        | .inputZero =>
            some (control, .data
              (VerifierTapeCell.fromRaw g (some false)
                (M.blankSymbol)), .right)
        | .inputOne =>
            some (control, .data
              (VerifierTapeCell.fromRaw g (some true)
                (M.blankSymbol)), .right)
        | .blank =>
            some ({ control with phase := .returnToPrefix },
              .data (VerifierTapeCell.defaultCell g), .left)
        | .data _ => some (rejectControl, symbol, .stay)
    | .returnToPrefix =>
        if cell.hasMarker .prefixCursor then
          some ({ control with phase := .locateDelimiter }, symbol, .stay)
        else
          some (control, symbol, .left)
    | .locateDelimiter =>
        match symbol.rawValue with
        | some true => some (control, symbol, .right)
        | some false =>
            let delimiter := symbol.updateCell M
              (fun current => current.markPrefixEnd true)
            some ({ control with phase := .setDataOrigin },
              delimiter, .right)
        | none => some (rejectControl, symbol, .stay)
    | .setDataOrigin =>
        let originCell := symbol.updateCell M
          (fun current =>
            (current.markOrigin true).markDataCursor true
              |>.markWorkHead true)
        some ({ control with phase := .returnToPrefixCursor },
          originCell, .left)
    | .returnToPrefixCursor =>
        if cell.hasMarker .prefixCursor then
          some ({ control with phase := .copyInput }, symbol, .stay)
        else
          some (control, symbol, .left)
    | .copyInput =>
        if cell.hasMarker .prefixEnd then
          some ({ control with phase := .seekDataCursorForWitness },
            symbol, .right)
        else
          let cleared := symbol.updateCell M
            (fun current => current.markPrefixCursor false)
          some ({ control with phase := .advancePrefixCursor },
            cleared, .right)
    | .advancePrefixCursor =>
        let next := symbol.updateCell M
          (fun current => current.markPrefixCursor true)
        some ({ control with phase := .seekDataCursor }, next, .right)
    | .seekDataCursor =>
        if cell.hasMarker .dataCursor then
          some ({ control with phase := .copyDataBit }, symbol, .stay)
        else
          some (control, symbol, .right)
    | .copyDataBit =>
        match symbol.rawValue with
        | none => some (rejectControl, symbol, .stay)
        | some _ =>
            let copied := symbol.updateCell M
              (fun current =>
                (current.copyRawToWork M).markDataCursor false)
            some ({ control with phase := .advanceDataCursor },
              copied, .right)
    | .advanceDataCursor =>
        let next := symbol.updateCell M
          (fun current => current.markDataCursor true)
        some ({ control with phase := .returnToPrefixCursor },
          next, .left)
    | .seekDataCursorForWitness =>
        if cell.hasMarker .dataCursor then
          let witnessCell := symbol.updateCell M
            (fun current =>
              (current.markDataCursor false).markRawCursor true)
          some ({ control with phase := .readCertificateBlock },
            witnessCell, .stay)
        else
          some (control, symbol, .right)
    | .readCertificateBlock =>
        match symbol.rawValue with
        | none =>
            if control.blockOffset.val = 0 ∧
                control.simulatedState = M.acceptingState then
              some (VerifierControlState.accepting M, symbol, .stay)
            else
              some (rejectControl, symbol, .stay)
        | some bit =>
            match control.consumeBlockBit bit with
            | none => some (rejectControl, symbol, .stay)
            | some nextControl =>
                let cleared := symbol.updateCell M
                  (fun current => current.markRawCursor false)
                some ({ nextControl with phase := .setRawCursorAfterRead },
                  cleared, .right)
    | .setRawCursorAfterRead =>
        let next := symbol.updateCell M
          (fun current => current.markRawCursor true)
        let nextPhase :=
          if control.blockOffset.val = NTMActionBitBlock.width q g then
            VerifierPhase.seekOrigin
          else
            VerifierPhase.readCertificateBlock
        some ({ control with phase := nextPhase }, next, .stay)
    | .seekOrigin =>
        if cell.hasMarker .origin then
          some ({ control with phase := .seekWorkHead }, symbol, .stay)
        else
          some (control, symbol, .left)
    | .seekWorkHead =>
        if cell.hasMarker .workHead then
          some ({ control with phase := .checkCertificateAction },
            symbol, .stay)
        else if control.workHeadNegative then
          some (control, symbol, .left)
        else
          some (control, symbol, .right)
    | .checkCertificateAction =>
        let scannedSymbol := symbol.workValue M
        match decodeNTMActionBitBlock q g control.bufferedBlock with
        | none => some (rejectControl, symbol, .stay)
        | some none =>
            if control.simulatedState = M.acceptingState ∨
                control.simulatedState = M.rejectingState ∨
                M.transition control.simulatedState scannedSymbol = [] then
              let reset := control.resetBlock
              some ({ reset with phase := .returnToWitnessCursor },
                symbol, .stay)
            else
              some (rejectControl, symbol, .stay)
        | some (some action) =>
            if control.simulatedState = M.acceptingState ∨
                control.simulatedState = M.rejectingState then
              some (rejectControl, symbol, .stay)
            else if action ∈ M.transition control.simulatedState scannedSymbol then
              let updatedCell :=
                { cell with
                  work := encodeWorkSymbol (some action.2.1) }
              let updatedCell := updatedCell.markWorkHead false
              let negative :=
                if cell.hasMarker .origin then
                  decide (action.2.2 = .left)
                else
                  control.workHeadNegative
              let reset := control.resetBlock
              let nextControl :=
                { reset with
                  phase := .advanceWorkHead
                  simulatedState := action.1
                  workHeadNegative := negative }
              some (nextControl, .data updatedCell, action.2.2)
            else
              some (rejectControl, symbol, .stay)
    | .advanceWorkHead =>
        let targetCell := cell.markWorkHead true
        let negative :=
          if cell.hasMarker .origin then false
          else control.workHeadNegative
        some ({ control with
          phase := .returnToWitnessCursor
          workHeadNegative := negative }, .data targetCell, .stay)
    | .returnToWitnessCursor =>
        if cell.hasMarker .rawCursor then
          some ({ control with phase := .readCertificateBlock },
            symbol, .stay)
        else
          some (control, symbol, .right)
    | .accept => none
    | .reject => none

/-- Phases strictly before the first raw witness bit is read. -/
def VerifierPhase.beforeFirstCertificateRead
    (phase : VerifierPhase) : Prop :=
  phase = .initializeInput ∨
    phase = .scanInputEnd ∨
    phase = .returnToPrefix ∨
    phase = .locateDelimiter ∨
    phase = .setDataOrigin ∨
    phase = .returnToPrefixCursor ∨
    phase = .copyInput ∨
    phase = .advancePrefixCursor ∨
    phase = .seekDataCursor ∨
    phase = .copyDataBit ∨
    phase = .advanceDataCursor ∨
    phase = .seekDataCursorForWitness

/--
The block accumulator remains at its initial state before the first
certificate bit is read: simulated NTM state unchanged, zero block offset,
empty buffer, and the work-head side flag unset.
-/
def VerifierControlState.initialBlockAccumulator
    (M : NTM q g) (control : VerifierControlState q g) : Prop :=
  control.simulatedState = M.initialState ∧
  control.blockOffset = 0 ∧
  control.blockBuffer = (fun _ => false) ∧
  control.workHeadNegative = false

/--
Every successful transition of the finite-control program before its first
certificate read preserves the initial block accumulator. Rejecting control
records also satisfy the accumulator fields because they are derived from
the canonical initial record.
-/
theorem NTM.verifierControlProgram_preserves_initialBlockAccumulator
    (M : NTM q g) (control : VerifierControlState q g)
    (symbol : VerifierTapeSymbol g)
    (nextControl : VerifierControlState q g)
    (writtenSymbol : VerifierTapeSymbol g) (movement : Move)
    (hPhase :
      VerifierPhase.beforeFirstCertificateRead control.phase)
    (hPristine :
      VerifierControlState.initialBlockAccumulator M control)
    (hProgram :
      M.verifierControlProgram control symbol =
        some (nextControl, writtenSymbol, movement)) :
    VerifierControlState.initialBlockAccumulator M nextControl := by
  rcases hPristine with ⟨hState, hOffset, hBuffer, hSide⟩
  rcases hPhase with hPhase | hPhase | hPhase | hPhase | hPhase | hPhase
      | hPhase | hPhase | hPhase | hPhase | hPhase | hPhase
  all_goals
    simp only [NTM.verifierControlProgram, hPhase] at hProgram
    repeat' first
      | split at hProgram
    all_goals
      first
      | have hNextControl :=
          congrArg Prod.fst (Option.some.inj hProgram)
        cases hNextControl
        simp [VerifierControlState.initialBlockAccumulator,
          VerifierControlState.rejecting, VerifierControlState.initial,
          hState, hOffset, hBuffer, hSide]
      | simp at hProgram

/--
After the first certificate-read phase has been entered, the control program
can never return to any input-preparation or witness-cursor setup phase.
-/
theorem NTM.verifierControlProgram_afterFirstCertificateRead_neverBefore
    (M : NTM q g) (control : VerifierControlState q g)
    (symbol : VerifierTapeSymbol g)
    (nextControl : VerifierControlState q g)
    (writtenSymbol : VerifierTapeSymbol g) (movement : Move)
    (hAfter :
      ¬ VerifierPhase.beforeFirstCertificateRead control.phase)
    (hProgram :
      M.verifierControlProgram control symbol =
        some (nextControl, writtenSymbol, movement)) :
    ¬ VerifierPhase.beforeFirstCertificateRead nextControl.phase := by
  cases hPhase : control.phase <;>
    simp_all [VerifierPhase.beforeFirstCertificateRead]
  all_goals
    simp only [NTM.verifierControlProgram, hPhase] at hProgram
    repeat' first
      | split at hProgram
    all_goals
      first
      | have hNextControl :=
          congrArg Prod.fst (Option.some.inj hProgram)
        have hNextPhase :=
          congrArg VerifierControlState.phase hNextControl
        rw [← hNextPhase]
        simp [hPhase, VerifierPhase.beforeFirstCertificateRead,
          VerifierControlState.rejecting,
          VerifierControlState.accepting,
          VerifierControlState.initial]
      | simp at hProgram

/-- The selected one-tape DTM obtained from the finite NTM verifier program. -/
noncomputable def NTM.oneTapeVerifier (M : NTM q g) :
    DTM (VerifierControlState.count q g) (VerifierTapeAlphabetSize g) :=
  compileVerifierProgram M M.verifierControlProgram

/-- The one-tape verifier's initial state decodes to the initialization phase. -/
theorem NTM.oneTapeVerifier_initialState (M : NTM q g) :
    decodeVerifierControlState M.oneTapeVerifier.initialState =
      VerifierControlState.initial M := by
  exact compileVerifierProgram_initialState M M.verifierControlProgram


/-- The selected DTM's accepting state decodes to the canonical accept control. -/
theorem NTM.oneTapeVerifier_acceptingState_decoded (M : NTM q g) :
    decodeVerifierControlState M.oneTapeVerifier.acceptingState =
      VerifierControlState.accepting M := by
  exact decodeVerifierControlState_encode (VerifierControlState.accepting M)

/-- The selected DTM's rejecting state decodes to the canonical reject control. -/
theorem NTM.oneTapeVerifier_rejectingState_decoded (M : NTM q g) :
    decodeVerifierControlState M.oneTapeVerifier.rejectingState =
      VerifierControlState.rejecting M := by
  exact decodeVerifierControlState_encode (VerifierControlState.rejecting M)

/--
A structured view of the one-tape verifier configuration. The physical tape
is decoded into its finite tracks, while the control state and head position
are retained explicitly.
-/
structure VerifierConfiguration (q g : Nat) where
  control : VerifierControlState q g
  head : Int
  tape : Int → VerifierTapeSymbol g

/-- One step of the finite structured verifier program. -/
def VerifierConfiguration.step (M : NTM q g)
    (cfg : VerifierConfiguration q g) :
    Option (VerifierConfiguration q g) :=
  match M.verifierControlProgram cfg.control (cfg.tape cfg.head) with
  | none => none
  | some (nextControl, writtenSymbol, movement) =>
      some
        { control := nextControl
          head := moveHead cfg.head movement
          tape := fun position =>
            if position = cfg.head then writtenSymbol else cfg.tape position }

/--
A successful structured machine step preserves the initial block accumulator
whenever the current control phase is strictly before the first certificate
read. The control-program lemma supplies the finite-control part; the tape
write and head movement are irrelevant to these fields.
-/
theorem VerifierConfiguration.step_preserves_initialBlockAccumulator
    (M : NTM q g) (cfg next : VerifierConfiguration q g)
    (hPhase :
      VerifierPhase.beforeFirstCertificateRead cfg.control.phase)
    (hPristine :
      VerifierControlState.initialBlockAccumulator M cfg.control)
    (hStep : cfg.step M = some next) :
    VerifierControlState.initialBlockAccumulator M next.control := by
  cases hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) with
  | none =>
      simp [VerifierConfiguration.step, hProgram] at hStep
  | some action =>
      rcases action with ⟨nextControl, writtenSymbol, movement⟩
      have hProgramExact :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (nextControl, writtenSymbol, movement) := hProgram
      have hFields :=
        M.verifierControlProgram_preserves_initialBlockAccumulator
          cfg.control (cfg.tape cfg.head) nextControl writtenSymbol movement
          hPhase hPristine hProgramExact
      have hStructuredStep :
          some
            ({ control := nextControl
               head := moveHead cfg.head movement
               tape := fun position =>
                 if position = cfg.head then writtenSymbol else cfg.tape position } :
              VerifierConfiguration q g) = some next := by
        simpa [VerifierConfiguration.step, hProgramExact] using hStep
      have hConfig := Option.some.inj hStructuredStep
      have hControl := congrArg VerifierConfiguration.control hConfig
      rw [← hControl]
      exact hFields

/--
A successful structured machine step cannot return to an input-preparation
phase once the first certificate-read phase has been reached.
-/
theorem VerifierConfiguration.step_afterFirstCertificateRead_neverBefore
    (M : NTM q g) (cfg next : VerifierConfiguration q g)
    (hAfter :
      ¬ VerifierPhase.beforeFirstCertificateRead cfg.control.phase)
    (hStep : cfg.step M = some next) :
    ¬ VerifierPhase.beforeFirstCertificateRead next.control.phase := by
  cases hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) with
  | none =>
      simp [VerifierConfiguration.step, hProgram] at hStep
  | some action =>
      rcases action with ⟨nextControl, writtenSymbol, movement⟩
      have hProgramExact :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (nextControl, writtenSymbol, movement) := hProgram
      have hNotBefore :=
        M.verifierControlProgram_afterFirstCertificateRead_neverBefore
          cfg.control (cfg.tape cfg.head) nextControl writtenSymbol movement
          hAfter hProgramExact
      have hConfig :
          ({ control := nextControl
             head := moveHead cfg.head movement
             tape := fun position =>
               if position = cfg.head then writtenSymbol else cfg.tape position } :
              VerifierConfiguration q g) = next := by
        apply Option.some.inj
        simpa [VerifierConfiguration.step, hProgramExact] using hStep
      have hControl := congrArg VerifierConfiguration.control hConfig
      rw [← hControl]
      exact hNotBefore

/--
The three core physical markers have unique tape positions. The witness
cursor must remain strictly to the right of the simulated work-head marker.
This is the stable-layout invariant used while the control head scans
between markers; marker-transfer microsteps are treated separately.
-/
structure VerifierCoreMarkerLayout (M : NTM q g)
    (cfg : VerifierConfiguration q g) where
  originPosition : Int
  rawCursorPosition : Int
  workHeadPosition : Int
  originAt :
    (cfg.tape originPosition).hasMarker M .origin = true
  originUnique :
    ∀ position, (cfg.tape position).hasMarker M .origin = true →
      position = originPosition
  rawCursorAt :
    (cfg.tape rawCursorPosition).hasMarker M .rawCursor = true
  rawCursorUnique :
    ∀ position, (cfg.tape position).hasMarker M .rawCursor = true →
      position = rawCursorPosition
  workHeadAt :
    (cfg.tape workHeadPosition).hasMarker M .workHead = true
  workHeadUnique :
    ∀ position, (cfg.tape position).hasMarker M .workHead = true →
      position = workHeadPosition
  cursorRightOfWorkHead : workHeadPosition < rawCursorPosition

/-- A structured configuration exposes a named marker at a tape position. -/
def VerifierConfiguration.markerAt (M : NTM q g)
    (cfg : VerifierConfiguration q g) (marker : VerifierMarker)
    (position : Int) : Prop :=
  (cfg.tape position).hasMarker M marker = true

/-- A core marker has exactly one physical position on the tape. -/
def VerifierConfiguration.uniqueMarkerAt (M : NTM q g)
    (cfg : VerifierConfiguration q g) (marker : VerifierMarker)
    (position : Int) : Prop :=
  cfg.markerAt M marker position ∧
    ∀ other, cfg.markerAt M marker other → other = position

/-- A marker-track equality transports uniqueness to another configuration. -/
theorem VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
    (M : NTM q g) {before after : VerifierConfiguration q g}
    (marker : VerifierMarker) (position : Int)
    (hTrack : ∀ cell,
      (after.tape cell).hasMarker M marker =
        (before.tape cell).hasMarker M marker)
    (hBefore : before.uniqueMarkerAt M marker position) :
    after.uniqueMarkerAt M marker position := by
  rcases hBefore with ⟨hAt, hUnique⟩
  refine ⟨?_, ?_⟩
  · have hAtBefore :
        (before.tape position).hasMarker M marker = true := by
      simpa [VerifierConfiguration.markerAt] using hAt
    change (after.tape position).hasMarker M marker = true
    rw [hTrack position]
    exact hAtBefore
  · intro other hMarker
    have hBeforeMarker : before.markerAt M marker other := by
      change (before.tape other).hasMarker M marker = true
      change (after.tape other).hasMarker M marker = true at hMarker
      rw [hTrack other] at hMarker
      exact hMarker
    exact hUnique other hBeforeMarker

/-- Tape equality also transports uniqueness of any marker track. -/
theorem VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
    (M : NTM q g) {before after : VerifierConfiguration q g}
    (marker : VerifierMarker) (position : Int)
    (hTape : ∀ cell, after.tape cell = before.tape cell)
    (hBefore : before.uniqueMarkerAt M marker position) :
    after.uniqueMarkerAt M marker position :=
  VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
    M marker position
    (by
      intro cell
      rw [hTape cell])
    hBefore


/--
The setDataOrigin microstep creates the unique origin, data cursor, and
work-head markers at the current cell, provided those markers were absent
before the write. It changes no other tape position.
-/
theorem VerifierConfiguration.step_setDataOrigin
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .setDataOrigin)
    (hOriginAbsent :
      ∀ position, (cfg.tape position).hasMarker M .origin = false)
    (hDataCursorAbsent :
      ∀ position, (cfg.tape position).hasMarker M .dataCursor = false)
    (hWorkHeadAbsent :
      ∀ position, (cfg.tape position).hasMarker M .workHead = false)
    (hRawCursorAbsent :
      ∀ position, (cfg.tape position).hasMarker M .rawCursor = false) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .returnToPrefixCursor ∧
      next.head = moveHead cfg.head .left ∧
      (∀ position, position ≠ cfg.head →
        next.tape position = cfg.tape position) ∧
      next.uniqueMarkerAt M .origin cfg.head ∧
      next.uniqueMarkerAt M .dataCursor cfg.head ∧
      next.uniqueMarkerAt M .workHead cfg.head ∧
      (next.tape cfg.head).rawValue = (cfg.tape cfg.head).rawValue ∧
      (∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M) ∧
      (∀ position,
        (next.tape position).hasMarker M .prefixCursor =
          (cfg.tape position).hasMarker M .prefixCursor) ∧
      (∀ position,
        (next.tape position).hasMarker M .prefixEnd =
          (cfg.tape position).hasMarker M .prefixEnd) ∧
      (∀ position,
        (next.tape position).hasMarker M .rawCursor = false) := by
  let original := cfg.tape cfg.head
  let writtenCell := original.updateCell M (fun current =>
    ((current.markOrigin true).markDataCursor true).markWorkHead true)
  let next : VerifierConfiguration q g :=
    { control := { cfg.control with phase := .returnToPrefixCursor }
      head := moveHead cfg.head .left
      tape := fun position =>
        if position = cfg.head then writtenCell else cfg.tape position }
  have hOriginAtHead : writtenCell.hasMarker M .origin = true := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell, VerifierTapeCell.markOrigin,
      VerifierTapeCell.markDataCursor, VerifierTapeCell.markWorkHead,
      VerifierTapeCell.setMarker, VerifierTapeCell.hasMarker,
      VerifierMarker.position]
  have hDataCursorAtHead : writtenCell.hasMarker M .dataCursor = true := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell, VerifierTapeCell.markOrigin,
      VerifierTapeCell.markDataCursor, VerifierTapeCell.markWorkHead,
      VerifierTapeCell.setMarker, VerifierTapeCell.hasMarker,
      VerifierMarker.position]
  have hWorkHeadAtHead : writtenCell.hasMarker M .workHead = true := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell, VerifierTapeCell.markOrigin,
      VerifierTapeCell.markDataCursor, VerifierTapeCell.markWorkHead,
      VerifierTapeCell.setMarker, VerifierTapeCell.hasMarker,
      VerifierMarker.position]
  have hTapeOther :
      ∀ position, position ≠ cfg.head → next.tape position = cfg.tape position := by
    intro position hPosition
    simp [next, hPosition]
  have hUnique :
      ∀ marker,
        writtenCell.hasMarker M marker = true →
        (∀ position, (cfg.tape position).hasMarker M marker = false) →
        next.uniqueMarkerAt M marker cfg.head := by
    intro marker hAt hAbsent
    unfold VerifierConfiguration.uniqueMarkerAt VerifierConfiguration.markerAt
    constructor
    · simpa [next] using hAt
    · intro position hMarker
      by_cases hPosition : position = cfg.head
      · exact hPosition
      · have hTape := hTapeOther position hPosition
        rw [hTape] at hMarker
        rw [hAbsent position] at hMarker
        contradiction
  have hRawWrittenAtHead : writtenCell.rawValue = original.rawValue := by
    change
      (original.updateCell M (fun current =>
        ((current.markOrigin true).markDataCursor true).markWorkHead true)).rawValue =
        original.rawValue
    apply VerifierTapeSymbol.rawValue_updateCell_of_raw
    intro cell
    simp [VerifierTapeCell.markOrigin, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.markWorkHead, VerifierTapeCell.setMarker]
  have hRawAtHead :
      (next.tape cfg.head).rawValue = (cfg.tape cfg.head).rawValue := by
    simpa [next, writtenCell, original] using hRawWrittenAtHead
  have hWorkValueWritten :
      writtenCell.workValue M = original.workValue M :=
    VerifierTapeSymbol.workValue_updateCell_of_work
      M original
      (fun current =>
        ((current.markOrigin true).markDataCursor true).markWorkHead true)
      (by
        intro cell
        simp [VerifierTapeCell.markOrigin, VerifierTapeCell.markDataCursor,
          VerifierTapeCell.markWorkHead, VerifierTapeCell.setMarker])
  have hWorkValueTrack :
      ∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, writtenCell, original] using hWorkValueWritten
    · simp [next, hPosition]
  have hPrefixCursorWritten :
      writtenCell.hasMarker M .prefixCursor =
        original.hasMarker M .prefixCursor := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
      VerifierTapeCell.markOrigin, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.markWorkHead, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hRawCursorWritten :
      writtenCell.hasMarker M .rawCursor =
        original.hasMarker M .rawCursor := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
      VerifierTapeCell.markOrigin, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.markWorkHead, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hRawCursorTrack :
      ∀ position, (next.tape position).hasMarker M .rawCursor = false := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using
        (hRawCursorWritten.trans (hRawCursorAbsent cfg.head))
    · rw [hTapeOther position hPosition]
      exact hRawCursorAbsent position
  have hPrefixEndWritten :
      writtenCell.hasMarker M .prefixEnd =
        original.hasMarker M .prefixEnd := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
      VerifierTapeCell.markOrigin, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.markWorkHead, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hPrefixCursorTrack :
      ∀ position,
        (next.tape position).hasMarker M .prefixCursor =
          (cfg.tape position).hasMarker M .prefixCursor := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, original] using hPrefixCursorWritten
    · rw [hTapeOther position hPosition]
  have hPrefixEndTrack :
      ∀ position,
        (next.tape position).hasMarker M .prefixEnd =
          (cfg.tape position).hasMarker M .prefixEnd := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, original] using hPrefixEndWritten
    · rw [hTapeOther position hPosition]
  refine ⟨next, ?_, rfl, rfl, hTapeOther,
    hUnique .origin hOriginAtHead hOriginAbsent,
    hUnique .dataCursor hDataCursorAtHead hDataCursorAbsent,
    hUnique .workHead hWorkHeadAtHead hWorkHeadAbsent,
    hRawAtHead, hWorkValueTrack,
    hPrefixCursorTrack, hPrefixEndTrack, hRawCursorTrack⟩
  simp [VerifierConfiguration.step, NTM.verifierControlProgram,
    hPhase, next, writtenCell, original, moveHead]

/--
The witness-initialization microstep transfers the unique data cursor to a
raw witness cursor at the same cell. The old data cursor disappears globally,
the new raw cursor is unique, and the origin/work-head tracks are unchanged.
-/
theorem VerifierConfiguration.step_seekDataCursorForWitness
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .seekDataCursorForWitness)
    (hDataCursor :
      (cfg.tape cfg.head).hasMarker M .dataCursor = true)
    (hDataCursorUnique :
      ∀ position, (cfg.tape position).hasMarker M .dataCursor = true →
        position = cfg.head)
    (hRawCursorAbsent :
      ∀ position, (cfg.tape position).hasMarker M .rawCursor = false) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .readCertificateBlock ∧
      next.head = cfg.head ∧
      next.uniqueMarkerAt M .rawCursor cfg.head ∧
      (∀ position, (next.tape position).hasMarker M .dataCursor = false) ∧
      (∀ position,
        (next.tape position).hasMarker M .origin =
          (cfg.tape position).hasMarker M .origin) ∧
      (∀ position,
        (next.tape position).hasMarker M .workHead =
          (cfg.tape position).hasMarker M .workHead) ∧
      (∀ position,
        (next.tape position).rawValue = (cfg.tape position).rawValue) ∧
      (∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M) := by
  let original := cfg.tape cfg.head
  let writtenCell := original.updateCell M (fun current =>
    (current.markDataCursor false).markRawCursor true)
  let next : VerifierConfiguration q g :=
    { control := { cfg.control with phase := .readCertificateBlock }
      head := cfg.head
      tape := fun position =>
        if position = cfg.head then writtenCell else cfg.tape position }
  have hDataCursorAtHead : writtenCell.hasMarker M .dataCursor = false := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.markRawCursor, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hRawCursorAtHead : writtenCell.hasMarker M .rawCursor = true := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.markRawCursor, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hOriginAtHead :
      writtenCell.hasMarker M .origin = original.hasMarker M .origin := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.markRawCursor, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hWorkHeadAtHead :
      writtenCell.hasMarker M .workHead = original.hasMarker M .workHead := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.markRawCursor, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hDataCursorCell :
      (original.toCell M).hasMarker .dataCursor = true := by
    simpa [original, VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using hDataCursor
  have hTapeOther :
      ∀ position, position ≠ cfg.head → next.tape position = cfg.tape position := by
    intro position hPosition
    simp [next, hPosition]
  have hUniqueRaw : next.uniqueMarkerAt M .rawCursor cfg.head := by
    unfold VerifierConfiguration.uniqueMarkerAt VerifierConfiguration.markerAt
    constructor
    · simpa [next] using hRawCursorAtHead
    · intro position hMarker
      by_cases hPosition : position = cfg.head
      · exact hPosition
      · have hTape := hTapeOther position hPosition
        rw [hTape] at hMarker
        rw [hRawCursorAbsent position] at hMarker
        contradiction
  have hDataGone :
      ∀ position, (next.tape position).hasMarker M .dataCursor = false := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hDataCursorAtHead
    · have hTape := hTapeOther position hPosition
      rw [hTape]
      cases hOld : (cfg.tape position).hasMarker M .dataCursor with
      | false => rfl
      | true =>
          exact False.elim (hPosition (hDataCursorUnique position hOld))
  have hOriginPreserved :
      ∀ position,
        (next.tape position).hasMarker M .origin =
          (cfg.tape position).hasMarker M .origin := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hOriginAtHead
    · have hTape := hTapeOther position hPosition
      rw [hTape]
  have hWorkHeadPreserved :
      ∀ position,
        (next.tape position).hasMarker M .workHead =
          (cfg.tape position).hasMarker M .workHead := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hWorkHeadAtHead
    · have hTape := hTapeOther position hPosition
      rw [hTape]
  have hWorkValueAtHead :
      writtenCell.workValue M = original.workValue M :=
    VerifierTapeSymbol.workValue_updateCell_of_work
      M original
      (fun current => (current.markDataCursor false).markRawCursor true)
      (by
        intro cell
        simp [VerifierTapeCell.markDataCursor,
          VerifierTapeCell.markRawCursor, VerifierTapeCell.setMarker])
  have hRawValueAtHead :
      writtenCell.rawValue = original.rawValue := by
    exact VerifierTapeSymbol.rawValue_updateCell_of_raw M original
      (fun current => (current.markDataCursor false).markRawCursor true)
      (by
        intro cell
        simp [VerifierTapeCell.markDataCursor,
          VerifierTapeCell.markRawCursor, VerifierTapeCell.setMarker])
  have hRawValuePreserved :
      ∀ position, (next.tape position).rawValue = (cfg.tape position).rawValue := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, writtenCell, original] using hRawValueAtHead
    · simp [next, hPosition]
  have hWorkValuePreserved :
      ∀ position, (next.tape position).workValue M =
        (cfg.tape position).workValue M := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, writtenCell, original] using hWorkValueAtHead
    · simp [next, hPosition]
  refine ⟨next, ?_, ?_, ?_, hUniqueRaw, hDataGone,
    hOriginPreserved, hWorkHeadPreserved, hRawValuePreserved,
    hWorkValuePreserved⟩
  · simp [VerifierConfiguration.step, NTM.verifierControlProgram,
      hPhase, hDataCursorCell, next, writtenCell, original, moveHead]
  · rfl
  · rfl

/--
The nonterminal copyInput microstep clears the current prefixCursor marker,
moves one cell right, and enters .advancePrefixCursor. Uniqueness of the
old prefix cursor implies that it is absent everywhere after the transition;
all other marker tracks are unchanged.
-/
theorem VerifierConfiguration.step_copyInput_clearPrefixCursor
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .copyInput)
    (hPrefixEnd :
      (cfg.tape cfg.head).hasMarker M .prefixEnd = false)
    (hPrefixCursor :
      (cfg.tape cfg.head).hasMarker M .prefixCursor = true)
    (hPrefixCursorUnique :
      ∀ position, (cfg.tape position).hasMarker M .prefixCursor = true →
        position = cfg.head) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .advancePrefixCursor ∧
      next.head = moveHead cfg.head .right ∧
      (∀ position, position ≠ cfg.head →
        next.tape position = cfg.tape position) ∧
      (∀ position,
        (next.tape position).hasMarker M .prefixCursor = false) ∧
      (∀ marker, marker ≠ .prefixCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M) := by
  let original := cfg.tape cfg.head
  let cleared := original.updateCell M
    (fun current => current.markPrefixCursor false)
  let nextControl := { cfg.control with phase := .advancePrefixCursor }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := moveHead cfg.head .right
      tape := fun position =>
        if position = cfg.head then cleared else cfg.tape position }
  have hPrefixCursorAtHead :
      (original.toCell M).hasMarker .prefixCursor = true := by
    simpa [original, VerifierTapeSymbol.hasMarker,
      VerifierTapeSymbol.toCell] using hPrefixCursor
  have hPrefixEndAtHead :
      (original.toCell M).hasMarker .prefixEnd = false := by
    simpa [original, VerifierTapeSymbol.hasMarker,
      VerifierTapeSymbol.toCell] using hPrefixEnd
  have hClearedAtHead :
      cleared.hasMarker M .prefixCursor = false := by
    simp [cleared, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
      VerifierTapeCell.markPrefixCursor, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hOtherAtHead :
      ∀ marker, marker ≠ .prefixCursor →
        cleared.hasMarker M marker = original.hasMarker M marker := by
    intro marker hMarker
    change
      ((original.toCell M).setMarker .prefixCursor false).hasMarker marker =
        (original.toCell M).hasMarker marker
    simpa [VerifierTapeCell.markPrefixCursor,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using
      (VerifierTapeCell.hasMarker_setMarker_other
        (original.toCell M) .prefixCursor marker false hMarker)
  have hProgram :
      M.verifierControlProgram cfg.control original =
        some (nextControl, cleared, .right) := by
    simp [NTM.verifierControlProgram, hPhase, hPrefixEndAtHead,
      hPrefixCursorAtHead, nextControl, cleared, original]
  have hTapeOther :
      ∀ position, position ≠ cfg.head →
        next.tape position = cfg.tape position := by
    intro position hPosition
    simp [next, hPosition]
  have hPrefixCursorGone :
      ∀ position, (next.tape position).hasMarker M .prefixCursor = false := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hClearedAtHead
    · cases hOld : (cfg.tape position).hasMarker M .prefixCursor with
      | false =>
          simp [next, hPosition, hOld]
      | true =>
          exact False.elim (hPosition (hPrefixCursorUnique position hOld))
  have hOtherPreserved :
      ∀ marker, marker ≠ .prefixCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker := by
    intro marker hMarker position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hOtherAtHead marker hMarker
    · simp [next, hPosition]
  have hWorkAtHead : cleared.workValue M = original.workValue M := by
    simpa [cleared, VerifierTapeCell.markPrefixCursor] using
      (VerifierTapeSymbol.workValue_updateCell_marker
        M original .prefixCursor false)
  have hWorkTrack :
      ∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, original] using hWorkAtHead
    · rw [hTapeOther position hPosition]
  have hProgramAtHead :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, cleared, .right) := by
    simpa [original] using hProgram
  refine ⟨next, ?_, ?_, rfl, hTapeOther, hPrefixCursorGone,
    hOtherPreserved, hWorkTrack⟩
  · simp [VerifierConfiguration.step, hProgramAtHead, next, moveHead]
  · simp [next, nextControl]

/--
The advancePrefixCursor microstep installs a unique prefixCursor marker at
the current cell, moves one cell right, and enters .seekDataCursor. All
other marker tracks remain unchanged.
-/
theorem VerifierConfiguration.step_advancePrefixCursor_setPrefixCursor
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .advancePrefixCursor)
    (hPrefixCursorAbsent :
      ∀ position, (cfg.tape position).hasMarker M .prefixCursor = false) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .seekDataCursor ∧
      next.head = moveHead cfg.head .right ∧
      next.uniqueMarkerAt M .prefixCursor cfg.head ∧
      (∀ position, position ≠ cfg.head →
        next.tape position = cfg.tape position) ∧
      (∀ marker, marker ≠ .prefixCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M) := by
  let original := cfg.tape cfg.head
  let written := original.updateCell M
    (fun current => current.markPrefixCursor true)
  let nextControl := { cfg.control with phase := .seekDataCursor }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := moveHead cfg.head .right
      tape := fun position =>
        if position = cfg.head then written else cfg.tape position }
  have hWrittenAtHead :
      written.hasMarker M .prefixCursor = true := by
    simp [written, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
      VerifierTapeCell.markPrefixCursor, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hOtherAtHead :
      ∀ marker, marker ≠ .prefixCursor →
        written.hasMarker M marker = original.hasMarker M marker := by
    intro marker hMarker
    change
      ((original.toCell M).setMarker .prefixCursor true).hasMarker marker =
        (original.toCell M).hasMarker marker
    simpa [VerifierTapeCell.markPrefixCursor,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using
      (VerifierTapeCell.hasMarker_setMarker_other
        (original.toCell M) .prefixCursor marker true hMarker)
  have hUniquePrefixCursor :
      next.uniqueMarkerAt M .prefixCursor cfg.head := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · simpa [next] using hWrittenAtHead
    · intro position hMarker
      by_cases hPosition : position = cfg.head
      · exact hPosition
      · have hTape : next.tape position = cfg.tape position := by
          simp [next, hPosition]
        rw [hTape] at hMarker
        rw [hPrefixCursorAbsent position] at hMarker
        contradiction
  have hOtherPreserved :
      ∀ marker, marker ≠ .prefixCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker := by
    intro marker hMarker position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hOtherAtHead marker hMarker
    · simp [next, hPosition]
  have hWorkAtHead : written.workValue M = original.workValue M := by
    simpa [written, VerifierTapeCell.markPrefixCursor] using
      (VerifierTapeSymbol.workValue_updateCell_marker
        M original .prefixCursor true)
  have hWorkTrack :
      ∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, original] using hWorkAtHead
    · simp [next, hPosition]
  have hTapeOther :
      ∀ position, position ≠ cfg.head →
        next.tape position = cfg.tape position := by
    intro position hPosition
    simp [next, hPosition]
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, written, .right) := by
    simp [NTM.verifierControlProgram, hPhase, nextControl,
      written, original]
  refine ⟨next, ?_, ?_, rfl, hUniquePrefixCursor, hTapeOther,
    hOtherPreserved, hWorkTrack⟩
  · simp [VerifierConfiguration.step, hProgram, next, moveHead]
  · simp [next, nextControl]

/--
The copyDataBit microstep copies the raw bit under the data cursor to the
work track, preserves the raw input track and every marker except dataCursor,
and advances the control head to the right.
-/
theorem VerifierConfiguration.step_copyDataBit_advanceDataCursor
    (M : NTM q g) (cfg : VerifierConfiguration q g) (bit : Bool)
    (hPhase : cfg.control.phase = .copyDataBit)
    (hRawValue : (cfg.tape cfg.head).rawValue = some bit)
    (hDataCursor :
      (cfg.tape cfg.head).hasMarker M .dataCursor = true)
    (hDataCursorUnique :
      ∀ position, (cfg.tape position).hasMarker M .dataCursor = true →
        position = cfg.head) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .advanceDataCursor ∧
      next.head = moveHead cfg.head .right ∧
      (next.tape cfg.head).rawValue = some bit ∧
      (next.tape cfg.head).workValue M = M.encodeBit bit ∧
      (next.tape cfg.head).hasMarker M .dataCursor = false ∧
      (∀ position, (next.tape position).hasMarker M .dataCursor = false) ∧
      (∀ marker, marker ≠ .dataCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (∀ position, position ≠ cfg.head →
        next.tape position = cfg.tape position) := by
  let original := cfg.tape cfg.head
  let originalCell := original.toCell M
  let copiedCell :=
    (originalCell.copyRawToWork M).markDataCursor false
  let copiedSymbol : VerifierTapeSymbol g := .data copiedCell
  let nextControl := { cfg.control with phase := .advanceDataCursor }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := moveHead cfg.head .right
      tape := fun position =>
        if position = cfg.head then copiedSymbol else cfg.tape position }
  have hRawCell : decodeRawBit originalCell.raw = some bit := by
    cases hOriginal : original with
    | blank =>
        simpa [originalCell, original, hOriginal,
          VerifierTapeSymbol.rawValue, VerifierTapeSymbol.toCell,
          VerifierTapeCell.defaultCell, decodeRawBit_encode] using hRawValue
    | inputZero =>
        simpa [originalCell, original, hOriginal,
          VerifierTapeSymbol.rawValue, VerifierTapeSymbol.toCell,
          VerifierTapeCell.fromRaw, decodeRawBit_encode] using hRawValue
    | inputOne =>
        simpa [originalCell, original, hOriginal,
          VerifierTapeSymbol.rawValue, VerifierTapeSymbol.toCell,
          VerifierTapeCell.fromRaw, decodeRawBit_encode] using hRawValue
    | data cell =>
        simpa [originalCell, original, hOriginal,
          VerifierTapeSymbol.rawValue, VerifierTapeSymbol.toCell] using hRawValue
  have hCopiedRaw : copiedSymbol.rawValue = some bit := by
    simp [copiedSymbol, copiedCell, originalCell,
      VerifierTapeSymbol.rawValue, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.setMarker, VerifierTapeCell.copyRawToWork,
      hRawCell]
  have hCopiedWork : copiedSymbol.workValue M = M.encodeBit bit := by
    simp only [copiedSymbol, copiedCell, VerifierTapeSymbol.workValue,
      VerifierTapeSymbol.toCell, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.setMarker, VerifierTapeCell.copyRawToWork,
      VerifierTapeCell.workSymbol]
    rw [hRawCell]
    simp [decodeWorkSymbol_encode]
  have hDataCursorCleared :
      copiedSymbol.hasMarker M .dataCursor = false := by
    simp [copiedSymbol, copiedCell, VerifierTapeSymbol.hasMarker,
      VerifierTapeSymbol.toCell, VerifierTapeCell.markDataCursor,
      VerifierTapeCell.setMarker, VerifierTapeCell.copyRawToWork,
      VerifierTapeCell.hasMarker]
  have hOtherAtHead :
      ∀ marker, marker ≠ .dataCursor →
        copiedSymbol.hasMarker M marker = original.hasMarker M marker := by
    intro marker hMarker
    change
      ((originalCell.copyRawToWork M).setMarker .dataCursor false).hasMarker
        marker = originalCell.hasMarker marker
    calc
      ((originalCell.copyRawToWork M).setMarker .dataCursor false).hasMarker
          marker =
        (originalCell.copyRawToWork M).hasMarker marker := by
          exact VerifierTapeCell.hasMarker_setMarker_other
            (originalCell.copyRawToWork M) .dataCursor marker false hMarker
      _ = originalCell.hasMarker marker := by
        simp [VerifierTapeCell.copyRawToWork,
          VerifierTapeCell.hasMarker]
  have hProgram :
      M.verifierControlProgram cfg.control original =
        some (nextControl, copiedSymbol, .right) := by
    simp [NTM.verifierControlProgram, hPhase, hRawValue,
      nextControl, copiedSymbol, copiedCell, originalCell,
      VerifierTapeSymbol.updateCell, VerifierTapeCell.copyRawToWork,
      VerifierTapeCell.markDataCursor, VerifierTapeCell.setMarker,
      original]
  have hTapeOther :
      ∀ position, position ≠ cfg.head →
        next.tape position = cfg.tape position := by
    intro position hPosition
    simp [next, hPosition]
  have hDataCursorGone :
      ∀ position, (next.tape position).hasMarker M .dataCursor = false := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hDataCursorCleared
    · cases hOld : (cfg.tape position).hasMarker M .dataCursor with
      | false =>
          simp [next, hPosition, hOld]
      | true =>
          exact False.elim (hPosition (hDataCursorUnique position hOld))
  have hOtherPreserved :
      ∀ marker, marker ≠ .dataCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker := by
    intro marker hMarker position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hOtherAtHead marker hMarker
    · simp [next, hPosition]
  have hProgramAtHead :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, copiedSymbol, .right) := by
    simpa [original] using hProgram
  refine ⟨next, ?_, ?_, rfl, ?_, ?_, ?_, hDataCursorGone,
    hOtherPreserved, hTapeOther⟩
  · simp [VerifierConfiguration.step, hProgramAtHead, next, moveHead]
  · simp [next, nextControl]
  · simpa [next] using hCopiedRaw
  · simpa [next] using hCopiedWork
  · simpa [next] using hDataCursorCleared

/--
The advanceDataCursor microstep installs the unique data cursor on the
current cell, then moves the control head one cell left and enters
.returnToPrefixCursor. Every other marker track is preserved.
-/
theorem VerifierConfiguration.step_advanceDataCursor_restoreDataCursor
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .advanceDataCursor)
    (hDataCursorAbsent :
      ∀ position, (cfg.tape position).hasMarker M .dataCursor = false) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .returnToPrefixCursor ∧
      next.head = moveHead cfg.head .left ∧
      next.uniqueMarkerAt M .dataCursor cfg.head ∧
      (∀ position, position ≠ cfg.head →
        next.tape position = cfg.tape position) ∧
      (∀ marker, marker ≠ .dataCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (next.tape cfg.head).rawValue = (cfg.tape cfg.head).rawValue ∧
      (next.tape cfg.head).workValue M = (cfg.tape cfg.head).workValue M := by
  let original := cfg.tape cfg.head
  let writtenCell := original.updateCell M
    (fun current => current.markDataCursor true)
  let nextControl := { cfg.control with phase := .returnToPrefixCursor }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := moveHead cfg.head .left
      tape := fun position =>
        if position = cfg.head then writtenCell else cfg.tape position }
  have hWrittenAtHead :
      writtenCell.hasMarker M .dataCursor = true := by
    simp [writtenCell, VerifierTapeSymbol.updateCell,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
      VerifierTapeCell.markDataCursor, VerifierTapeCell.setMarker,
      VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hOtherAtHead :
      ∀ marker, marker ≠ .dataCursor →
        writtenCell.hasMarker M marker = original.hasMarker M marker := by
    intro marker hMarker
    change
      ((original.toCell M).setMarker .dataCursor true).hasMarker marker =
        (original.toCell M).hasMarker marker
    simpa [VerifierTapeCell.markDataCursor,
      VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using
      (VerifierTapeCell.hasMarker_setMarker_other
        (original.toCell M) .dataCursor marker true hMarker)
  have hUniqueDataCursor :
      next.uniqueMarkerAt M .dataCursor cfg.head := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · simpa [next] using hWrittenAtHead
    · intro position hMarker
      by_cases hPosition : position = cfg.head
      · exact hPosition
      · have hTape : next.tape position = cfg.tape position := by
          simp [next, hPosition]
        rw [hTape] at hMarker
        rw [hDataCursorAbsent position] at hMarker
        contradiction
  have hOtherPreserved :
      ∀ marker, marker ≠ .dataCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker := by
    intro marker hMarker position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hOtherAtHead marker hMarker
    · simp [next, hPosition]
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, writtenCell, .left) := by
    simp [NTM.verifierControlProgram, hPhase, nextControl,
      writtenCell, original]
  have hProgramAtHead :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, writtenCell, .left) := by
    simpa [original] using hProgram
  have hTapeOther :
      ∀ position, position ≠ cfg.head →
        next.tape position = cfg.tape position := by
    intro position hPosition
    simp [next, hPosition]
  have hRawWrittenAtHead : writtenCell.rawValue = original.rawValue := by
    change
      (original.updateCell M
        (fun current => current.markDataCursor true)).rawValue =
        original.rawValue
    apply VerifierTapeSymbol.rawValue_updateCell_of_raw
    intro cell
    simp [VerifierTapeCell.markDataCursor, VerifierTapeCell.setMarker]
  have hRawAtHead :
      (next.tape cfg.head).rawValue = (cfg.tape cfg.head).rawValue := by
    simpa [next, original, writtenCell] using hRawWrittenAtHead
  have hWorkWrittenAtHead : writtenCell.workValue M = original.workValue M := by
    change
      (original.updateCell M
        (fun current => current.markDataCursor true)).workValue M =
        original.workValue M
    apply VerifierTapeSymbol.workValue_updateCell_of_work
    intro cell
    simp [VerifierTapeCell.markDataCursor, VerifierTapeCell.setMarker]
  have hWorkAtHead :
      (next.tape cfg.head).workValue M = (cfg.tape cfg.head).workValue M := by
    have hCellAtHead : next.tape cfg.head = writtenCell := by
      simp [next]
    rw [hCellAtHead]
    exact hWorkWrittenAtHead
  refine ⟨next, ?_, ?_, rfl, hUniqueDataCursor, hTapeOther,
    hOtherPreserved, hRawAtHead, hWorkAtHead⟩
  · simp [VerifierConfiguration.step, hProgramAtHead, next, moveHead]
  · simp [next, nextControl]

/--
Reading one witness bit clears the physical raw-cursor marker and moves the
control head one cell right. The next phase records that the raw cursor is
pending at the new head; every other marker remains at its old tape position.
-/
theorem VerifierConfiguration.step_readCertificateBlock_clearRawCursor
    (M : NTM q g) (cfg : VerifierConfiguration q g) (bit : Bool)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hRawValue : (cfg.tape cfg.head).rawValue = some bit)
    (hRawCursorUnique :
      ∀ position, (cfg.tape position).hasMarker M .rawCursor = true →
        position = cfg.head)
    (consumedControl : VerifierControlState q g)
    (hConsume : cfg.control.consumeBlockBit bit = some consumedControl) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .setRawCursorAfterRead ∧
      next.control.blockOffset = consumedControl.blockOffset ∧
      next.control.blockBuffer = consumedControl.blockBuffer ∧
      next.control.simulatedState = consumedControl.simulatedState ∧
      next.control.workHeadNegative = consumedControl.workHeadNegative ∧
      next.head = moveHead cfg.head .right ∧
      (∀ position,
        (next.tape position).hasMarker M .rawCursor = false) ∧
      (∀ marker, marker ≠ .rawCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (∀ position,
        (next.tape position).rawValue = (cfg.tape position).rawValue) ∧
      (∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M) := by
  let original := cfg.tape cfg.head
  let cleared := original.updateCell M
    (fun current => current.markRawCursor false)
  let nextControl :=
    { consumedControl with phase := VerifierPhase.setRawCursorAfterRead }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := moveHead cfg.head .right
      tape := fun position =>
        if position = cfg.head then cleared else cfg.tape position }
  have hClearedRaw :
      cleared.hasMarker M .rawCursor = false := by
    change ((original.toCell M).setMarker .rawCursor false).hasMarker
      .rawCursor = false
    simpa [VerifierTapeCell.markRawCursor] using
      (VerifierTapeCell.hasMarker_setMarker_same
        (original.toCell M) .rawCursor false)
  have hOtherAtHead :
      ∀ marker, marker ≠ .rawCursor →
        cleared.hasMarker M marker = original.hasMarker M marker := by
    intro marker hMarker
    change ((original.toCell M).setMarker .rawCursor false).hasMarker
      marker = (original.toCell M).hasMarker marker
    simpa [VerifierTapeCell.markRawCursor] using
      (VerifierTapeCell.hasMarker_setMarker_other
        (original.toCell M) .rawCursor marker false hMarker)
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, cleared, .right) := by
    simp [NTM.verifierControlProgram, hPhase, hRawValue, hConsume,
      nextControl, cleared, original]
  have hRawAbsent :
      ∀ position, (next.tape position).hasMarker M .rawCursor = false := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hClearedRaw
    · cases hOld : (cfg.tape position).hasMarker M .rawCursor with
      | false =>
          simp [next, hPosition, hOld]
      | true =>
          exact False.elim (hPosition (hRawCursorUnique position hOld))
  have hOtherPreserved :
      ∀ marker, marker ≠ .rawCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker := by
    intro marker hMarker position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hOtherAtHead marker hMarker
    · simp [next, hPosition]
  have hClearedRawValue : cleared.rawValue = original.rawValue := by
    exact VerifierTapeSymbol.rawValue_updateCell_of_raw M original
      (fun current => current.markRawCursor false) (by
        intro cell
        simp [VerifierTapeCell.markRawCursor, VerifierTapeCell.setMarker])
  have hWorkValueAtHead :
      cleared.workValue M = original.workValue M :=
    VerifierTapeSymbol.workValue_updateCell_marker
      M original .rawCursor false
  have hWorkValueTrack :
      ∀ position, (next.tape position).workValue M =
        (cfg.tape position).workValue M := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, original] using hWorkValueAtHead
    · simp [next, hPosition]
  have hRawValueTrack :
      ∀ position, (next.tape position).rawValue = (cfg.tape position).rawValue := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, original] using hClearedRawValue
    · simp [next, hPosition]
  refine ⟨next, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    hRawAbsent, hOtherPreserved, hRawValueTrack,
    hWorkValueTrack⟩
  simp [VerifierConfiguration.step, hProgram, next, moveHead]

/--
The setRawCursorAfterRead microstep restores the pending raw cursor at the
current control-head cell. If that marker was absent globally, it becomes
unique; all other marker bits are preserved at every tape position.
-/
theorem VerifierConfiguration.step_restoreRawCursorAfterRead
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .setRawCursorAfterRead)
    (hRawCursorAbsent :
      ∀ position, (cfg.tape position).hasMarker M .rawCursor = false) :
    ∃ next,
      cfg.step M = some next ∧
      next.head = cfg.head ∧
      next.control.phase =
        (if cfg.control.blockOffset.val = NTMActionBitBlock.width q g then
          VerifierPhase.seekOrigin else VerifierPhase.readCertificateBlock) ∧
      next.control.blockOffset = cfg.control.blockOffset ∧
      next.control.blockBuffer = cfg.control.blockBuffer ∧
      next.control.simulatedState = cfg.control.simulatedState ∧
      next.control.workHeadNegative = cfg.control.workHeadNegative ∧
      next.uniqueMarkerAt M .rawCursor cfg.head ∧
      (∀ marker, marker ≠ .rawCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (∀ position,
        (next.tape position).rawValue = (cfg.tape position).rawValue) ∧
      (∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M) := by
  let original := cfg.tape cfg.head
  let writtenCell := original.updateCell M
    (fun current => current.markRawCursor true)
  let nextPhase :=
    if cfg.control.blockOffset.val = NTMActionBitBlock.width q g then
      VerifierPhase.seekOrigin else VerifierPhase.readCertificateBlock
  let nextControl := { cfg.control with phase := nextPhase }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := cfg.head
      tape := fun position =>
        if position = cfg.head then writtenCell else cfg.tape position }
  have hWrittenRaw :
      writtenCell.hasMarker M .rawCursor = true := by
    change ((original.toCell M).setMarker .rawCursor true).hasMarker
      .rawCursor = true
    simpa [VerifierTapeCell.markRawCursor] using
      (VerifierTapeCell.hasMarker_setMarker_same
        (original.toCell M) .rawCursor true)
  have hOtherAtHead :
      ∀ marker, marker ≠ .rawCursor →
        writtenCell.hasMarker M marker = original.hasMarker M marker := by
    intro marker hMarker
    change ((original.toCell M).setMarker .rawCursor true).hasMarker
      marker = (original.toCell M).hasMarker marker
    simpa [VerifierTapeCell.markRawCursor] using
      (VerifierTapeCell.hasMarker_setMarker_other
        (original.toCell M) .rawCursor marker true hMarker)
  have hUniqueRaw : next.uniqueMarkerAt M .rawCursor cfg.head := by
    unfold VerifierConfiguration.uniqueMarkerAt VerifierConfiguration.markerAt
    constructor
    · simpa [next] using hWrittenRaw
    · intro position hMarker
      by_cases hPosition : position = cfg.head
      · exact hPosition
      · have hTape : next.tape position = cfg.tape position := by
          simp [next, hPosition]
        rw [hTape] at hMarker
        rw [hRawCursorAbsent position] at hMarker
        contradiction
  have hOtherPreserved :
      ∀ marker, marker ≠ .rawCursor → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker := by
    intro marker hMarker position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hOtherAtHead marker hMarker
    · simp [next, hPosition]
  have hWrittenRawValue : writtenCell.rawValue = original.rawValue := by
    exact VerifierTapeSymbol.rawValue_updateCell_of_raw M original
      (fun current => current.markRawCursor true) (by
        intro cell
        simp [VerifierTapeCell.markRawCursor, VerifierTapeCell.setMarker])
  have hWorkValueAtHead :
      writtenCell.workValue M = original.workValue M :=
    VerifierTapeSymbol.workValue_updateCell_marker
      M original .rawCursor true
  have hWorkValueTrack :
      ∀ position, (next.tape position).workValue M =
        (cfg.tape position).workValue M := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, original] using hWorkValueAtHead
    · simp [next, hPosition]
  have hRawValueTrack :
      ∀ position, (next.tape position).rawValue = (cfg.tape position).rawValue := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next, original] using hWrittenRawValue
    · simp [next, hPosition]
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, writtenCell, .stay) := by
    simp [NTM.verifierControlProgram, hPhase, nextPhase,
      nextControl, writtenCell, original]
  refine ⟨next, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    hUniqueRaw, hOtherPreserved, hRawValueTrack,
    hWorkValueTrack⟩
  simp [VerifierConfiguration.step, hProgram, next, moveHead]

/--
The advanceWorkHead phase restores the simulated NTM work-head marker at
the target cell. Under global absence of that marker, the new marker is
unique; every other marker remains unchanged, and the side bit is reset
exactly when the target cell carries the origin marker.
-/
theorem VerifierConfiguration.step_advanceWorkHead_restoreWorkHead
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .advanceWorkHead)
    (hWorkHeadAbsent :
      ∀ position, (cfg.tape position).hasMarker M .workHead = false) :
    ∃ next,
      cfg.step M = some next ∧
      next.head = cfg.head ∧
      next.control.phase = .returnToWitnessCursor ∧
      next.control.workHeadNegative =
        (if ((cfg.tape cfg.head).toCell M).hasMarker .origin then
          false else cfg.control.workHeadNegative) ∧
      next.uniqueMarkerAt M .workHead cfg.head ∧
      (∀ marker, marker ≠ .workHead → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      next.control.simulatedState = cfg.control.simulatedState ∧
      (∀ position,
        (next.tape position).workValue M =
          (cfg.tape position).workValue M) ∧
      next.control.blockOffset = cfg.control.blockOffset ∧
      next.control.blockBuffer = cfg.control.blockBuffer := by
  let original := cfg.tape cfg.head
  let cell := original.toCell M
  let writtenCell := cell.markWorkHead true
  let writtenSymbol : VerifierTapeSymbol g := .data writtenCell
  let negative :=
    if cell.hasMarker .origin then false
    else cfg.control.workHeadNegative
  let nextControl :=
    { cfg.control with
      phase := .returnToWitnessCursor
      workHeadNegative := negative }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := cfg.head
      tape := fun position =>
        if position = cfg.head then writtenSymbol else cfg.tape position }
  have hWrittenWorkHead :
      writtenSymbol.hasMarker M .workHead = true := by
    change (cell.setMarker .workHead true).hasMarker .workHead = true
    simpa [VerifierTapeCell.markWorkHead] using
      (VerifierTapeCell.hasMarker_setMarker_same cell .workHead true)
  have hOtherAtHead :
      ∀ marker, marker ≠ .workHead →
        writtenSymbol.hasMarker M marker = original.hasMarker M marker := by
    intro marker hMarker
    change (cell.setMarker .workHead true).hasMarker marker =
      cell.hasMarker marker
    have hOther :=
      VerifierTapeCell.hasMarker_setMarker_other
        cell .workHead marker true hMarker
    simpa [VerifierTapeCell.markWorkHead, cell, VerifierTapeSymbol.hasMarker] using hOther
  have hUniqueWorkHead : next.uniqueMarkerAt M .workHead cfg.head := by
    unfold VerifierConfiguration.uniqueMarkerAt VerifierConfiguration.markerAt
    constructor
    · simpa [next] using hWrittenWorkHead
    · intro position hMarker
      by_cases hPosition : position = cfg.head
      · exact hPosition
      · have hTape : next.tape position = cfg.tape position := by
          simp [next, hPosition]
        rw [hTape] at hMarker
        rw [hWorkHeadAbsent position] at hMarker
        contradiction
  have hOtherPreserved :
      ∀ marker, marker ≠ .workHead → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker := by
    intro marker hMarker position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hOtherAtHead marker hMarker
    · simp [next, hPosition]
  have hProgram :
      M.verifierControlProgram cfg.control original =
        some (nextControl, writtenSymbol, .stay) := by
    simp [NTM.verifierControlProgram, hPhase, cell, writtenCell,
      writtenSymbol, negative, nextControl, original]
  have hWorkPreserved :
      ∀ position, (next.tape position).workValue M =
        (cfg.tape position).workValue M := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      have hWritten : next.tape cfg.head = writtenSymbol := by simp [next]
      rw [hWritten]
      rfl
    · simp [next, hPosition]
  refine ⟨next, ?_, rfl, rfl, ?_, hUniqueWorkHead, hOtherPreserved,
    rfl, hWorkPreserved, rfl, rfl⟩
  · have hProgramAtHead :
        M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
          some (nextControl, writtenSymbol, .stay) := by
      simpa [original] using hProgram
    simp [VerifierConfiguration.step, hProgramAtHead, next, moveHead]
  · rfl

/--
A valid decoded NTM action clears the old work-head marker, updates the
simulated work symbol, advances the physical head by the selected move, and
leaves the work-head marker pending for the following advanceWorkHead phase.
The work-head side bit is updated only when the old head cell is the origin.
-/
theorem VerifierConfiguration.step_checkCertificateAction_clearWorkHead
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (action : NTMAction q g)
    (hPhase : cfg.control.phase = .checkCertificateAction)
    (hDecoded :
      decodeNTMActionBitBlock q g cfg.control.bufferedBlock =
        some (some action))
    (hNotAccepting :
      cfg.control.simulatedState ≠ M.acceptingState)
    (hNotRejecting :
      cfg.control.simulatedState ≠ M.rejectingState)
    (hActionValid :
      action ∈ M.transition cfg.control.simulatedState
        ((cfg.tape cfg.head).workValue M))
    (hWorkHeadAtHead :
      (cfg.tape cfg.head).hasMarker M .workHead = true)
    (hWorkHeadUnique :
      ∀ position, (cfg.tape position).hasMarker M .workHead = true →
        position = cfg.head) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .advanceWorkHead ∧
      next.control.simulatedState = action.1 ∧
      next.control.blockOffset.val = 0 ∧
      (∀ bit, next.control.blockBuffer bit = false) ∧
      next.head = moveHead cfg.head action.2.2 ∧
      next.control.workHeadNegative =
        (if ((cfg.tape cfg.head).toCell M).hasMarker .origin then
          decide (action.2.2 = .left)
        else cfg.control.workHeadNegative) ∧
      (∀ position,
        (next.tape position).hasMarker M .workHead = false) ∧
      (∀ marker, marker ≠ .workHead → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (next.tape cfg.head).workValue M = action.2.1 := by
  let original := cfg.tape cfg.head
  let cell := original.toCell M
  let updatedCell : VerifierTapeCell g :=
    { cell with work := encodeWorkSymbol (some action.2.1) }
  let writtenCell := updatedCell.markWorkHead false
  let writtenSymbol : VerifierTapeSymbol g := .data writtenCell
  let negative :=
    if cell.hasMarker .origin then
      decide (action.2.2 = .left)
    else
      cfg.control.workHeadNegative
  let reset := cfg.control.resetBlock
  let nextControl :=
    { reset with
      phase := .advanceWorkHead
      simulatedState := action.1
      workHeadNegative := negative }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := moveHead cfg.head action.2.2
      tape := fun position =>
        if position = cfg.head then writtenSymbol else cfg.tape position }
  have hClearedWorkHead :
      writtenSymbol.hasMarker M .workHead = false := by
    change writtenCell.hasMarker .workHead = false
    simp [writtenCell, VerifierTapeCell.markWorkHead,
      VerifierTapeCell.setMarker, VerifierTapeCell.hasMarker]
  have hOtherAtHead :
      ∀ marker, marker ≠ .workHead →
        writtenSymbol.hasMarker M marker = original.hasMarker M marker := by
    intro marker hMarker
    change writtenCell.hasMarker marker = cell.hasMarker marker
    have hClear :=
      VerifierTapeCell.hasMarker_setMarker_other
        updatedCell .workHead marker false hMarker
    change (updatedCell.markWorkHead false).hasMarker marker =
      cell.hasMarker marker
    calc
      (updatedCell.markWorkHead false).hasMarker marker =
          updatedCell.hasMarker marker := hClear
      _ = cell.hasMarker marker := rfl
  have hProgram :
      M.verifierControlProgram cfg.control original =
        some (nextControl, writtenSymbol, action.2.2) := by
    simp [NTM.verifierControlProgram, hPhase, hDecoded,
      hNotAccepting, hNotRejecting, hActionValid,
      original, cell, updatedCell, writtenCell, writtenSymbol,
      negative, reset, nextControl]
  have hProgramAtHead :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, writtenSymbol, action.2.2) := by
    simpa [original] using hProgram
  have hWorkHeadAbsent :
      ∀ position, (next.tape position).hasMarker M .workHead = false := by
    intro position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hClearedWorkHead
    · cases hOld : (cfg.tape position).hasMarker M .workHead with
      | false =>
          simp [next, hPosition, hOld]
      | true =>
          exact False.elim (hPosition (hWorkHeadUnique position hOld))
  have hOtherPreserved :
      ∀ marker, marker ≠ .workHead → ∀ position,
        (next.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker := by
    intro marker hMarker position
    by_cases hPosition : position = cfg.head
    · subst position
      simpa [next] using hOtherAtHead marker hMarker
    · simp [next, hPosition]
  have hWorkWritten : (next.tape cfg.head).workValue M = action.2.1 := by
    have hWritten : next.tape cfg.head = writtenSymbol := by simp [next]
    rw [hWritten]
    change writtenCell.workSymbol M.blankSymbol = action.2.1
    simp [writtenCell, updatedCell, VerifierTapeCell.markWorkHead,
      VerifierTapeCell.setMarker, VerifierTapeCell.workSymbol]
  refine ⟨next, ?_, rfl, rfl, rfl, ?_, rfl, ?_, hWorkHeadAbsent,
    hOtherPreserved, hWorkWritten⟩
  · simp [VerifierConfiguration.step, hProgramAtHead, next, moveHead]
  · intro bit
    rfl
  · change negative =
      (if cell.hasMarker .origin then
        decide (action.2.2 = .left)
      else cfg.control.workHeadNegative)
    rfl

/-- A tape-preserving control phase emits the scanned symbol unchanged. -/
theorem NTM.verifierControlProgram_tape_preserving
    (M : NTM q g) (control : VerifierControlState q g)
    (symbol : VerifierTapeSymbol g)
    (hPhase : VerifierTapePreservingPhase control.phase) :
    ∃ nextControl movement,
      M.verifierControlProgram control symbol =
        some (nextControl, symbol, movement) := by
  rcases hPhase with hPhase | hPhase
  · by_cases hMarker : (symbol.toCell M).hasMarker .prefixCursor = true
    · exact ⟨{ control with phase := .locateDelimiter }, .stay, by
        simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
          hPhase, hMarker]⟩
    · exact ⟨control, .left, by
        simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
          hPhase, hMarker]⟩
  · rcases hPhase with hPhase | hPhase
    · by_cases hMarker : (symbol.toCell M).hasMarker .prefixCursor = true
      · exact ⟨{ control with phase := .copyInput }, .stay, by
          simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
            hPhase, hMarker]⟩
      · exact ⟨control, .left, by
          simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
            hPhase, hMarker]⟩
    · rcases hPhase with hPhase | hPhase
      · by_cases hMarker : (symbol.toCell M).hasMarker .dataCursor = true
        · exact ⟨{ control with phase := .copyDataBit }, .stay, by
            simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
              hPhase, hMarker]⟩
        · exact ⟨control, .right, by
            simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
              hPhase, hMarker]⟩
      · rcases hPhase with hPhase | hPhase
        · by_cases hMarker : (symbol.toCell M).hasMarker .origin = true
          · exact ⟨{ control with phase := .seekWorkHead }, .stay, by
              simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
                hPhase, hMarker]⟩
          · exact ⟨control, .left, by
              simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
                hPhase, hMarker]⟩
        · rcases hPhase with hPhase | hPhase
          · by_cases hMarker : (symbol.toCell M).hasMarker .workHead = true
            · exact ⟨{ control with phase := .checkCertificateAction }, .stay, by
                simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
                  hPhase, hMarker]⟩
            · by_cases hNegative : control.workHeadNegative = true
              · exact ⟨control, .left, by
                  simp [NTM.verifierControlProgram,
                    hPhase, hMarker, hNegative]⟩
              · exact ⟨control, .right, by
                  simp [NTM.verifierControlProgram,
                    hPhase, hMarker, hNegative]⟩
          · by_cases hMarker : (symbol.toCell M).hasMarker .rawCursor = true
            · exact ⟨{ control with phase := .readCertificateBlock }, .stay, by
                simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
                  hPhase, hMarker]⟩
            · exact ⟨control, .right, by
                simp [NTM.verifierControlProgram, VerifierTapeSymbol.hasMarker,
                  hPhase, hMarker]⟩

/--
During a tape-preserving phase, one structured transition changes only the
control head and phase; every tape cell remains exactly unchanged.
-/
theorem VerifierConfiguration.step_preserves_tape_of_phase
    (M : NTM q g) (cfg next : VerifierConfiguration q g)
    (hPhase : VerifierTapePreservingPhase cfg.control.phase)
    (hStep : cfg.step M = some next) :
    ∀ position, next.tape position = cfg.tape position := by
  obtain ⟨nextControl, movement, hProgram⟩ :=
    M.verifierControlProgram_tape_preserving
      cfg.control (cfg.tape cfg.head) hPhase
  simp only [VerifierConfiguration.step, hProgram] at hStep
  cases hStep
  intro position
  by_cases hPosition : position = cfg.head
  · subst position
    simp
  · simp [hPosition]

/--
The unique origin, raw-cursor, and work-head positions are preserved by
all tape-preserving scan phases. Their strict ordering is preserved too.
-/
def VerifierCoreMarkerLayout.preserved_by_tape_eq
    (M : NTM q g) {before after : VerifierConfiguration q g}
    (layout : VerifierCoreMarkerLayout M before)
    (hTape : ∀ position, after.tape position = before.tape position) :
    VerifierCoreMarkerLayout M after := by
  refine {
    originPosition := layout.originPosition
    rawCursorPosition := layout.rawCursorPosition
    workHeadPosition := layout.workHeadPosition
    originAt := ?_
    originUnique := ?_
    rawCursorAt := ?_
    rawCursorUnique := ?_
    workHeadAt := ?_
    workHeadUnique := ?_
    cursorRightOfWorkHead := layout.cursorRightOfWorkHead
  }
  · simpa [hTape] using layout.originAt
  · intro position hMarker
    apply layout.originUnique position
    simpa [hTape] using hMarker
  · simpa [hTape] using layout.rawCursorAt
  · intro position hMarker
    apply layout.rawCursorUnique position
    simpa [hTape] using hMarker
  · simpa [hTape] using layout.workHeadAt
  · intro position hMarker
    apply layout.workHeadUnique position
    simpa [hTape] using hMarker

/-- Marker layout is stable across a successful marker-scan transition. -/
def VerifierCoreMarkerLayout.preserved_by_scan_step
    (M : NTM q g) {before after : VerifierConfiguration q g}
    (layout : VerifierCoreMarkerLayout M before)
    (hPhase : VerifierTapePreservingPhase before.control.phase)
    (hStep : before.step M = some after) :
    VerifierCoreMarkerLayout M after := by
  apply layout.preserved_by_tape_eq M
  exact before.step_preserves_tape_of_phase M after hPhase hStep

/-- Decode a compiled one-tape DTM configuration into its structured tracks. -/
noncomputable def decodeVerifierConfiguration (M : NTM q g)
    (cfg : Configuration
      (VerifierControlState.count q g) (VerifierTapeAlphabetSize g)) :
    VerifierConfiguration q g :=
  { control := decodeVerifierControlState cfg.state
    head := cfg.head
    tape := fun position =>
      decodeVerifierTapeSymbol g (cfg.tape position) }

/-- Extensionality for structured verifier configurations. -/
theorem VerifierConfiguration.ext
    {first second : VerifierConfiguration q g}
    (hControl : first.control = second.control)
    (hHead : first.head = second.head)
    (hTape : ∀ position, first.tape position = second.tape position) :
    first = second := by
  cases first with
  | mk firstControl firstHead firstTape =>
    cases second with
    | mk secondControl secondHead secondTape =>
      simp only [VerifierConfiguration.mk.injEq]
      exact ⟨hControl, hHead, funext hTape⟩

/--
At prefixEnd, .copyInput terminates the instance-copy phase and advances
to the first witness cell, leaving the tape untouched.
-/
theorem VerifierConfiguration.step_copyInput_reaches_seekDataCursorForWitness
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .copyInput)
    (hPrefixEnd :
      (cfg.tape cfg.head).hasMarker M .prefixEnd = true) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .seekDataCursorForWitness ∧
      next.head = moveHead cfg.head .right ∧
      (∀ position, next.tape position = cfg.tape position) := by
  let nextControl := { cfg.control with phase := .seekDataCursorForWitness }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := moveHead cfg.head .right
      tape := cfg.tape }
  have hPrefixEndAtHead :
      ((cfg.tape cfg.head).toCell M).hasMarker .prefixEnd = true := by
    simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using
      hPrefixEnd
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, cfg.tape cfg.head, .right) := by
    simp [NTM.verifierControlProgram, hPhase, hPrefixEndAtHead, nextControl]
  refine ⟨next, ?_, ?_, rfl, ?_⟩
  · simp only [VerifierConfiguration.step, hProgram]
    apply congrArg some
    apply VerifierConfiguration.ext
    · rfl
    · rfl
    · intro position
      by_cases hPosition : position = cfg.head
      · subst position
        simp [next]
      · simp [next, hPosition]
  · simp [next, nextControl]
  · intro position
    rfl

/-- Structured view of the machine's initial raw binary input tape. -/
def VerifierConfiguration.initial (M : NTM q g) (input : Input) :
    VerifierConfiguration q g :=
  { control := VerifierControlState.initial M
    head := 0
    tape := fun position =>
      if 0 ≤ position then
        match input[position.toNat]? with
        | none => .blank
        | some false => .inputZero
        | some true => .inputOne
      else
        .blank }

/--
The origin, data, work-head, and raw-witness cursors are absent before the
verifier creates its initial layout. The raw cursor remains absent until the
input-prefix copy has finished and the witness scan reaches dataCursor.
-/
def VerifierConfiguration.coreMarkersAbsent (M : NTM q g)
    (cfg : VerifierConfiguration q g) : Prop :=
  (∀ position, (cfg.tape position).hasMarker M .origin = false) ∧
  (∀ position, (cfg.tape position).hasMarker M .dataCursor = false) ∧
  (∀ position, (cfg.tape position).hasMarker M .workHead = false) ∧
  (∀ position, (cfg.tape position).hasMarker M .rawCursor = false)

/-- The raw input configuration starts with every core marker absent. -/
theorem VerifierConfiguration.initial_coreMarkersAbsent
    (M : NTM q g) (input : Input) :
    (VerifierConfiguration.initial M input).coreMarkersAbsent M := by
  constructor
  · intro position
    by_cases hPosition : 0 ≤ position
    · cases hInput : input[position.toNat]? with
      | none =>
          simp [VerifierConfiguration.initial, hPosition, hInput,
            VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
            VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
      | some bit =>
          cases bit <;>
            simp [VerifierConfiguration.initial, hPosition, hInput,
              VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
              VerifierTapeCell.fromRaw, VerifierTapeCell.hasMarker]
    · simp [VerifierConfiguration.initial, hPosition,
        VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
        VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
  constructor
  · intro position
    by_cases hPosition : 0 ≤ position
    · cases hInput : input[position.toNat]? with
      | none =>
          simp [VerifierConfiguration.initial, hPosition, hInput,
            VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
            VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
      | some bit =>
          cases bit <;>
            simp [VerifierConfiguration.initial, hPosition, hInput,
              VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
              VerifierTapeCell.fromRaw, VerifierTapeCell.hasMarker]
    · simp [VerifierConfiguration.initial, hPosition,
        VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
        VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
  constructor
  · intro position
    by_cases hPosition : 0 ≤ position
    · cases hInput : input[position.toNat]? with
      | none =>
          simp [VerifierConfiguration.initial, hPosition, hInput,
            VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
            VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
      | some bit =>
          cases bit <;>
            simp [VerifierConfiguration.initial, hPosition, hInput,
              VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
              VerifierTapeCell.fromRaw, VerifierTapeCell.hasMarker]
    · simp [VerifierConfiguration.initial, hPosition,
        VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
        VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
  · intro position
    by_cases hPosition : 0 ≤ position
    · cases hInput : input[position.toNat]? with
      | none =>
          simp [VerifierConfiguration.initial, hPosition, hInput,
            VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
            VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
      | some bit =>
          cases bit <;>
            simp [VerifierConfiguration.initial, hPosition, hInput,
              VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
              VerifierTapeCell.fromRaw, VerifierTapeCell.hasMarker]
    · simp [VerifierConfiguration.initial, hPosition,
        VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
        VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]

/-- Phases strictly before the first creation of a core marker. -/
def VerifierPhase.beforeCoreMarkerCreation (phase : VerifierPhase) : Prop :=
  phase = .initializeInput ∨
    phase = .scanInputEnd ∨
    phase = .returnToPrefix ∨
    phase = .locateDelimiter

/-- Phases at or before the first core-marker creation transition. -/
def VerifierPhase.preOrigin (phase : VerifierPhase) : Prop :=
  VerifierPhase.beforeCoreMarkerCreation phase ∨ phase = .setDataOrigin

/--
A prefix-end mark changes no core marker. This is the only marked write
performed before setDataOrigin.
-/
theorem VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd
    (M : NTM q g) (symbol : VerifierTapeSymbol g)
    (marker : VerifierMarker) (hMarker : marker ≠ .prefixEnd) :
    (symbol.updateCell M
      (fun current => current.markPrefixEnd true)).hasMarker M marker =
        symbol.hasMarker M marker := by
  change ((symbol.toCell M).setMarker .prefixEnd true).hasMarker marker =
    (symbol.toCell M).hasMarker marker
  exact VerifierTapeCell.hasMarker_setMarker_other
    (symbol.toCell M) .prefixEnd marker true hMarker

/--
Before the setDataOrigin phase, the finite control program does not create
any core marker. Initialization creates only prefixCursor; delimiter
recognition creates only prefixEnd.
-/
theorem NTM.verifierControlProgram_beforeOrigin_coreMarkersAbsent
    (M : NTM q g) (control : VerifierControlState q g)
    (symbol : VerifierTapeSymbol g)
    (nextControl : VerifierControlState q g)
    (writtenSymbol : VerifierTapeSymbol g) (movement : Move)
    (hPhase : VerifierPhase.beforeCoreMarkerCreation control.phase)
    (hOrigin : symbol.hasMarker M .origin = false)
    (hDataCursor : symbol.hasMarker M .dataCursor = false)
    (hWorkHead : symbol.hasMarker M .workHead = false)
    (hRawCursor : symbol.hasMarker M .rawCursor = false)
    (hProgram :
      M.verifierControlProgram control symbol =
        some (nextControl, writtenSymbol, movement)) :
    writtenSymbol.hasMarker M .origin = false ∧
    writtenSymbol.hasMarker M .dataCursor = false ∧
    writtenSymbol.hasMarker M .workHead = false ∧
    writtenSymbol.hasMarker M .rawCursor = false := by
  rcases hPhase with hPhase | hPhase | hPhase | hPhase
  · cases symbol with
    | blank =>
        simp [NTM.verifierControlProgram, hPhase] at hProgram
        rcases hProgram with ⟨_, rfl, _⟩
        simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
    | inputZero =>
        simp [NTM.verifierControlProgram, hPhase] at hProgram
        rcases hProgram with ⟨_, rfl, _⟩
        simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.fromRaw, VerifierTapeCell.markPrefixCursor,
          VerifierTapeCell.setMarker, VerifierTapeCell.hasMarker,
          VerifierMarker.position]
    | inputOne =>
        simp [NTM.verifierControlProgram, hPhase] at hProgram
        rcases hProgram with ⟨_, rfl, _⟩
        simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.fromRaw, VerifierTapeCell.markPrefixCursor,
          VerifierTapeCell.setMarker, VerifierTapeCell.hasMarker,
          VerifierMarker.position]
    | data cell =>
        simp [NTM.verifierControlProgram, hPhase] at hProgram
        rcases hProgram with ⟨_, rfl, _⟩
        exact ⟨hOrigin, hDataCursor, hWorkHead, hRawCursor⟩
  · cases symbol with
    | blank =>
        simp [NTM.verifierControlProgram, hPhase] at hProgram
        rcases hProgram with ⟨_, rfl, _⟩
        simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
    | inputZero =>
        simp [NTM.verifierControlProgram, hPhase] at hProgram
        rcases hProgram with ⟨_, rfl, _⟩
        simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.fromRaw, VerifierTapeCell.hasMarker]
    | inputOne =>
        simp [NTM.verifierControlProgram, hPhase] at hProgram
        rcases hProgram with ⟨_, rfl, _⟩
        simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.fromRaw, VerifierTapeCell.hasMarker]
    | data cell =>
        simp [NTM.verifierControlProgram, hPhase] at hProgram
        rcases hProgram with ⟨_, rfl, _⟩
        exact ⟨hOrigin, hDataCursor, hWorkHead, hRawCursor⟩
  · by_cases hPrefix :
        (symbol.toCell M).hasMarker .prefixCursor = true
    · simp [NTM.verifierControlProgram, hPhase, hPrefix] at hProgram
      rcases hProgram with ⟨_, rfl, _⟩
      exact ⟨hOrigin, hDataCursor, hWorkHead, hRawCursor⟩
    · simp [NTM.verifierControlProgram, hPhase, hPrefix] at hProgram
      rcases hProgram with ⟨_, rfl, _⟩
      exact ⟨hOrigin, hDataCursor, hWorkHead, hRawCursor⟩
  · cases hRaw : symbol.rawValue with
    | none =>
        simp [NTM.verifierControlProgram, hPhase, hRaw] at hProgram
        rcases hProgram with ⟨_, rfl, _⟩
        exact ⟨hOrigin, hDataCursor, hWorkHead, hRawCursor⟩
    | some bit =>
        cases bit with
        | true =>
            simp [NTM.verifierControlProgram, hPhase, hRaw] at hProgram
            rcases hProgram with ⟨_, rfl, _⟩
            exact ⟨hOrigin, hDataCursor, hWorkHead, hRawCursor⟩
        | false =>
            simp [NTM.verifierControlProgram, hPhase, hRaw] at hProgram
            rcases hProgram with ⟨_, hWritten, _⟩
            constructor
            · rw [← hWritten]
              rw [VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd
                M symbol .origin (by decide)]
              exact hOrigin
            · constructor
              · rw [← hWritten]
                rw [VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd
                  M symbol .dataCursor (by decide)]
                exact hDataCursor
              · constructor
                · rw [← hWritten]
                  rw [VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd
                    M symbol .workHead (by decide)]
                  exact hWorkHead
                · rw [← hWritten]
                  rw [VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd
                    M symbol .rawCursor (by decide)]
                  exact hRawCursor

/--
A successful pre-origin configuration step preserves global absence of
origin, dataCursor, and workHead. Only the scanned cell can change, and the
control program's pre-origin write lemma covers that cell.
-/
theorem VerifierConfiguration.step_preserves_coreMarkersAbsent_beforeOrigin
    (M : NTM q g) (cfg next : VerifierConfiguration q g)
    (hPhase : VerifierPhase.beforeCoreMarkerCreation cfg.control.phase)
    (hAbsent : cfg.coreMarkersAbsent M)
    (hStep : cfg.step M = some next) :
    next.coreMarkersAbsent M := by
  unfold VerifierConfiguration.step at hStep
  cases hProgram : M.verifierControlProgram cfg.control (cfg.tape cfg.head) with
  | none =>
      simp [hProgram] at hStep
  | some action =>
      rcases action with ⟨nextControl, writtenSymbol, movement⟩
      simp only [hProgram] at hStep
      have hStepConfig :
          ({ control := nextControl
             head := moveHead cfg.head movement
             tape := fun position =>
               if position = cfg.head then writtenSymbol else cfg.tape position } :
              VerifierConfiguration q g) = next := by
        exact Option.some.inj hStep
      have hNextTape :
          ∀ position,
            next.tape position =
              (if position = cfg.head then writtenSymbol else cfg.tape position) := by
        intro position
        have h := congrArg
          (fun configuration : VerifierConfiguration q g =>
            configuration.tape position) hStepConfig.symm
        simpa using h
      have hWritten :=
        M.verifierControlProgram_beforeOrigin_coreMarkersAbsent
          cfg.control (cfg.tape cfg.head) nextControl writtenSymbol movement
          hPhase (hAbsent.1 cfg.head) (hAbsent.2.1 cfg.head)
          (hAbsent.2.2.1 cfg.head) (hAbsent.2.2.2 cfg.head) hProgram
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro position
        rw [hNextTape]
        by_cases hPosition : position = cfg.head
        · simp [hPosition, hWritten.1]
        · simp [hPosition, hAbsent.1 position]
      · intro position
        rw [hNextTape]
        by_cases hPosition : position = cfg.head
        · simp [hPosition, hWritten.2.1]
        · simp [hPosition, hAbsent.2.1 position]
      · intro position
        rw [hNextTape]
        by_cases hPosition : position = cfg.head
        · simp [hPosition, hWritten.2.2.1]
        · simp [hPosition, hAbsent.2.2.1 position]
      · intro position
        rw [hNextTape]
        by_cases hPosition : position = cfg.head
        · simp [hPosition, hWritten.2.2.2]
        · simp [hPosition, hAbsent.2.2.2 position]

/--
Once the verifier has left the pre-origin phases, no successful finite
control transition can return to one of them.
-/
theorem NTM.verifierControlProgram_postOrigin_neverPreOrigin
    (M : NTM q g) (control : VerifierControlState q g)
    (symbol : VerifierTapeSymbol g)
    (nextControl : VerifierControlState q g)
    (writtenSymbol : VerifierTapeSymbol g) (movement : Move)
    (hAfter : ¬ VerifierPhase.preOrigin control.phase)
    (hProgram :
      M.verifierControlProgram control symbol =
        some (nextControl, writtenSymbol, movement)) :
    ¬ VerifierPhase.preOrigin nextControl.phase := by
  cases hPhase : control.phase <;>
    simp_all [VerifierPhase.preOrigin,
      VerifierPhase.beforeCoreMarkerCreation]
  all_goals
    simp only [NTM.verifierControlProgram, hPhase] at hProgram
    repeat' first
      | split at hProgram
    all_goals
      first
      | have hNextControl := congrArg Prod.fst (Option.some.inj hProgram)
        have hNextPhase :=
          congrArg VerifierControlState.phase hNextControl
        rw [← hNextPhase]
        simp [hPhase, VerifierPhase.preOrigin,
          VerifierPhase.beforeCoreMarkerCreation,
          VerifierControlState.rejecting,
          VerifierControlState.accepting,
          VerifierControlState.initial]
      | simp at hProgram

/-- A pre-origin marker-absence condition is preserved by every step. -/
def VerifierConfiguration.preOriginMarkerInvariant
    (M : NTM q g) (cfg : VerifierConfiguration q g) : Prop :=
  VerifierPhase.preOrigin cfg.control.phase → cfg.coreMarkersAbsent M

/-- The raw input configuration satisfies the pre-origin marker invariant. -/
theorem VerifierConfiguration.initial_preOriginMarkerInvariant
    (M : NTM q g) (input : Input) :
    VerifierConfiguration.preOriginMarkerInvariant M
      (VerifierConfiguration.initial M input) := by
  intro _
  exact VerifierConfiguration.initial_coreMarkersAbsent M input

/-- The pre-origin marker invariant is preserved by one structured step. -/
theorem VerifierConfiguration.step_preserves_preOriginMarkerInvariant
    (M : NTM q g) (cfg next : VerifierConfiguration q g)
    (hInvariant :
      VerifierConfiguration.preOriginMarkerInvariant M cfg)
    (hStep : cfg.step M = some next) :
    VerifierConfiguration.preOriginMarkerInvariant M next := by
  intro hNextPreOrigin
  by_cases hCurrentPreOrigin : VerifierPhase.preOrigin cfg.control.phase
  · have hAbsent := hInvariant hCurrentPreOrigin
    by_cases hSetDataOrigin :
        cfg.control.phase = .setDataOrigin
    · unfold VerifierConfiguration.step at hStep
      simp [NTM.verifierControlProgram, hSetDataOrigin] at hStep
      cases hStep
      simp [VerifierPhase.preOrigin,
        VerifierPhase.beforeCoreMarkerCreation] at hNextPreOrigin
    · have hBefore :
          VerifierPhase.beforeCoreMarkerCreation cfg.control.phase := by
        rcases hCurrentPreOrigin with hBefore | hSet
        · exact hBefore
        · exact False.elim (hSetDataOrigin hSet)
      exact cfg.step_preserves_coreMarkersAbsent_beforeOrigin
        M next hBefore hAbsent hStep
  · unfold VerifierConfiguration.step at hStep
    cases hProgram :
        M.verifierControlProgram cfg.control (cfg.tape cfg.head) with
    | none =>
        simp [hProgram] at hStep
    | some action =>
        rcases action with ⟨nextControl, writtenSymbol, movement⟩
        have hProgramEq :
            M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
              some (nextControl, writtenSymbol, movement) := hProgram
        simp only [hProgram] at hStep
        cases hStep
        have hAfter :=
          M.verifierControlProgram_postOrigin_neverPreOrigin
            cfg.control (cfg.tape cfg.head) nextControl writtenSymbol movement
            hCurrentPreOrigin hProgramEq
        exact (hAfter hNextPreOrigin).elim

/-- The DTM input convention decodes exactly to the structured raw tape. -/
theorem NTM.decodeVerifierConfiguration_initial (M : NTM q g)
    (input : Input) :
    decodeVerifierConfiguration M
      (initialConfiguration M.oneTapeVerifier input) =
        VerifierConfiguration.initial M input := by
  apply VerifierConfiguration.ext
  · exact M.oneTapeVerifier_initialState
  · rfl
  · intro position
    by_cases hPosition : 0 ≤ position
    · cases hInput : input[position.toNat]? with
      | none =>
          simp [hInput, VerifierConfiguration.initial,
            decodeVerifierConfiguration, initialConfiguration,
            initialConfigurationFrom, hPosition, decodeVerifierTapeSymbol]
      | some bit =>
          cases bit <;>
            simp [hInput, VerifierConfiguration.initial,
              decodeVerifierConfiguration, initialConfiguration,
              initialConfigurationFrom, hPosition, decodeVerifierTapeSymbol]
    · simp [VerifierConfiguration.initial, decodeVerifierConfiguration,
        initialConfiguration, initialConfigurationFrom, hPosition,
        decodeVerifierTapeSymbol]

/--
One physical DTM transition is exactly one application of the finite
structured verifier program after decoding its state and tape.
-/
theorem NTM.oneTapeVerifier_step_simulation (M : NTM q g)
    (cfg : Configuration
      (VerifierControlState.count q g) (VerifierTapeAlphabetSize g)) :
    (step M.oneTapeVerifier cfg).map (decodeVerifierConfiguration M) =
      (decodeVerifierConfiguration M cfg).step M := by
  by_cases hAccept : cfg.state = M.oneTapeVerifier.acceptingState
  · have hControl :
        decodeVerifierControlState cfg.state =
          VerifierControlState.accepting M := by
      rw [hAccept]
      exact M.oneTapeVerifier_acceptingState_decoded
    have hStep : step M.oneTapeVerifier cfg = none := by
      simp [step, hAccept]
    have hProgram :
        M.verifierControlProgram
          (decodeVerifierControlState cfg.state)
          (decodeVerifierTapeSymbol g (cfg.tape cfg.head)) = none := by
      rw [hControl]
      simp [NTM.verifierControlProgram, VerifierControlState.accepting]
    simp [decodeVerifierConfiguration, VerifierConfiguration.step,
      hStep, hProgram]
  · by_cases hReject : cfg.state = M.oneTapeVerifier.rejectingState
    · have hControl :
          decodeVerifierControlState cfg.state =
            VerifierControlState.rejecting M := by
        rw [hReject]
        exact M.oneTapeVerifier_rejectingState_decoded
      have hStep : step M.oneTapeVerifier cfg = none := by
        simp [step, hAccept, hReject]
      have hProgram :
          M.verifierControlProgram
            (decodeVerifierControlState cfg.state)
            (decodeVerifierTapeSymbol g (cfg.tape cfg.head)) = none := by
        rw [hControl]
        simp [NTM.verifierControlProgram, VerifierControlState.rejecting]
      simp [decodeVerifierConfiguration, VerifierConfiguration.step,
        hStep, hProgram]
    · have hTransition :=
        compileVerifierProgram_transition M M.verifierControlProgram
          cfg.state (cfg.tape cfg.head)
      have hMachineTransition :
          M.oneTapeVerifier.transition cfg.state (cfg.tape cfg.head) =
            Option.map
              (fun action =>
                (encodeVerifierControlState action.1,
                  encodeVerifierTapeSymbol g action.2.1,
                  action.2.2))
              (M.verifierControlProgram
                (decodeVerifierControlState cfg.state)
                (decodeVerifierTapeSymbol g (cfg.tape cfg.head))) := by
        exact hTransition
      cases hProgram :
          M.verifierControlProgram
            (decodeVerifierControlState cfg.state)
            (decodeVerifierTapeSymbol g (cfg.tape cfg.head)) with
      | none =>
          have hStep : step M.oneTapeVerifier cfg = none := by
            simp [step, hAccept, hReject, hMachineTransition, hProgram]
          have hStructured :
              (decodeVerifierConfiguration M cfg).step M = none := by
            simp [decodeVerifierConfiguration, VerifierConfiguration.step,
              hProgram]
          simp [hStep, hStructured]
      | some action =>
          rcases action with ⟨nextControl, writtenSymbol, movement⟩
          have hStep :
              step M.oneTapeVerifier cfg =
                some (applyAction cfg
                  (encodeVerifierControlState nextControl)
                  (encodeVerifierTapeSymbol g writtenSymbol)
                  movement) := by
            simp [step, hAccept, hReject, hMachineTransition, hProgram]
          have hConfig :
              ({ control := nextControl
                 head := moveHead cfg.head movement
                 tape := fun position =>
                   if position = cfg.head then writtenSymbol
                   else decodeVerifierTapeSymbol g (cfg.tape position) } :
                  VerifierConfiguration q g) =
                decodeVerifierConfiguration M
                  (applyAction cfg
                    (encodeVerifierControlState nextControl)
                    (encodeVerifierTapeSymbol g writtenSymbol)
                    movement) := by
            apply VerifierConfiguration.ext
            · simp [decodeVerifierConfiguration, applyAction]
              exact (decodeVerifierControlState_encode nextControl).symm
            · rfl
            · intro position
              by_cases hPosition : position = cfg.head
              · subst position
                simp [decodeVerifierConfiguration, applyAction,
                  decodeVerifierTapeSymbol_encode]
              · simp [decodeVerifierConfiguration, applyAction, hPosition]
          have hStructured :
              (decodeVerifierConfiguration M cfg).step M =
                some (decodeVerifierConfiguration M
                  (applyAction cfg
                    (encodeVerifierControlState nextControl)
                    (encodeVerifierTapeSymbol g writtenSymbol)
                    movement)) := by
            simp only [VerifierConfiguration.step, decodeVerifierConfiguration,
              hProgram]
            exact congrArg some hConfig
          simp [hStep, hStructured]

/-- Run the decoded finite verifier program for a bounded number of steps. -/
def VerifierConfiguration.run (M : NTM q g) :
    Nat → VerifierConfiguration q g → VerifierConfiguration q g
  | 0, cfg => cfg
  | Nat.succ steps, cfg =>
      match cfg.step M with
      | none => cfg
      | some next => VerifierConfiguration.run M steps next


/--
A bounded structured run preserves the initial block accumulator when every
executed configuration remains in a phase strictly before the first
certificate read. The explicit successful-step premise prevents the
bounded-run convention from silently stuttering after a missing transition.
-/
theorem VerifierConfiguration.run_preserves_initialBlockAccumulator
    (M : NTM q g) (steps : Nat) (cfg : VerifierConfiguration q g)
    (hPristine :
      VerifierControlState.initialBlockAccumulator M cfg.control)
    (hPhases : ∀ i, i < steps →
      VerifierPhase.beforeFirstCertificateRead
        (VerifierConfiguration.run M i cfg).control.phase)
    (hSteps : ∀ i, i < steps →
      ∃ next,
        (VerifierConfiguration.run M i cfg).step M = some next) :
    VerifierControlState.initialBlockAccumulator M
      (VerifierConfiguration.run M steps cfg).control := by
  induction steps generalizing cfg with
  | zero =>
      exact hPristine
  | succ steps ih =>
      have hPhaseZero :
          VerifierPhase.beforeFirstCertificateRead cfg.control.phase := by
        simpa [VerifierConfiguration.run] using
          hPhases 0 (by omega)
      obtain ⟨next, hFirst⟩ := hSteps 0 (by omega)
      have hConfigStep : cfg.step M = some next := by
        simpa [VerifierConfiguration.run] using hFirst
      have hNextPristine :=
        VerifierConfiguration.step_preserves_initialBlockAccumulator
          M cfg next hPhaseZero hPristine hConfigStep
      have hRunIndex (i : Nat) :
          VerifierConfiguration.run M (i + 1) cfg =
            VerifierConfiguration.run M i next := by
        simp [VerifierConfiguration.run, hConfigStep]
      have hTailPhases : ∀ i, i < steps →
          VerifierPhase.beforeFirstCertificateRead
            (VerifierConfiguration.run M i next).control.phase := by
        intro i hi
        have hPhase := hPhases (i + 1) (by omega)
        rw [hRunIndex i] at hPhase
        exact hPhase
      have hTailSteps : ∀ i, i < steps →
          ∃ later,
            (VerifierConfiguration.run M i next).step M = some later := by
        intro i hi
        obtain ⟨later, hLater⟩ := hSteps (i + 1) (by omega)
        rw [hRunIndex i] at hLater
        exact ⟨later, hLater⟩
      have hRun :
          VerifierConfiguration.run M (Nat.succ steps) cfg =
            VerifierConfiguration.run M steps next := by
        simpa using hRunIndex steps
      rw [hRun]
      exact ih next hNextPristine hTailPhases hTailSteps

/--
If a bounded run has a successful transition at every intermediate index and
ends in a phase strictly before the first certificate read, then every
configuration in that run was also before the first certificate read.
Once the control has entered the post-read phases, no successful transition
can return to an input-preparation phase.
-/
theorem VerifierConfiguration.run_beforeFirstCertificateRead_of_final
    (M : NTM q g) (steps : Nat) (cfg : VerifierConfiguration q g)
    (hSteps : ∀ i, i < steps →
      ∃ next,
        (VerifierConfiguration.run M i cfg).step M = some next)
    (hFinal :
      VerifierPhase.beforeFirstCertificateRead
        (VerifierConfiguration.run M steps cfg).control.phase) :
    ∀ i, i ≤ steps →
      VerifierPhase.beforeFirstCertificateRead
        (VerifierConfiguration.run M i cfg).control.phase := by
  induction steps generalizing cfg with
  | zero =>
      intro i hi
      have hIndex : i = 0 := by omega
      subst i
      simpa [VerifierConfiguration.run] using hFinal
  | succ steps ih =>
      obtain ⟨next, hFirst⟩ := hSteps 0 (by omega)
      have hFirstStep : cfg.step M = some next := by
        simpa [VerifierConfiguration.run] using hFirst
      have hTailSteps : ∀ i, i < steps →
          ∃ later,
            (VerifierConfiguration.run M i next).step M = some later := by
        intro i hi
        obtain ⟨later, hLater⟩ := hSteps (i + 1) (by omega)
        have hRun :
            VerifierConfiguration.run M (i + 1) cfg =
              VerifierConfiguration.run M i next := by
          simp [VerifierConfiguration.run, hFirstStep]
        rw [hRun] at hLater
        exact ⟨later, hLater⟩
      have hRunTail :
          VerifierConfiguration.run M (Nat.succ steps) cfg =
            VerifierConfiguration.run M steps next := by
        simp [VerifierConfiguration.run, hFirstStep]
      have hFinalTail :
          VerifierPhase.beforeFirstCertificateRead
            (VerifierConfiguration.run M steps next).control.phase := by
        rw [← hRunTail]
        exact hFinal
      have hTail := ih next hTailSteps hFinalTail
      have hNextBefore := hTail 0 (by omega)
      have hCfgBefore :
          VerifierPhase.beforeFirstCertificateRead cfg.control.phase := by
        by_contra hNot
        have hAfterStep :=
          VerifierConfiguration.step_afterFirstCertificateRead_neverBefore
            M cfg next hNot hFirstStep
        exact hAfterStep hNextBefore
      intro i hi
      cases i with
      | zero =>
          exact hCfgBefore
      | succ i =>
          have hRun :
              VerifierConfiguration.run M (i + 1) cfg =
                VerifierConfiguration.run M i next := by
            simp [VerifierConfiguration.run, hFirstStep]
          rw [hRun]
          exact hTail i (by omega)

/--
A bounded successful run that starts with a pristine block accumulator and
ends before the first certificate read preserves that accumulator throughout.
The endpoint phase condition supplies the intermediate pre-read phase
invariant via the one-way phase boundary above.
-/
theorem VerifierConfiguration.run_preserves_initialBlockAccumulator_of_beforeFirstEndpoint
    (M : NTM q g) (steps : Nat) (cfg : VerifierConfiguration q g)
    (hPristine :
      VerifierControlState.initialBlockAccumulator M cfg.control)
    (hSteps : ∀ i, i < steps →
      ∃ next,
        (VerifierConfiguration.run M i cfg).step M = some next)
    (hFinal :
      VerifierPhase.beforeFirstCertificateRead
        (VerifierConfiguration.run M steps cfg).control.phase) :
    VerifierControlState.initialBlockAccumulator M
      (VerifierConfiguration.run M steps cfg).control := by
  have hAllPhases :=
    VerifierConfiguration.run_beforeFirstCertificateRead_of_final
      M steps cfg hSteps hFinal
  apply VerifierConfiguration.run_preserves_initialBlockAccumulator
    M steps cfg hPristine
  · intro i hi
    exact hAllPhases i (by omega)
  · exact hSteps

/--
One raw witness bit is read and the raw cursor is restored on the next cell.
The two transitions preserve the raw value at every position and every
non-raw marker, while carrying the updated block buffer and offset unchanged
through the restoration step.
-/
theorem VerifierConfiguration.run_readCertificateBlock_oneBit
    (M : NTM q g) (cfg : VerifierConfiguration q g) (bit : Bool)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hRawValue : (cfg.tape cfg.head).rawValue = some bit)
    (hRawCursorUnique :
      ∀ position, (cfg.tape position).hasMarker M .rawCursor = true →
        position = cfg.head)
    (consumedControl : VerifierControlState q g)
    (hConsume : cfg.control.consumeBlockBit bit = some consumedControl) :
    ∃ final,
      VerifierConfiguration.run M 2 cfg = final ∧
      final.control.phase =
        (if consumedControl.blockOffset.val = NTMActionBitBlock.width q g then
          VerifierPhase.seekOrigin else VerifierPhase.readCertificateBlock) ∧
      final.control.blockOffset = consumedControl.blockOffset ∧
      final.control.blockBuffer = consumedControl.blockBuffer ∧
      final.control.simulatedState = consumedControl.simulatedState ∧
      final.control.workHeadNegative = consumedControl.workHeadNegative ∧
      final.head = moveHead cfg.head .right ∧
      final.uniqueMarkerAt M .rawCursor (moveHead cfg.head .right) ∧
      (∀ marker, marker ≠ .rawCursor → ∀ position,
        (final.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (∀ position,
        (final.tape position).rawValue = (cfg.tape position).rawValue) ∧
      (∀ position,
        (final.tape position).workValue M =
          (cfg.tape position).workValue M) ∧
      (∀ i, i < 2 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next) := by
  obtain ⟨afterRead, hReadStep, hReadPhase, hReadOffset, hReadBuffer,
      hReadSimulatedState, hReadWorkHeadNegative, hReadHead,
      hRawCursorAbsent, hReadOther, hReadRawValue, hReadWorkValue⟩ :=
    VerifierConfiguration.step_readCertificateBlock_clearRawCursor
      M cfg bit hPhase hRawValue hRawCursorUnique consumedControl hConsume
  obtain ⟨final, hRestoreStep, hRestoreHead, hRestorePhase,
      hRestoreOffset, hRestoreBuffer, hRestoreSimulatedState,
      hRestoreWorkHeadNegative, hFinalRawUnique,
      hRestoreOther, hRestoreRawValue, hRestoreWorkValue⟩ :=
    VerifierConfiguration.step_restoreRawCursorAfterRead
      M afterRead hReadPhase hRawCursorAbsent

  have hFinalPhase :
      final.control.phase =
        (if consumedControl.blockOffset.val = NTMActionBitBlock.width q g then
          VerifierPhase.seekOrigin else VerifierPhase.readCertificateBlock) := by
    rw [← hReadOffset]
    exact hRestorePhase
  have hFinalOffset :
      final.control.blockOffset = consumedControl.blockOffset :=
    hRestoreOffset.trans hReadOffset
  have hFinalBuffer :
      final.control.blockBuffer = consumedControl.blockBuffer :=
    hRestoreBuffer.trans hReadBuffer
  have hFinalSimulatedState :
      final.control.simulatedState = consumedControl.simulatedState :=
    hRestoreSimulatedState.trans hReadSimulatedState
  have hFinalWorkHeadNegative :
      final.control.workHeadNegative = consumedControl.workHeadNegative :=
    hRestoreWorkHeadNegative.trans hReadWorkHeadNegative
  have hFinalHead :
      final.head = moveHead cfg.head .right := by
    calc
      final.head = afterRead.head := hRestoreHead
      _ = moveHead cfg.head .right := hReadHead
  have hFinalRawUnique :
      final.uniqueMarkerAt M .rawCursor (moveHead cfg.head .right) := by
    rw [← hReadHead]
    exact hFinalRawUnique
  have hOtherPreserved :
      ∀ marker, marker ≠ .rawCursor → ∀ position,
        (final.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker := by
    intro marker hMarker position
    calc
      (final.tape position).hasMarker M marker =
          (afterRead.tape position).hasMarker M marker :=
        hRestoreOther marker hMarker position
      _ = (cfg.tape position).hasMarker M marker :=
        hReadOther marker hMarker position
  have hWorkValuePreserved :
      ∀ position,
        (final.tape position).workValue M =
          (cfg.tape position).workValue M := by
    intro position
    calc
      (final.tape position).workValue M =
          (afterRead.tape position).workValue M :=
        hRestoreWorkValue position
      _ = (cfg.tape position).workValue M :=
        hReadWorkValue position
  have hRawValuePreserved :
      ∀ position,
        (final.tape position).rawValue = (cfg.tape position).rawValue := by
    intro position
    calc
      (final.tape position).rawValue =
          (afterRead.tape position).rawValue :=
        hRestoreRawValue position
      _ = (cfg.tape position).rawValue :=
        hReadRawValue position
  have hRunOne :
      VerifierConfiguration.run M 1 cfg = afterRead := by
    simp [VerifierConfiguration.run, hReadStep]
  have hRunTwo :
      VerifierConfiguration.run M 2 cfg = final := by
    simp [VerifierConfiguration.run, hReadStep, hRestoreStep]
  have hSteps :
      ∀ i, i < 2 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next := by
    intro i hi
    cases i with
    | zero =>
        exact ⟨afterRead, by
          simpa [VerifierConfiguration.run] using hReadStep⟩
    | succ i =>
        have hIndex : i = 0 := by omega
        subst i
        exact ⟨final, by
          rw [hRunOne]
          exact hRestoreStep⟩
  exact ⟨final, hRunTwo, hFinalPhase, hFinalOffset, hFinalBuffer,
    hFinalSimulatedState, hFinalWorkHeadNegative,
    hFinalHead, hFinalRawUnique, hOtherPreserved,
    hRawValuePreserved, hWorkValuePreserved, hSteps⟩

theorem list_get?_cons_succ_local {α : Type} (head : α)
    (tail : List α) (i : Nat) :
    (head :: tail)[i + 1]? = tail[i]? := rfl

/--
Concatenate two bounded runs when every step in the first segment exists.
-/
theorem VerifierConfiguration.run_add_of_all_prefix_steps
    (M : NTM q g) (first second : Nat)
    (cfg : VerifierConfiguration q g)
    (hSteps : ∀ i, i < first →
      ∃ next, (VerifierConfiguration.run M i cfg).step M = some next) :
    VerifierConfiguration.run M (first + second) cfg =
      VerifierConfiguration.run M second
        (VerifierConfiguration.run M first cfg) := by
  induction first generalizing cfg with
  | zero =>
      simp [VerifierConfiguration.run]
  | succ first ih =>
      obtain ⟨next, hFirstRaw⟩ := hSteps 0 (by omega)
      have hFirst : cfg.step M = some next := by
        simpa [VerifierConfiguration.run] using hFirstRaw
      have hTail : ∀ i, i < first →
          ∃ next', (VerifierConfiguration.run M i next).step M =
            some next' := by
        intro i hi
        obtain ⟨next', hStep⟩ := hSteps (i + 1) (by omega)
        refine ⟨next', ?_⟩
        have hIndex : i + 1 = Nat.succ i := by omega
        have hRun :
            VerifierConfiguration.run M (Nat.succ i) cfg =
              VerifierConfiguration.run M i next := by
          simp [VerifierConfiguration.run, hFirst]
        rw [hIndex] at hStep
        rw [hRun] at hStep
        exact hStep
      have hSuccCount : Nat.succ first + second =
          Nat.succ (first + second) := by omega
      have hRunFirst :
          VerifierConfiguration.run M (Nat.succ first) cfg =
            VerifierConfiguration.run M first next := by
        simp [VerifierConfiguration.run, hFirst]
      calc
        VerifierConfiguration.run M (Nat.succ first + second) cfg =
            VerifierConfiguration.run M (first + second) next := by
              rw [hSuccCount]
              simp [VerifierConfiguration.run, hFirst]
        _ = VerifierConfiguration.run M second
              (VerifierConfiguration.run M first next) :=
            ih next hTail
        _ = VerifierConfiguration.run M second
              (VerifierConfiguration.run M (Nat.succ first) cfg) := by
                rw [← hRunFirst]

/--
If two bounded execution segments are concatenated, and every transition
exists within each segment, then every transition exists in the combined
run. This supports kernel-checked composition of finite tape scans and
local verifier microsteps.
-/
theorem VerifierConfiguration.run_all_steps_of_concat
    (M : NTM q g) (cfg middle : VerifierConfiguration q g)
    (first second : Nat)
    (hRunFirst : VerifierConfiguration.run M first cfg = middle)
    (hFirstSteps : ∀ i, i < first →
      ∃ next,
        (VerifierConfiguration.run M i cfg).step M = some next)
    (hSecondSteps : ∀ i, i < second →
      ∃ next,
        (VerifierConfiguration.run M i middle).step M = some next) :
    ∀ i, i < first + second →
      ∃ next,
        (VerifierConfiguration.run M i cfg).step M = some next := by
  intro i hi
  by_cases hFirst : i < first
  · exact hFirstSteps i hFirst
  · let suffixSteps := i - first
    have hSuffixBound : suffixSteps < second := by
      dsimp [suffixSteps]
      omega
    have hIndex : i = first + suffixSteps := by
      dsimp [suffixSteps]
      omega
    have hRunSegment :
        VerifierConfiguration.run M i cfg =
          VerifierConfiguration.run M suffixSteps middle := by
      rw [hIndex]
      calc
        VerifierConfiguration.run M (first + suffixSteps) cfg =
            VerifierConfiguration.run M suffixSteps
              (VerifierConfiguration.run M first cfg) :=
          VerifierConfiguration.run_add_of_all_prefix_steps
            M first suffixSteps cfg hFirstSteps
        _ = VerifierConfiguration.run M suffixSteps middle := by
          rw [hRunFirst]
    obtain ⟨next, hNext⟩ := hSecondSteps suffixSteps hSuffixBound
    exact ⟨next, by rw [hRunSegment]; exact hNext⟩


/--
Read a finite sequence of raw witness bits through the two-microstep
read/restore cycle. The buffer and offset are exactly those returned by
consumeBlockBits; the rawCursor advances one cell per bit, all other marker
tracks and every raw value are preserved, and all bounded transitions exist.
A nonempty sequence enters seekOrigin exactly when it completes the fixed
transition-block width.
-/
theorem VerifierConfiguration.run_readCertificateBlock_bits
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (bits : List Bool)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hHead : cfg.head = start)
    (hRawCursor : cfg.uniqueMarkerAt M .rawCursor start)
    (hRawBits : ∀ i, i < bits.length →
      (cfg.tape (start + (i : Int))).rawValue = bits[i]?)
    (consumedControl : VerifierControlState q g)
    (hConsume : cfg.control.consumeBlockBits bits = some consumedControl) :
    ∃ final,
      VerifierConfiguration.run M (2 * bits.length) cfg = final ∧
      final.control.blockOffset = consumedControl.blockOffset ∧
      final.control.blockBuffer = consumedControl.blockBuffer ∧
      final.control.simulatedState = consumedControl.simulatedState ∧
      final.control.workHeadNegative = consumedControl.workHeadNegative ∧
      final.head = start + (bits.length : Int) ∧
      final.uniqueMarkerAt M .rawCursor
        (start + (bits.length : Int)) ∧
      final.control.phase =
        (if bits.isEmpty then VerifierPhase.readCertificateBlock
         else if consumedControl.blockOffset.val =
             NTMActionBitBlock.width q g then
           VerifierPhase.seekOrigin else VerifierPhase.readCertificateBlock) ∧
      (∀ marker, marker ≠ .rawCursor → ∀ position,
        (final.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (∀ position,
        (final.tape position).rawValue = (cfg.tape position).rawValue) ∧
      (∀ position,
        (final.tape position).workValue M =
          (cfg.tape position).workValue M) ∧
      (∀ i, i < 2 * bits.length →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next) := by
  induction bits generalizing cfg start consumedControl with
  | nil =>
      have hControl : cfg.control = consumedControl := by
        simpa [VerifierControlState.consumeBlockBits] using hConsume
      subst consumedControl
      refine ⟨cfg, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [VerifierConfiguration.run]
      · simpa using hHead
      · simpa using hRawCursor
      · simpa using hPhase
      · intro marker hMarker position
        rfl
      · intro position
        rfl
      · intro position
        rfl
      · intro i hi
        simp at hi
  | cons bit tail ih =>
      simp only [VerifierControlState.consumeBlockBits] at hConsume
      cases hOne : cfg.control.consumeBlockBit bit with
      | none =>
          simp [hOne] at hConsume
      | some intermediate =>
          have hTailConsume :
              intermediate.consumeBlockBits tail = some consumedControl := by
            simpa [VerifierControlState.consumeBlockBits, hOne] using hConsume

          rcases hRawCursor with ⟨hRawCursorAt, hRawCursorUnique⟩
          have hRawCursorUniqueAtHead :
              ∀ position,
                (cfg.tape position).hasMarker M .rawCursor = true →
                  position = cfg.head := by
            intro position hMarker
            have hMarkerAt : cfg.markerAt M .rawCursor position := by
              simpa [VerifierConfiguration.markerAt] using hMarker
            calc
              position = start := hRawCursorUnique position hMarkerAt
              _ = cfg.head := hHead.symm
          have hRawAtHead :
              (cfg.tape cfg.head).rawValue = some bit := by
            simpa [hHead] using hRawBits 0 (by simp)

          obtain ⟨afterOne, hOneRun, hOnePhase, hOneOffset,
              hOneBuffer, hOneSimulatedState, hOneWorkHeadNegative,
              hOneHead, hOneRawUnique, hOneOther,
              hOneRawTrack, hOneWorkTrack, hOneSteps⟩ :=
            VerifierConfiguration.run_readCertificateBlock_oneBit
              M cfg bit hPhase hRawAtHead hRawCursorUniqueAtHead
              intermediate hOne

          have hMoveRight :
              moveHead cfg.head .right = start + 1 := by
            simp [hHead, moveHead]
          have hAfterOneHead : afterOne.head = start + 1 := by
            rw [hOneHead, hMoveRight]
          have hAfterOneRawUnique :
              afterOne.uniqueMarkerAt M .rawCursor (start + 1) := by
            simpa [hMoveRight] using hOneRawUnique

          have hTailRawBits :
              ∀ i, i < tail.length →
                (afterOne.tape (start + 1 + (i : Int))).rawValue =
                  tail[i]? := by
            intro i hi
            have hPosition :
                start + 1 + (i : Int) =
                  start + ((i + 1 : Nat) : Int) := by
              omega
            have hSameCell :
                cfg.tape (start + 1 + (i : Int)) =
                  cfg.tape (start + ((i + 1 : Nat) : Int)) :=
              congrArg cfg.tape hPosition
            calc
              (afterOne.tape (start + 1 + (i : Int))).rawValue =
                  (cfg.tape (start + 1 + (i : Int))).rawValue :=
                hOneRawTrack (start + 1 + (i : Int))
              _ = (cfg.tape (start + ((i + 1 : Nat) : Int))).rawValue :=
                congrArg VerifierTapeSymbol.rawValue hSameCell
              _ = (bit :: tail)[i + 1]? :=
                hRawBits (i + 1) (by simp; omega)
              _ = tail[i]? :=
                list_get?_cons_succ_local bit tail i

          cases tail with
          | nil =>
              have hTailControl : intermediate = consumedControl := by
                simpa [VerifierControlState.consumeBlockBits] using hTailConsume
              have hFinalPhase :
                  afterOne.control.phase =
                    (if (bit :: []).isEmpty then
                        VerifierPhase.readCertificateBlock
                     else if consumedControl.blockOffset.val =
                        NTMActionBitBlock.width q g then
                       VerifierPhase.seekOrigin
                     else VerifierPhase.readCertificateBlock) := by
                simpa [hTailControl] using hOnePhase
              have hFinalHead :
                  afterOne.head = start + ((bit :: []).length : Int) := by
                simpa using hAfterOneHead
              refine ⟨afterOne, ?_⟩
              exact ⟨hOneRun,
                hOneOffset.trans (by rw [hTailControl]),
                hOneBuffer.trans (by rw [hTailControl]),
                (by simpa [hTailControl] using hOneSimulatedState),
                (by simpa [hTailControl] using hOneWorkHeadNegative),
                hFinalHead,
                (by simpa [List.length] using hAfterOneRawUnique),
                hFinalPhase,
                hOneOther,
                hOneRawTrack,
                hOneWorkTrack,
                (by
                  intro i hi
                  simpa [List.length] using hOneSteps i (by omega))⟩
          | cons nextBit rest =>
              have hConsumedOffset :=
                VerifierControlState.consumeBlockBits_offset
                  cfg.control consumedControl (bit :: nextBit :: rest) hConsume
              have hOneOffsetValue :=
                VerifierControlState.consumeBlockBit_offset
                  cfg.control bit intermediate hOne
              have hIntermediateOffset :
                  intermediate.blockOffset.val =
                    cfg.control.blockOffset.val + 1 := hOneOffsetValue
              have hConsumedOffsetFromIntermediate :
                  consumedControl.blockOffset.val =
                    intermediate.blockOffset.val + (nextBit :: rest).length := by
                have hConsLength :
                    (bit :: nextBit :: rest).length =
                      (nextBit :: rest).length + 1 := by simp
                omega
              have hTailNonempty : 0 < (nextBit :: rest).length := by simp
              have hIntermediateNotComplete :
                  intermediate.blockOffset.val <
                    NTMActionBitBlock.width q g := by
                have hFinalBound := consumedControl.blockOffset.isLt
                omega
              have hAfterOnePhase :
                  afterOne.control.phase = .readCertificateBlock := by
                rw [hOnePhase]
                simp [ne_of_lt hIntermediateNotComplete]

              have hIntermediatePhase :
                  intermediate.phase = .readCertificateBlock := by
                have hFields :=
                  VerifierControlState.consumeBlockBit_preserves_control_fields
                    cfg.control intermediate bit hOne
                calc
                  intermediate.phase = cfg.control.phase := hFields.1
                  _ = VerifierPhase.readCertificateBlock := hPhase
              have hAfterOneControl :
                  afterOne.control = intermediate := by
                cases hAfter : afterOne.control with
                | mk phase₁ state₁ offset₁ buffer₁ negative₁ =>
                    cases hIntermediate : intermediate with
                    | mk phase₂ state₂ offset₂ buffer₂ negative₂ =>
                        simp_all
              have hTailConsumeAfterOne :
                  afterOne.control.consumeBlockBits (nextBit :: rest) =
                    some consumedControl := by
                rw [hAfterOneControl]
                exact hTailConsume

              obtain ⟨final, hTailRun, hTailOffset, hTailBuffer,
                  hTailSimulatedState, hTailWorkHeadNegative,
                  hTailHead, hTailRawUnique, hTailPhase,
                  hTailOther, hTailRawTrack, hTailWorkTrack,
                  hTailSteps⟩ :=
                ih afterOne (start + 1) hAfterOnePhase hAfterOneHead
                  hAfterOneRawUnique hTailRawBits consumedControl
                  hTailConsumeAfterOne

              have hTailStepsAll :
                  ∀ i, i < 2 * (nextBit :: rest).length →
                    ∃ later,
                      (VerifierConfiguration.run M i afterOne).step M =
                        some later := hTailSteps
              have hRunCycle :
                  VerifierConfiguration.run M 2 cfg = afterOne := by
                simpa using hOneRun
              have hCycleSteps :
                  ∀ i, i < 2 →
                    ∃ later,
                      (VerifierConfiguration.run M i cfg).step M =
                        some later := by
                simpa using hOneSteps
              have hRunConcat :=
                VerifierConfiguration.run_add_of_all_prefix_steps
                  M 2 (2 * (nextBit :: rest).length) cfg hCycleSteps
              have hCount :
                  2 * (bit :: nextBit :: rest).length =
                    2 + 2 * (nextBit :: rest).length := by
                simp [Nat.succ_mul]
                omega
              have hRunFinal :
                  VerifierConfiguration.run M
                    (2 * (bit :: nextBit :: rest).length) cfg = final := by
                rw [hCount]
                calc
                  VerifierConfiguration.run M
                      (2 + 2 * (nextBit :: rest).length) cfg =
                    VerifierConfiguration.run M
                      (2 * (nextBit :: rest).length)
                      (VerifierConfiguration.run M 2 cfg) := hRunConcat
                  _ = VerifierConfiguration.run M
                      (2 * (nextBit :: rest).length) afterOne := by
                        rw [hRunCycle]
                  _ = final := hTailRun

              have hAllStepsConcat :=
                VerifierConfiguration.run_all_steps_of_concat
                  M cfg afterOne 2
                  (2 * (nextBit :: rest).length) hRunCycle
                  hCycleSteps hTailStepsAll
              have hAllSteps :
                  ∀ i, i < 2 * (bit :: nextBit :: rest).length →
                    ∃ later,
                      (VerifierConfiguration.run M i cfg).step M =
                        some later := by
                intro i hi
                have hBound :
                    i < 2 + 2 * (nextBit :: rest).length := by
                  rw [← hCount]
                  exact hi
                exact hAllStepsConcat i hBound

              have hFinalHead :
                  final.head =
                    start + ((bit :: nextBit :: rest).length : Int) := by
                calc
                  final.head = start + 1 +
                      ((nextBit :: rest).length : Int) := hTailHead
                  _ = start + ((bit :: nextBit :: rest).length : Int) := by
                    simp [List.length]
                    omega

              have hFinalRawCursorUnique :
                  final.uniqueMarkerAt M .rawCursor
                    (start + ((bit :: nextBit :: rest).length : Int)) := by
                have hIndex :
                    start + 1 + ((nextBit :: rest).length : Int) =
                      start + ((bit :: nextBit :: rest).length : Int) := by
                  simp [List.length]
                  omega
                rw [← hIndex]
                exact hTailRawUnique

              have hOtherPreserved :
                  ∀ marker, marker ≠ .rawCursor → ∀ position,
                    (final.tape position).hasMarker M marker =
                      (cfg.tape position).hasMarker M marker := by
                intro marker hMarker position
                calc
                  (final.tape position).hasMarker M marker =
                      (afterOne.tape position).hasMarker M marker :=
                    hTailOther marker hMarker position
                  _ = (cfg.tape position).hasMarker M marker :=
                    hOneOther marker hMarker position

              have hWorkValuePreserved :
                  ∀ position,
                    (final.tape position).workValue M =
                      (cfg.tape position).workValue M := by
                intro position
                calc
                  (final.tape position).workValue M =
                      (afterOne.tape position).workValue M :=
                    hTailWorkTrack position
                  _ = (cfg.tape position).workValue M :=
                    hOneWorkTrack position

              have hRawValuePreserved :
                  ∀ position,
                    (final.tape position).rawValue =
                      (cfg.tape position).rawValue := by
                intro position
                calc
                  (final.tape position).rawValue =
                      (afterOne.tape position).rawValue :=
                    hTailRawTrack position
                  _ = (cfg.tape position).rawValue :=
                    hOneRawTrack position

              have hFinalPhase :
                  final.control.phase =
                    (if (bit :: nextBit :: rest).isEmpty then
                        VerifierPhase.readCertificateBlock
                     else if consumedControl.blockOffset.val =
                        NTMActionBitBlock.width q g then
                       VerifierPhase.seekOrigin
                     else VerifierPhase.readCertificateBlock) := by
                simpa using hTailPhase

              exact ⟨final, hRunFinal, hTailOffset, hTailBuffer,
                hTailSimulatedState, hTailWorkHeadNegative,
                hFinalHead, hFinalRawCursorUnique, hFinalPhase,
                hOtherPreserved, hRawValuePreserved,
                hWorkValuePreserved, hAllSteps⟩

/--
The scan-input-end phase consumes a finite list of raw bits, converts every
scanned symbol to its structured raw/work cell without changing the raw
track, then sees the first blank and turns left into returnToPrefix.
The result records the exact rewritten cells, the untouched left tape, and
the existence of every transition in this segment.
-/
theorem VerifierConfiguration.run_scanInputEnd_reaches_returnToPrefix
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (bits : List Bool)
    (hPhase : cfg.control.phase = VerifierPhase.scanInputEnd)
    (hHead : cfg.head = start)
    (hBits : ∀ i, i < bits.length →
      cfg.tape (start + (i : Int)) =
        match bits[i]? with
        | none => .blank
        | some false => .inputZero
        | some true => .inputOne)
    (hBlank : cfg.tape (start + (bits.length : Int)) = .blank) :
    ∃ final,
      VerifierConfiguration.run M (bits.length + 1) cfg = final ∧
      final.control.phase = VerifierPhase.returnToPrefix ∧
      final.head = start + (bits.length : Int) - 1 ∧
      (∀ i, i < bits.length →
        final.tape (start + (i : Int)) =
          .data (VerifierTapeCell.fromRaw g (bits[i]?)
            M.blankSymbol)) ∧
      (∀ position, position < start →
        final.tape position = cfg.tape position) ∧
      final.tape (start + (bits.length : Int)) =
        .data (VerifierTapeCell.defaultCell g) ∧
      (∀ position, start + (bits.length : Int) < position →
        final.tape position = cfg.tape position) ∧
      (∀ i, i < bits.length + 1 →
        ∃ next, (VerifierConfiguration.run M i cfg).step M = some next) := by
  induction bits generalizing cfg start with
  | nil =>
      have hBlankAtHead : cfg.tape cfg.head = .blank := by
        simpa [hHead] using hBlank
      let written := VerifierTapeSymbol.data (VerifierTapeCell.defaultCell g)
      let next : VerifierConfiguration q g :=
        { control := { cfg.control with phase := VerifierPhase.returnToPrefix }
          head := moveHead cfg.head .left
          tape := fun position =>
            if position = cfg.head then written else cfg.tape position }
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          hPhase, hBlankAtHead, written, next, moveHead]
      refine ⟨next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [VerifierConfiguration.run, hStep]
      · simp [next]
      · simp [next, hHead, moveHead]
      · intro i hi
        simp [List.length] at hi
      · intro position hPosition
        have hNe : position ≠ cfg.head := by
          rw [hHead]
          omega
        simp [next, hNe]
      · simpa [next, written, hHead]
      · intro position hPosition
        have hNe : position ≠ cfg.head := by
          rw [hHead]
          omega
        simp [next, hNe]
      · intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            simp [List.length] at hi
  | cons bit rest ih =>
      have hCurrent : cfg.tape cfg.head =
          (if bit then VerifierTapeSymbol.inputOne
            else VerifierTapeSymbol.inputZero) := by
        cases bit <;> simpa [hHead] using hBits 0 (by simp)
      let written := VerifierTapeSymbol.data
        (VerifierTapeCell.fromRaw g (some bit) M.blankSymbol)
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := cfg.head + 1
          tape := fun position =>
            if position = cfg.head then written else cfg.tape position }
      have hStep : cfg.step M = some next := by
        cases bit <;>
          simp [VerifierConfiguration.step, NTM.verifierControlProgram,
            hPhase, hCurrent, written, next, moveHead,
            VerifierTapeCell.fromRaw]
      have hNextPhase : next.control.phase = VerifierPhase.scanInputEnd := by
        simp [next, hPhase]
      have hNextHead : next.head = start + 1 := by
        simp [next, hHead]
      have hBitsNext : ∀ i, i < rest.length →
          next.tape (start + 1 + (i : Int)) =
            match rest[i]? with
            | none => .blank
            | some false => .inputZero
            | some true => .inputOne := by
        intro i hi
        have hOld := hBits (i + 1) (by simp [List.length]; omega)
        have hIndex : start + 1 + (i : Int) =
            start + ((i + 1 : Nat) : Int) := by omega
        have hPosition :
            start + 1 + (i : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        calc
          next.tape (start + 1 + (i : Int)) =
              cfg.tape (start + 1 + (i : Int)) := by
                simp [next, hPosition]
          _ = match rest[i]? with
              | none => .blank
              | some false => .inputZero
              | some true => .inputOne := by
                have hGet : (bit :: rest)[i + 1]? = rest[i]? := by rfl
                simpa [hIndex, hGet] using hOld
      have hBlankNext :
          next.tape (start + 1 + (rest.length : Int)) = .blank := by
        have hIndex :
            start + 1 + (rest.length : Int) =
              start + ((rest.length + 1 : Nat) : Int) := by omega
        have hPosition :
            start + 1 + (rest.length : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        calc
          next.tape (start + 1 + (rest.length : Int)) =
              cfg.tape (start + 1 + (rest.length : Int)) := by
                simp [next, hPosition]
          _ = .blank := by
                simpa [hIndex, List.length] using hBlank
      obtain ⟨final, hRunTail, hFinalPhase, hFinalHead,
          hFinalCells, hFinalLeft, hFinalEndCell,
          hFinalRight, hTailSteps⟩ :=
        ih next (start + 1) hNextPhase hNextHead hBitsNext hBlankNext
      have hRunStep :
          VerifierConfiguration.run M ((bit :: rest).length + 1) cfg =
            VerifierConfiguration.run M (rest.length + 1) next := by
        have hCount : (bit :: rest).length + 1 =
            Nat.succ (rest.length + 1) := by simp
        rw [hCount]
        simp [VerifierConfiguration.run, hStep]
      have hSteps : ∀ i, i < (bit :: rest).length + 1 →
          ∃ later, (VerifierConfiguration.run M i cfg).step M =
            some later := by
        intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            have hiTail : i < rest.length + 1 := by
              simpa [List.length] using hi
            obtain ⟨later, hLater⟩ := hTailSteps i hiTail
            refine ⟨later, ?_⟩
            have hIndex : i + 1 = Nat.succ i := by omega
            have hRun :
                VerifierConfiguration.run M (Nat.succ i) cfg =
                  VerifierConfiguration.run M i next := by
              simp [VerifierConfiguration.run, hStep]
            rw [hRun]
            exact hLater
      refine ⟨final, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSteps⟩
      · rw [hRunStep]
        exact hRunTail
      · exact hFinalPhase
      · have hLength : (bit :: rest).length = rest.length + 1 := by simp
        rw [hLength, hFinalHead]
        omega
      · intro i hi
        cases i with
        | zero =>
            have hFinalAtStart : final.tape start = next.tape start :=
              hFinalLeft start (by omega)
            have hNextAtStart : next.tape start = written := by
              simp [next, hHead]
            calc
              final.tape (start + (0 : Int)) = final.tape start := by simp
              _ = next.tape start := hFinalAtStart
              _ = written := hNextAtStart
              _ = .data (VerifierTapeCell.fromRaw g
                    (bit :: rest)[0]? M.blankSymbol) := by
                      simp [written]
        | succ i =>
            have hiRest : i < rest.length := by
              simpa [List.length] using hi
            have hCell := hFinalCells i hiRest
            have hIndex : start + ((i + 1 : Nat) : Int) =
                start + 1 + (i : Int) := by omega
            rw [hIndex]
            simpa [list_get?_cons_succ_local] using hCell
      · intro position hPosition
        have hLess : position < start + 1 := by omega
        have hFinalAtPosition := hFinalLeft position hLess
        have hNextAtPosition : next.tape position = cfg.tape position := by
          have hNe : position ≠ cfg.head := by
            rw [hHead]
            omega
          simp [next, hNe]
        rw [hFinalAtPosition, hNextAtPosition]
      · have hLength : (bit :: rest).length = rest.length + 1 := by simp
        have hEndIndex :
            start + ((bit :: rest).length : Int) =
              start + 1 + (rest.length : Int) := by
          rw [hLength]
          omega
        rw [hEndIndex]
        exact hFinalEndCell
      · intro position hPosition
        have hLength : (bit :: rest).length = rest.length + 1 := by simp
        have hEndIndex :
            start + ((bit :: rest).length : Int) =
              start + 1 + (rest.length : Int) := by
          rw [hLength]
          omega
        have hRightBound :
            start + 1 + (rest.length : Int) < position := by
          rw [← hEndIndex]
          exact hPosition
        have hStartLtEnd :
            start < start + ((bit :: rest).length : Int) := by
          rw [hLength]
          omega
        have hNe : position ≠ cfg.head := by
          rw [hHead]
          omega
        calc
          final.tape position = next.tape position :=
            hFinalRight position hRightBound
          _ = cfg.tape position := by simp [next, hNe]

/--
A return-to-prefix scan starts at a known distance to the right of the
prefix cursor. It walks left across cells without that marker and stops on
the marked cell, entering locateDelimiter without modifying the tape.
-/
theorem VerifierConfiguration.run_returnToPrefix_reaches_locateDelimiter
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (distance : Nat)
    (hPhase : cfg.control.phase = VerifierPhase.returnToPrefix)
    (hHead : cfg.head = start + (distance : Int))
    (hCursor :
      (cfg.tape start).hasMarker M .prefixCursor = true)
    (hNoCursor : ∀ i, 0 < i → i ≤ distance →
      (cfg.tape (start + (i : Int))).hasMarker M .prefixCursor = false) :
    ∃ final,
      VerifierConfiguration.run M (distance + 1) cfg = final ∧
      final.control.phase = VerifierPhase.locateDelimiter ∧
      final.head = start ∧
      (∀ position, final.tape position = cfg.tape position) ∧
      (∀ i, i < distance + 1 →
        ∃ next, (VerifierConfiguration.run M i cfg).step M = some next) := by
  induction distance generalizing cfg start with
  | zero =>
      have hCursorAtHead :
          (cfg.tape cfg.head).hasMarker M .prefixCursor = true := by
        simpa [hHead] using hCursor
      let next : VerifierConfiguration q g :=
        { control := { cfg.control with phase := VerifierPhase.locateDelimiter }
          head := cfg.head
          tape := cfg.tape }
      have hCursorCell :
          ((cfg.tape cfg.head).toCell M).markers 0 = true := by
        simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.hasMarker, VerifierMarker.position] using hCursorAtHead
      have hCursorBit := hCursorCell
      simp only [VerifierTapeSymbol.toCell] at hCursorBit
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          VerifierTapeSymbol.toCell, VerifierTapeCell.hasMarker,
          VerifierMarker.position, hPhase, hCursorBit, next, moveHead]
        funext position
        by_cases hPosition : position = cfg.head
        · subst position
          simp [next]
        · simp [next, hPosition]
      refine ⟨next, ?_, ?_, ?_, ?_, ?_⟩
      · simp [VerifierConfiguration.run, hStep]
      · simp [next]
      · simp [next, hHead]
      · intro position
        rfl
      · intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            simp [List.length] at hi
  | succ distance ih =>
      have hNoCursorAtHead :
          (cfg.tape cfg.head).hasMarker M .prefixCursor = false := by
        simpa [hHead] using
          hNoCursor (Nat.succ distance) (by omega) (by omega)
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := start + (distance : Int)
          tape := cfg.tape }
      have hNoCursorCell :
          ((cfg.tape cfg.head).toCell M).markers 0 = false := by
        simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.hasMarker, VerifierMarker.position] using hNoCursorAtHead
      have hHeadInt :
          cfg.head = start + ((distance : Int) + 1) := by
        simpa [Nat.cast_add] using hHead
      have hNoCursorCellAtHead :
          (match cfg.tape (start + ((distance : Int) + 1)) with
            | .blank => VerifierTapeCell.defaultCell g
            | .inputZero => VerifierTapeCell.fromRaw g (some false) M.blankSymbol
            | .inputOne => VerifierTapeCell.fromRaw g (some true) M.blankSymbol
            | .data cell => cell).markers 0 = false := by
        simpa [VerifierTapeSymbol.toCell, hHeadInt] using hNoCursorCell
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (cfg.control, cfg.tape cfg.head, .left) := by
        simp [NTM.verifierControlProgram, VerifierTapeSymbol.toCell,
          VerifierTapeCell.hasMarker, VerifierMarker.position,
          hPhase, hHeadInt, hNoCursorCellAtHead]
      have hHeadMove :
          moveHead cfg.head .left = start + (distance : Int) := by
        simp [moveHead, hHeadInt]
        omega
      have hStep : cfg.step M = some next := by
        simp only [VerifierConfiguration.step, hProgram]
        apply congrArg some
        apply VerifierConfiguration.ext
        · rfl
        · simpa [next] using hHeadMove
        · intro position
          by_cases hPosition : position = cfg.head
          · subst position
            simp [next]
          · simp [next, hPosition]
      have hNextPhase : next.control.phase = VerifierPhase.returnToPrefix := by
        simp [next, hPhase]
      have hNextHead : next.head = start + (distance : Int) := by
        rfl
      have hCursorNext :
          (next.tape start).hasMarker M .prefixCursor = true := by
        simpa [next] using hCursor
      have hNoCursorNext :
          ∀ i, 0 < i → i ≤ distance →
            (next.tape (start + (i : Int))).hasMarker M .prefixCursor =
              false := by
        intro i hiPositive hiBound
        simpa [next] using hNoCursor i hiPositive (by omega)
      obtain ⟨final, hRunTail, hFinalPhase, hFinalHead,
          hFinalTape, hTailSteps⟩ :=
        ih next start hNextPhase hNextHead hCursorNext hNoCursorNext
      have hRunStep :
          VerifierConfiguration.run M (Nat.succ distance + 1) cfg =
            VerifierConfiguration.run M (distance + 1) next := by
        simp [VerifierConfiguration.run, hStep]
      have hSteps : ∀ i, i < Nat.succ distance + 1 →
          ∃ later, (VerifierConfiguration.run M i cfg).step M =
            some later := by
        intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            have hiTail : i < distance + 1 := by omega
            obtain ⟨later, hLater⟩ := hTailSteps i hiTail
            refine ⟨later, ?_⟩
            have hIndex : i + 1 = Nat.succ i := by omega
            have hRun :
                VerifierConfiguration.run M (Nat.succ i) cfg =
                  VerifierConfiguration.run M i next := by
              simp [VerifierConfiguration.run, hStep]
            rw [hRun]
            exact hLater
      refine ⟨final, ?_, ?_, ?_, ?_, hSteps⟩
      · rw [hRunStep]
        exact hRunTail
      · exact hFinalPhase
      · exact hFinalHead
      · intro position
        calc
          final.tape position = next.tape position := hFinalTape position
          _ = cfg.tape position := rfl

/--
A return-to-prefix-cursor scan starts at a known distance to the right of
the prefix cursor. It walks left without changing the tape and enters
.copyInput when it reaches the marked cell.
-/
theorem VerifierConfiguration.run_returnToPrefixCursor_reaches_copyInput
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (distance : Nat)
    (hPhase : cfg.control.phase = VerifierPhase.returnToPrefixCursor)
    (hHead : cfg.head = start + (distance : Int))
    (hCursor :
      (cfg.tape start).hasMarker M .prefixCursor = true)
    (hNoCursor : ∀ i, 0 < i → i ≤ distance →
      (cfg.tape (start + (i : Int))).hasMarker M .prefixCursor = false) :
    ∃ final,
      VerifierConfiguration.run M (distance + 1) cfg = final ∧
      final.control.phase = VerifierPhase.copyInput ∧
      final.head = start ∧
      (∀ position, final.tape position = cfg.tape position) ∧
      (∀ i, i < distance + 1 →
        ∃ next, (VerifierConfiguration.run M i cfg).step M = some next) := by
  induction distance generalizing cfg start with
  | zero =>
      have hCursorAtHead :
          (cfg.tape cfg.head).hasMarker M .prefixCursor = true := by
        simpa [hHead] using hCursor
      let next : VerifierConfiguration q g :=
        { control := { cfg.control with phase := VerifierPhase.copyInput }
          head := cfg.head
          tape := cfg.tape }
      have hCursorCell :
          ((cfg.tape cfg.head).toCell M).markers 0 = true := by
        simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.hasMarker, VerifierMarker.position] using hCursorAtHead
      have hCursorBit := hCursorCell
      simp only [VerifierTapeSymbol.toCell] at hCursorBit
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          VerifierTapeSymbol.toCell, VerifierTapeCell.hasMarker,
          VerifierMarker.position, hPhase, hCursorBit, next, moveHead]
        funext position
        by_cases hPosition : position = cfg.head
        · subst position
          simp [next]
        · simp [next, hPosition]
      refine ⟨next, ?_, ?_, ?_, ?_, ?_⟩
      · simp [VerifierConfiguration.run, hStep]
      · simp [next]
      · simp [next, hHead]
      · intro position
        rfl
      · intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            simp [List.length] at hi
  | succ distance ih =>
      have hNoCursorAtHead :
          (cfg.tape cfg.head).hasMarker M .prefixCursor = false := by
        simpa [hHead] using
          hNoCursor (Nat.succ distance) (by omega) (by omega)
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := start + (distance : Int)
          tape := cfg.tape }
      have hNoCursorCell :
          ((cfg.tape cfg.head).toCell M).markers 0 = false := by
        simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.hasMarker, VerifierMarker.position] using hNoCursorAtHead
      have hHeadInt :
          cfg.head = start + ((distance : Int) + 1) := by
        simpa [Nat.cast_add] using hHead
      have hNoCursorCellAtHead :
          (match cfg.tape (start + ((distance : Int) + 1)) with
            | .blank => VerifierTapeCell.defaultCell g
            | .inputZero => VerifierTapeCell.fromRaw g (some false) M.blankSymbol
            | .inputOne => VerifierTapeCell.fromRaw g (some true) M.blankSymbol
            | .data cell => cell).markers 0 = false := by
        simpa [VerifierTapeSymbol.toCell, hHeadInt] using hNoCursorCell
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (cfg.control, cfg.tape cfg.head, .left) := by
        simp [NTM.verifierControlProgram, VerifierTapeSymbol.toCell,
          VerifierTapeCell.hasMarker, VerifierMarker.position,
          hPhase, hHeadInt, hNoCursorCellAtHead]
      have hHeadMove :
          moveHead cfg.head .left = start + (distance : Int) := by
        simp [moveHead, hHeadInt]
        omega
      have hStep : cfg.step M = some next := by
        simp only [VerifierConfiguration.step, hProgram]
        apply congrArg some
        apply VerifierConfiguration.ext
        · rfl
        · simpa [next] using hHeadMove
        · intro position
          by_cases hPosition : position = cfg.head
          · subst position
            simp [next]
          · simp [next, hPosition]
      have hNextPhase : next.control.phase = VerifierPhase.returnToPrefixCursor := by
        simp [next, hPhase]
      have hNextHead : next.head = start + (distance : Int) := by
        rfl
      have hCursorNext :
          (next.tape start).hasMarker M .prefixCursor = true := by
        simpa [next] using hCursor
      have hNoCursorNext :
          ∀ i, 0 < i → i ≤ distance →
            (next.tape (start + (i : Int))).hasMarker M .prefixCursor =
              false := by
        intro i hiPositive hiBound
        simpa [next] using hNoCursor i hiPositive (by omega)
      obtain ⟨final, hRunTail, hFinalPhase, hFinalHead,
          hFinalTape, hTailSteps⟩ :=
        ih next start hNextPhase hNextHead hCursorNext hNoCursorNext
      have hRunStep :
          VerifierConfiguration.run M (Nat.succ distance + 1) cfg =
            VerifierConfiguration.run M (distance + 1) next := by
        simp [VerifierConfiguration.run, hStep]
      have hSteps : ∀ i, i < Nat.succ distance + 1 →
          ∃ later, (VerifierConfiguration.run M i cfg).step M =
            some later := by
        intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            have hiTail : i < distance + 1 := by omega
            obtain ⟨later, hLater⟩ := hTailSteps i hiTail
            refine ⟨later, ?_⟩
            have hIndex : i + 1 = Nat.succ i := by omega
            have hRun :
                VerifierConfiguration.run M (Nat.succ i) cfg =
                  VerifierConfiguration.run M i next := by
              simp [VerifierConfiguration.run, hStep]
            rw [hRun]
            exact hLater
      refine ⟨final, ?_, ?_, ?_, ?_, hSteps⟩
      · rw [hRunStep]
        exact hRunTail
      · exact hFinalPhase
      · exact hFinalHead
      · intro position
        calc
          final.tape position = next.tape position := hFinalTape position
          _ = cfg.tape position := rfl

/--
The rightward seekDataCursor scan reaches the unique dataCursor marker.
It takes exactly distance + 1 steps, does not alter the tape, and enters
.copyDataBit while the control head remains on the marker cell.
-/
theorem VerifierConfiguration.run_seekDataCursor_reaches_copyDataBit
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (distance : Nat)
    (hPhase : cfg.control.phase = VerifierPhase.seekDataCursor)
    (hHead : cfg.head = start)
    (hDataCursor :
      (cfg.tape (start + (distance : Int))).hasMarker M .dataCursor = true)
    (hNoDataCursor : ∀ i, i < distance →
      (cfg.tape (start + (i : Int))).hasMarker M .dataCursor = false) :
    ∃ final,
      VerifierConfiguration.run M (distance + 1) cfg = final ∧
      final.control.phase = VerifierPhase.copyDataBit ∧
      final.head = start + (distance : Int) ∧
      (∀ position, final.tape position = cfg.tape position) ∧
      (∀ i, i < distance + 1 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next) := by
  induction distance generalizing cfg start with
  | zero =>
      have hDataCursorAtHead :
          (cfg.tape cfg.head).hasMarker M .dataCursor = true := by
        simpa [hHead] using hDataCursor
      let next : VerifierConfiguration q g :=
        { control := { cfg.control with phase := VerifierPhase.copyDataBit }
          head := cfg.head
          tape := cfg.tape }
      have hDataCursorCell :
          ((cfg.tape cfg.head).toCell M).hasMarker .dataCursor = true := by
        simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using
          hDataCursorAtHead
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some ({ cfg.control with phase := VerifierPhase.copyDataBit },
              cfg.tape cfg.head, .stay) := by
        simp [NTM.verifierControlProgram, hPhase, hDataCursorCell]
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, hProgram, next, moveHead]
        funext position
        by_cases hPosition : position = cfg.head
        · subst position
          simp [next]
        · simp [next, hPosition]
      have hRun :
          VerifierConfiguration.run M 1 cfg = next := by
        simp [VerifierConfiguration.run, hStep]
      refine ⟨next, ?_, ?_, ?_, ?_, ?_⟩
      · exact hRun
      · simp [next]
      · simp [next, hHead]
      · intro position
        rfl
      · intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            omega
  | succ distance ih =>
      have hNoDataCursorAtHead :
          (cfg.tape cfg.head).hasMarker M .dataCursor = false := by
        simpa [hHead] using hNoDataCursor 0 (by omega)
      have hNoDataCursorCell :
          ((cfg.tape cfg.head).toCell M).hasMarker .dataCursor = false := by
        simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using
          hNoDataCursorAtHead
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := start + 1
          tape := cfg.tape }
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (cfg.control, cfg.tape cfg.head, .right) := by
        simp [NTM.verifierControlProgram, hPhase, hNoDataCursorCell]
      have hStep : cfg.step M = some next := by
        simp only [VerifierConfiguration.step, hProgram]
        apply congrArg some
        apply VerifierConfiguration.ext
        · rfl
        · simp [next, hHead, moveHead]
        · intro position
          by_cases hPosition : position = cfg.head
          · subst position
            simp [next]
          · simp [next, hPosition]
      have hNextPhase :
          next.control.phase = VerifierPhase.seekDataCursor := by
        simp [next, hPhase]
      have hNextHead : next.head = start + 1 := by
        rfl
      have hTargetIndex :
          start + 1 + (distance : Int) =
            start + (Nat.succ distance : Int) := by
        omega
      have hTargetPosition :
          start + 1 + (distance : Int) ≠ cfg.head := by
        rw [hHead]
        omega
      have hDataCursorNext :
          (next.tape (start + 1 + (distance : Int))).hasMarker
              M .dataCursor = true := by
        calc
          (next.tape (start + 1 + (distance : Int))).hasMarker
              M .dataCursor =
            (cfg.tape (start + 1 + (distance : Int))).hasMarker
              M .dataCursor := by
                simp [next]
          _ = (cfg.tape (start + (Nat.succ distance : Int))).hasMarker
                M .dataCursor := by rw [hTargetIndex]
          _ = true := hDataCursor
      have hNoDataCursorNext :
          ∀ i, i < distance →
            (next.tape (start + 1 + (i : Int))).hasMarker
              M .dataCursor = false := by
        intro i hi
        have hIndex :
            start + 1 + (i : Int) =
              start + (Nat.succ i : Int) := by omega
        have hPosition :
            start + 1 + (i : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        calc
          (next.tape (start + 1 + (i : Int))).hasMarker
              M .dataCursor =
            (cfg.tape (start + 1 + (i : Int))).hasMarker
              M .dataCursor := by simp [next]
          _ = (cfg.tape (start + (Nat.succ i : Int))).hasMarker
                M .dataCursor := by rw [hIndex]
          _ = false := hNoDataCursor (Nat.succ i) (by omega)
      obtain ⟨final, hRunTail, hFinalPhase, hFinalHead,
          hFinalTape, hTailSteps⟩ :=
        ih next (start + 1) hNextPhase hNextHead
          hDataCursorNext hNoDataCursorNext
      have hRunStep :
          VerifierConfiguration.run M (Nat.succ distance + 1) cfg =
            VerifierConfiguration.run M (distance + 1) next := by
        simp [VerifierConfiguration.run, hStep]
      have hSteps :
          ∀ i, i < Nat.succ distance + 1 →
            ∃ later,
              (VerifierConfiguration.run M i cfg).step M = some later := by
        intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            have hiTail : i < distance + 1 := by omega
            obtain ⟨later, hLater⟩ := hTailSteps i hiTail
            refine ⟨later, ?_⟩
            have hRun :
                VerifierConfiguration.run M (Nat.succ i) cfg =
                  VerifierConfiguration.run M i next := by
              simp [VerifierConfiguration.run, hStep]
            rw [hRun]
            exact hLater
      refine ⟨final, ?_, ?_, ?_, ?_, hSteps⟩
      · rw [hRunStep]
        exact hRunTail
      · exact hFinalPhase
      · calc
          final.head = (start + 1) + (distance : Int) := hFinalHead
          _ = start + (Nat.succ distance : Int) := by omega
      · intro position
        calc
          final.tape position = next.tape position := hFinalTape position
          _ = cfg.tape position := rfl

/--
Scan right from the first witness cell to the unique data cursor. Every
intermediate transition leaves the tape unchanged; at the cursor the
verifier removes dataCursor, creates the unique rawCursor, and enters
.readCertificateBlock. The scan takes exactly distance + 1 transitions.
-/
theorem VerifierConfiguration.run_seekDataCursorForWitness_reaches_readCertificateBlock
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (distance : Nat)
    (hPhase : cfg.control.phase = .seekDataCursorForWitness)
    (hHead : cfg.head = start)
    (hDataCursor :
      cfg.uniqueMarkerAt M .dataCursor (start + (distance : Int)))
    (hNoDataCursor : ∀ i, i < distance →
      (cfg.tape (start + (i : Int))).hasMarker M .dataCursor = false)
    (hRawCursorAbsent : ∀ position,
      (cfg.tape position).hasMarker M .rawCursor = false) :
    ∃ final,
      VerifierConfiguration.run M (distance + 1) cfg = final ∧
      final.control.phase = .readCertificateBlock ∧
      final.head = start + (distance : Int) ∧
      (∀ i, i ≤ distance →
        (VerifierConfiguration.run M i cfg).control.phase =
          VerifierPhase.seekDataCursorForWitness) ∧
      final.uniqueMarkerAt M .rawCursor (start + (distance : Int)) ∧
      (∀ position,
        (final.tape position).hasMarker M .dataCursor = false) ∧
      (∀ position,
        (final.tape position).hasMarker M .origin =
          (cfg.tape position).hasMarker M .origin) ∧
      (∀ position,
        (final.tape position).hasMarker M .workHead =
          (cfg.tape position).hasMarker M .workHead) ∧
      (∀ i, i < distance + 1 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next) ∧
      (∀ position,
        (final.tape position).rawValue = (cfg.tape position).rawValue) ∧
      (∀ position,
        (final.tape position).workValue M =
          (cfg.tape position).workValue M) := by
  induction distance generalizing cfg start with
  | zero =>
      rcases hDataCursor with ⟨hDataAt, hDataUnique⟩
      have hDataCursorAtHead :
          (cfg.tape cfg.head).hasMarker M .dataCursor = true := by
        simpa [VerifierConfiguration.markerAt, hHead] using hDataAt
      have hDataCursorUniqueAtHead :
          ∀ position, (cfg.tape position).hasMarker M .dataCursor = true →
            position = cfg.head := by
        intro position hMarker
        have hMarkerAt :
            cfg.markerAt M .dataCursor position := by
          simpa [VerifierConfiguration.markerAt] using hMarker
        have hPosition := hDataUnique position hMarkerAt
        calc
          position = start + (0 : Int) := hPosition
          _ = start := by simp
          _ = cfg.head := hHead.symm
      obtain ⟨next, hStep, hNextPhase, hNextHead, hRawUnique,
          hDataGone, hOriginPreserved, hWorkHeadPreserved,
          hRawValuePreserved, hWorkValuePreserved⟩ :=
        VerifierConfiguration.step_seekDataCursorForWitness
          M cfg hPhase hDataCursorAtHead hDataCursorUniqueAtHead
          hRawCursorAbsent
      have hRun :
          VerifierConfiguration.run M 1 cfg = next := by
        simp [VerifierConfiguration.run, hStep]
      have hRawUniqueAtStart :
          next.uniqueMarkerAt M .rawCursor (start + (0 : Int)) := by
        simpa [hHead] using hRawUnique
      refine ⟨next, ?_, hNextPhase, ?_, ?_, hRawUniqueAtStart,
        hDataGone, hOriginPreserved, hWorkHeadPreserved, ?_,
        hRawValuePreserved, hWorkValuePreserved⟩
      · exact hRun
      · simpa [hHead] using hNextHead
      · intro i hi
        have hIndex : i = 0 := by omega
        subst i
        simpa [VerifierConfiguration.run] using hPhase
      · intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            omega
  | succ distance ih =>
      have hNoDataCursorAtHead :
          (cfg.tape cfg.head).hasMarker M .dataCursor = false := by
        simpa [hHead] using hNoDataCursor 0 (by omega)
      have hNoDataCursorCell :
          ((cfg.tape cfg.head).toCell M).hasMarker .dataCursor = false := by
        simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using
          hNoDataCursorAtHead
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := start + 1
          tape := cfg.tape }
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (cfg.control, cfg.tape cfg.head, .right) := by
        simp [NTM.verifierControlProgram, hPhase, hNoDataCursorCell]
      have hStep : cfg.step M = some next := by
        simp only [VerifierConfiguration.step, hProgram]
        apply congrArg some
        apply VerifierConfiguration.ext
        · rfl
        · simp [next, hHead, moveHead]
        · intro position
          by_cases hPosition : position = cfg.head
          · subst position
            simp [next]
          · simp [next, hPosition]
      have hNextPhase :
          next.control.phase = VerifierPhase.seekDataCursorForWitness := by
        simp [next, hPhase]
      have hNextHead : next.head = start + 1 := by
        rfl
      have hTargetIndex :
          start + 1 + (distance : Int) =
            start + (Nat.succ distance : Int) := by
        omega
      rcases hDataCursor with ⟨hDataAt, hDataUnique⟩
      have hDataAtEquation :
          (cfg.tape (start + (Nat.succ distance : Int))).hasMarker
            M .dataCursor = true := by
        change cfg.markerAt M .dataCursor
          (start + (Nat.succ distance : Int)) at hDataAt
        exact hDataAt
      have hDataCursorNext :
          next.uniqueMarkerAt M .dataCursor
            (start + 1 + (distance : Int)) := by
        rw [hTargetIndex]
        unfold VerifierConfiguration.uniqueMarkerAt
          VerifierConfiguration.markerAt
        constructor
        · simpa [next] using hDataAtEquation
        · intro position hMarker
          have hCfgMarker :
              (cfg.tape position).hasMarker M .dataCursor = true := by
            simpa [next] using hMarker
          have hCfgMarkerAt : cfg.markerAt M .dataCursor position := by
            change (cfg.tape position).hasMarker M .dataCursor = true
            exact hCfgMarker
          exact hDataUnique position hCfgMarkerAt
      have hNoDataCursorNext :
          ∀ i, i < distance →
            (next.tape (start + 1 + (i : Int))).hasMarker
              M .dataCursor = false := by
        intro i hi
        have hIndex :
            start + 1 + (i : Int) =
              start + (Nat.succ i : Int) := by omega
        rw [hIndex]
        simpa [next] using hNoDataCursor (Nat.succ i) (by omega)
      have hRawCursorAbsentNext :
          ∀ position, (next.tape position).hasMarker M .rawCursor = false := by
        intro position
        simpa [next] using hRawCursorAbsent position
      obtain ⟨final, hRunTail, hFinalPhase, hFinalHead,
          hTailPhases, hTailRawUnique, hFinalDataGone,
          hTailOriginPreserved, hTailWorkHeadPreserved,
          hTailSteps, hTailRawValuePreserved,
          hTailWorkValuePreserved⟩ :=
        ih next (start + 1) hNextPhase hNextHead
          hDataCursorNext hNoDataCursorNext hRawCursorAbsentNext
      have hRunStep :
          VerifierConfiguration.run M (Nat.succ distance + 1) cfg =
            VerifierConfiguration.run M (distance + 1) next := by
        simp [VerifierConfiguration.run, hStep]
      have hSteps :
          ∀ i, i < Nat.succ distance + 1 →
            ∃ later,
              (VerifierConfiguration.run M i cfg).step M = some later := by
        intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            have hiTail : i < distance + 1 := by omega
            obtain ⟨later, hLater⟩ := hTailSteps i hiTail
            refine ⟨later, ?_⟩
            have hRun :
                VerifierConfiguration.run M (Nat.succ i) cfg =
                  VerifierConfiguration.run M i next := by
              simp [VerifierConfiguration.run, hStep]
            rw [hRun]
            exact hLater
      have hFinalRawUnique :
          final.uniqueMarkerAt M .rawCursor
            (start + (Nat.succ distance : Int)) := by
        rw [← hTargetIndex]
        exact hTailRawUnique
      have hFinalOriginPreserved :
          ∀ position,
            (final.tape position).hasMarker M .origin =
              (cfg.tape position).hasMarker M .origin := by
        intro position
        calc
          (final.tape position).hasMarker M .origin =
              (next.tape position).hasMarker M .origin :=
            hTailOriginPreserved position
          _ = (cfg.tape position).hasMarker M .origin := rfl
      have hFinalWorkHeadPreserved :
          ∀ position,
            (final.tape position).hasMarker M .workHead =
              (cfg.tape position).hasMarker M .workHead := by
        intro position
        calc
          (final.tape position).hasMarker M .workHead =
              (next.tape position).hasMarker M .workHead :=
            hTailWorkHeadPreserved position
          _ = (cfg.tape position).hasMarker M .workHead := rfl
      have hFinalRawValuePreserved :
          ∀ position,
            (final.tape position).rawValue = (cfg.tape position).rawValue := by
        intro position
        calc
          (final.tape position).rawValue =
              (next.tape position).rawValue :=
            hTailRawValuePreserved position
          _ = (cfg.tape position).rawValue := rfl
      have hFinalWorkValuePreserved :
          ∀ position,
            (final.tape position).workValue M =
              (cfg.tape position).workValue M := by
        intro position
        calc
          (final.tape position).workValue M =
              (next.tape position).workValue M :=
            hTailWorkValuePreserved position
          _ = (cfg.tape position).workValue M := rfl
      have hPrefixPhases :
          ∀ i, i ≤ Nat.succ distance →
            (VerifierConfiguration.run M i cfg).control.phase =
              VerifierPhase.seekDataCursorForWitness := by
        intro i hi
        cases i with
        | zero =>
            simpa [VerifierConfiguration.run] using hPhase
        | succ i =>
            have hIndex : i ≤ distance := by omega
            have hRun :
                VerifierConfiguration.run M (i + 1) cfg =
                  VerifierConfiguration.run M i next := by
              simp [VerifierConfiguration.run, hStep]
            rw [hRun]
            exact hTailPhases i hIndex
      refine ⟨final, ?_, hFinalPhase, ?_, hPrefixPhases,
        hFinalRawUnique, hFinalDataGone, hFinalOriginPreserved,
        hFinalWorkHeadPreserved, hSteps, hFinalRawValuePreserved,
        hFinalWorkValuePreserved⟩
      · rw [hRunStep]
        exact hRunTail
      · calc
          final.head = (start + 1) + (distance : Int) := hFinalHead
          _ = start + (Nat.succ distance : Int) := by omega

/--
Reading the raw cursor through the seekDataCursorForWitness scan preserves
the initial block accumulator all the way to the first
.readCertificateBlock configuration.
-/
theorem VerifierConfiguration.run_seekDataCursorForWitness_preserves_initialBlockAccumulator
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (distance : Nat)
    (hPhase : cfg.control.phase = .seekDataCursorForWitness)
    (hHead : cfg.head = start)
    (hDataCursor :
      cfg.uniqueMarkerAt M .dataCursor (start + (distance : Int)))
    (hNoDataCursor : ∀ i, i < distance →
      (cfg.tape (start + (i : Int))).hasMarker M .dataCursor = false)
    (hRawCursorAbsent : ∀ position,
      (cfg.tape position).hasMarker M .rawCursor = false)
    (hPristine :
      VerifierControlState.initialBlockAccumulator M cfg.control) :
    VerifierControlState.initialBlockAccumulator M
      (VerifierConfiguration.run M (distance + 1) cfg).control := by
  obtain ⟨final, hRun, hFinalPhase, hFinalHead, hPrefixPhases,
      hRawUnique, hDataGone, hOriginPreserved, hWorkHeadPreserved,
      hSteps, hRawValuePreserved, _hWorkValuePreserved⟩ :=
    VerifierConfiguration.run_seekDataCursorForWitness_reaches_readCertificateBlock
      M cfg start distance hPhase hHead hDataCursor
      hNoDataCursor hRawCursorAbsent
  have hAllPhases : ∀ i, i < distance + 1 →
      VerifierPhase.beforeFirstCertificateRead
        (VerifierConfiguration.run M i cfg).control.phase := by
    intro i hi
    have hBound : i ≤ distance := by omega
    simpa [VerifierPhase.beforeFirstCertificateRead,
      hPrefixPhases i hBound]
  exact VerifierConfiguration.run_preserves_initialBlockAccumulator
    M (distance + 1) cfg hPristine hAllPhases hSteps

/--
One complete nonterminal .copyInput cycle copies one raw instance bit to the
work track, advances prefixCursor and dataCursor by one cell, and returns to
.copyInput. If N = tailLength + 1 is the instance length, the cycle takes
exactly 2N + 5 = 2 * tailLength + 7 transitions.
-/
theorem VerifierConfiguration.run_copyInput_singleBit_cycle
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (tailLength : Nat) (bit : Bool)
    (hPhase : cfg.control.phase = .copyInput)
    (hHead : cfg.head = start)
    (hPrefixEnd :
      (cfg.tape start).hasMarker M .prefixEnd = false)
    (hPrefixCursor :
      (cfg.tape start).hasMarker M .prefixCursor = true)
    (hPrefixCursorUnique :
      ∀ position, (cfg.tape position).hasMarker M .prefixCursor = true →
        position = start)
    (hDataCursor :
      (cfg.tape (start + ((tailLength + 2 : Nat) : Int))).hasMarker
        M .dataCursor = true)
    (hDataCursorUnique :
      ∀ position, (cfg.tape position).hasMarker M .dataCursor = true →
        position = start + ((tailLength + 2 : Nat) : Int))
    (hRawBit :
      (cfg.tape (start + ((tailLength + 2 : Nat) : Int))).rawValue =
        some bit) :
    ∃ final,
      VerifierConfiguration.run M (2 * tailLength + 7) cfg = final ∧
      final.control.phase = .copyInput ∧
      final.head = start + 1 ∧
      final.uniqueMarkerAt M .prefixCursor (start + 1) ∧
      final.uniqueMarkerAt M .dataCursor
        (start + ((tailLength + 3 : Nat) : Int)) ∧
      (final.tape (start + ((tailLength + 2 : Nat) : Int))).rawValue =
        some bit ∧
      (final.tape (start + ((tailLength + 2 : Nat) : Int))).workValue M =
        M.encodeBit bit ∧
      (∀ position,
        start + ((tailLength + 2 : Nat) : Int) < position →
          (final.tape position).rawValue = (cfg.tape position).rawValue) ∧
      (∀ position,
        position < start + ((tailLength + 2 : Nat) : Int) →
          (final.tape position).workValue M =
            (cfg.tape position).workValue M) ∧
      (∀ position,
        start + ((tailLength + 2 : Nat) : Int) < position →
          (final.tape position).workValue M =
            (cfg.tape position).workValue M) ∧
      (∀ position,
        (final.tape position).hasMarker M .prefixEnd =
          (cfg.tape position).hasMarker M .prefixEnd) ∧
      (∀ position,
        (final.tape position).hasMarker M .rawCursor =
          (cfg.tape position).hasMarker M .rawCursor) ∧
      (∀ position,
        (final.tape position).hasMarker M .origin =
          (cfg.tape position).hasMarker M .origin) ∧
      (∀ position,
        (final.tape position).hasMarker M .workHead =
          (cfg.tape position).hasMarker M .workHead) ∧
      (∀ i, i < 2 * tailLength + 7 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next) := by
  let dataPosition : Int :=
    start + ((tailLength + 2 : Nat) : Int)

  -- Move prefixCursor one cell right.
  obtain ⟨cfg₁, hStep₁, hPhase₁, hHead₁, hTapeOther₁,
      hPrefixAbsent₁, hPrefixFacts₁⟩ :=
    VerifierConfiguration.step_copyInput_clearPrefixCursor
      M cfg hPhase
      (by simpa [hHead] using hPrefixEnd)
      (by simpa [hHead] using hPrefixCursor)
      (by
        intro position hMarker
        calc
          position = start := hPrefixCursorUnique position hMarker
          _ = cfg.head := hHead.symm)
  rcases hPrefixFacts₁ with ⟨hOther₁, hWorkTrack₁⟩
  have hHead₁' : cfg₁.head = start + 1 := by
    calc
      cfg₁.head = moveHead cfg.head .right := hHead₁
      _ = moveHead start .right := by rw [hHead]
      _ = start + 1 := by simp [moveHead]

  obtain ⟨cfg₂, hStep₂, hPhase₂, hHead₂, hPrefixUnique₂,
      hTapeOther₂, hPrefixFacts₂⟩ :=
    VerifierConfiguration.step_advancePrefixCursor_setPrefixCursor
      M cfg₁ hPhase₁ hPrefixAbsent₁
  rcases hPrefixFacts₂ with ⟨hOther₂, hWorkTrack₂⟩
  have hHead₂' : cfg₂.head = start + 2 := by
    calc
      cfg₂.head = moveHead cfg₁.head .right := hHead₂
      _ = moveHead (start + 1) .right := by rw [hHead₁']
      _ = start + 2 := by
        simp [moveHead]
        omega

  rcases hPrefixUnique₂ with ⟨hPrefixAt₂, hPrefixUniqueAt₂⟩
  have hPrefixAtNew :
      (cfg₂.tape (start + 1)).hasMarker M .prefixCursor = true := by
    simpa [VerifierConfiguration.markerAt, hHead₁'] using hPrefixAt₂
  have hPrefixUniqueNew :
      ∀ position,
        (cfg₂.tape position).hasMarker M .prefixCursor = true →
          position = start + 1 := by
    intro position hMarker
    have hMarkerAt : cfg₂.markerAt M .prefixCursor position := by
      simpa [VerifierConfiguration.markerAt] using hMarker
    have hPosition := hPrefixUniqueAt₂ position hMarkerAt
    simpa [hHead₁'] using hPosition

  -- The prefix-cursor writes preserve the unique data cursor and raw bit.
  have hDataPositionNeHead₁ : dataPosition ≠ cfg.head := by
    rw [hHead]
    dsimp [dataPosition]
    omega
  have hDataPositionNeHead₂ : dataPosition ≠ cfg₁.head := by
    rw [hHead₁']
    dsimp [dataPosition]
    omega
  have hDataAt₂ :
      (cfg₂.tape dataPosition).hasMarker M .dataCursor = true := by
    calc
      (cfg₂.tape dataPosition).hasMarker M .dataCursor =
          (cfg₁.tape dataPosition).hasMarker M .dataCursor :=
        hOther₂ .dataCursor (by decide) dataPosition
      _ = (cfg.tape dataPosition).hasMarker M .dataCursor :=
        hOther₁ .dataCursor (by decide) dataPosition
      _ = true := by simpa [dataPosition] using hDataCursor
  have hRawAt₂ :
      (cfg₂.tape dataPosition).rawValue = some bit := by
    calc
      (cfg₂.tape dataPosition).rawValue =
          (cfg₁.tape dataPosition).rawValue := by
            rw [hTapeOther₂ dataPosition hDataPositionNeHead₂]
      _ = (cfg.tape dataPosition).rawValue := by
            rw [hTapeOther₁ dataPosition hDataPositionNeHead₁]
      _ = some bit := by simpa [dataPosition] using hRawBit
  have hDataUnique₂ :
      ∀ position, (cfg₂.tape position).hasMarker M .dataCursor = true →
        position = dataPosition := by
    intro position hMarker
    have hOriginal :
        (cfg.tape position).hasMarker M .dataCursor = true := by
      calc
        (cfg.tape position).hasMarker M .dataCursor =
            (cfg₁.tape position).hasMarker M .dataCursor :=
          (hOther₁ .dataCursor (by decide) position).symm
        _ = (cfg₂.tape position).hasMarker M .dataCursor :=
          (hOther₂ .dataCursor (by decide) position).symm
        _ = true := hMarker
    exact hDataCursorUnique position hOriginal

  -- Search right from start + 2 to the unique data cursor.
  have hSeekHead : cfg₂.head = start + 2 := hHead₂'
  have hNoDataCursor :
      ∀ i, i < tailLength →
        (cfg₂.tape (start + 2 + (i : Int))).hasMarker
          M .dataCursor = false := by
    intro i hi
    have hPositionNe :
        start + 2 + (i : Int) ≠ dataPosition := by
      dsimp [dataPosition]
      omega
    by_cases hMarker :
        (cfg₂.tape (start + 2 + (i : Int))).hasMarker M .dataCursor = true
    · have hPosition :=
        hDataUnique₂ (start + 2 + (i : Int)) hMarker
      exact False.elim (hPositionNe hPosition)
    · cases hValue :
        (cfg₂.tape (start + 2 + (i : Int))).hasMarker M .dataCursor with
      | false => simpa using hValue
      | true => exact False.elim (hMarker hValue)

  obtain ⟨cfg₃, hSeekRun, hCopyDataPhase, hSeekHead,
      hSeekTape, hSeekSteps⟩ :=
    VerifierConfiguration.run_seekDataCursor_reaches_copyDataBit
      M cfg₂ (start + 2) tailLength hPhase₂ hSeekHead
      (by
        have hIndex :
            start + 2 + (tailLength : Int) = dataPosition := by
          dsimp [dataPosition]
          omega
        simpa [hIndex] using hDataAt₂)
      hNoDataCursor
  have hDataPositionAtHead₃ : cfg₃.head = dataPosition := by
    calc
      cfg₃.head = start + 2 + (tailLength : Int) := hSeekHead
      _ = dataPosition := by
        dsimp [dataPosition]
        omega
  have hDataAtHead₃ :
      (cfg₃.tape cfg₃.head).hasMarker M .dataCursor = true := by
    rw [hDataPositionAtHead₃]
    calc
      (cfg₃.tape dataPosition).hasMarker M .dataCursor =
          (cfg₂.tape dataPosition).hasMarker M .dataCursor := by
            rw [hSeekTape]
      _ = true := hDataAt₂
  have hDataUnique₃ :
      ∀ position, (cfg₃.tape position).hasMarker M .dataCursor = true →
        position = cfg₃.head := by
    intro position hMarker
    have hOriginal :
        (cfg₂.tape position).hasMarker M .dataCursor = true := by
      rw [← hSeekTape position]
      exact hMarker
    have hPosition := hDataUnique₂ position hOriginal
    rw [hDataPositionAtHead₃]
    exact hPosition

  -- Copy the selected raw bit onto the work track and clear dataCursor.
  have hRawAtHead₃ :
      (cfg₃.tape cfg₃.head).rawValue = some bit := by
    rw [hDataPositionAtHead₃]
    calc
      (cfg₃.tape dataPosition).rawValue =
          (cfg₂.tape dataPosition).rawValue := by rw [hSeekTape]
      _ = some bit := hRawAt₂
  obtain ⟨cfg₄, hCopyStep, hAdvanceDataPhase, hCopyHead,
      hRawCopied, hWorkCopied, hDataCursorCleared,
      hDataCursorAbsent₄, hCopyTrackFacts⟩ :=
    VerifierConfiguration.step_copyDataBit_advanceDataCursor
      M cfg₃ bit hCopyDataPhase hRawAtHead₃
      hDataAtHead₃ hDataUnique₃
  rcases hCopyTrackFacts with ⟨hCopyOther, hCopyTapeOther⟩
  have hHead₄Data : cfg₄.head = dataPosition + 1 := by
    calc
      cfg₄.head = moveHead cfg₃.head .right := hCopyHead
      _ = moveHead dataPosition .right := by rw [hDataPositionAtHead₃]
      _ = dataPosition + 1 := by simp [moveHead]

  -- Restore dataCursor one cell to the right of the copied bit.
  obtain ⟨cfg₅, hAdvanceStep, hReturnPhase, hAdvanceHead,
      hDataUnique₅, hAdvanceTapeOther, hAdvanceTrackFacts⟩ :=
    VerifierConfiguration.step_advanceDataCursor_restoreDataCursor
      M cfg₄ hAdvanceDataPhase hDataCursorAbsent₄
  rcases hAdvanceTrackFacts with
    ⟨hAdvanceOther, hAdvanceRawHead, hAdvanceWorkHead⟩
  have hHead₅Data : cfg₅.head = dataPosition := by
    calc
      cfg₅.head = moveHead cfg₄.head .left := hAdvanceHead
      _ = moveHead (dataPosition + 1) .left := by rw [hHead₄Data]
      _ = dataPosition := by simp [moveHead]

  -- The new prefixCursor is still unique after both data-cursor writes.
  have hPrefixTrack₅ :
      ∀ position,
        (cfg₅.tape position).hasMarker M .prefixCursor =
          (cfg₂.tape position).hasMarker M .prefixCursor := by
    intro position
    calc
      (cfg₅.tape position).hasMarker M .prefixCursor =
          (cfg₄.tape position).hasMarker M .prefixCursor :=
        hAdvanceOther .prefixCursor (by decide) position
      _ = (cfg₃.tape position).hasMarker M .prefixCursor :=
        hCopyOther .prefixCursor (by decide) position
      _ = (cfg₂.tape position).hasMarker M .prefixCursor := by
        rw [hSeekTape position]
  have hPrefixAt₅ :
      (cfg₅.tape (start + 1)).hasMarker M .prefixCursor = true := by
    rw [hPrefixTrack₅]
    exact hPrefixAtNew
  have hPrefixUnique₅ :
      ∀ position,
        (cfg₅.tape position).hasMarker M .prefixCursor = true →
          position = start + 1 := by
    intro position hMarker
    have hMarker₂ :
        (cfg₂.tape position).hasMarker M .prefixCursor = true := by
      rw [← hPrefixTrack₅ position]
      exact hMarker
    exact hPrefixUniqueNew position hMarker₂
  have hNoPrefixCursor₅ :
      ∀ i, 0 < i → i ≤ tailLength + 1 →
        (cfg₅.tape (start + 1 + (i : Int))).hasMarker
          M .prefixCursor = false := by
    intro i hiPositive hiBound
    have hPositionNe : start + 1 + (i : Int) ≠ start + 1 := by
      omega
    have hNo₂ :
        (cfg₂.tape (start + 1 + (i : Int))).hasMarker
          M .prefixCursor = false := by
      by_cases hMarker :
          (cfg₂.tape (start + 1 + (i : Int))).hasMarker
            M .prefixCursor = true
      · have hPosition :=
          hPrefixUniqueNew (start + 1 + (i : Int)) hMarker
        exact False.elim (hPositionNe hPosition)
      · cases hValue :
          (cfg₂.tape (start + 1 + (i : Int))).hasMarker
            M .prefixCursor with
        | false => simpa using hValue
        | true => exact False.elim (hMarker hValue)
    calc
      (cfg₅.tape (start + 1 + (i : Int))).hasMarker
          M .prefixCursor =
        (cfg₂.tape (start + 1 + (i : Int))).hasMarker
          M .prefixCursor := hPrefixTrack₅ (start + 1 + (i : Int))
      _ = false := hNo₂

  -- Return left to the newly advanced prefixCursor.
  have hReturnHead :
      cfg₅.head = start + 1 + ((tailLength + 1 : Nat) : Int) := by
    rw [hHead₅Data]
    dsimp [dataPosition]
    omega
  obtain ⟨final, hReturnRun, hFinalPhase, hFinalHead,
      hReturnTape, hReturnSteps⟩ :=
    VerifierConfiguration.run_returnToPrefixCursor_reaches_copyInput
      M cfg₅ (start + 1) (tailLength + 1)
      hReturnPhase hReturnHead hPrefixAt₅ hNoPrefixCursor₅

  have hFinalPrefixUnique :
      final.uniqueMarkerAt M .prefixCursor (start + 1) := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · rw [hReturnTape (start + 1)]
      exact hPrefixAt₅
    · intro position hMarker
      rw [hReturnTape position] at hMarker
      exact hPrefixUnique₅ position hMarker

  rcases hDataUnique₅ with ⟨hDataAt₅, hDataUniqueAt₅⟩
  have hFinalDataUnique :
      final.uniqueMarkerAt M .dataCursor
        (start + ((tailLength + 3 : Nat) : Int)) := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · have hAt :
          (cfg₅.tape (start + ((tailLength + 3 : Nat) : Int))).hasMarker
            M .dataCursor = true := by
        have hIndex :
            start + ((tailLength + 3 : Nat) : Int) = dataPosition + 1 := by
          dsimp [dataPosition]
          omega
        change cfg₅.markerAt M .dataCursor
          (start + ((tailLength + 3 : Nat) : Int))
        rw [hIndex]
        simpa [hHead₄Data] using hDataAt₅
      rw [hReturnTape]
      exact hAt
    · intro position hMarker
      rw [hReturnTape position] at hMarker
      have hMarkerAt : cfg₅.markerAt M .dataCursor position := by
        change (cfg₅.tape position).hasMarker M .dataCursor = true
        exact hMarker
      have hPosition := hDataUniqueAt₅ position hMarkerAt
      calc
        position = cfg₄.head := hPosition
        _ = dataPosition + 1 := hHead₄Data
        _ = start + ((tailLength + 3 : Nat) : Int) := by
          dsimp [dataPosition]
          omega

  -- The next data cursor is written one cell to the right, so the copied
  -- work bit at dataPosition is not overwritten by that transition.
  have hDataPositionNeHead₄ : dataPosition ≠ cfg₄.head := by
    rw [hHead₄Data]
    omega
  have hFuturePositionNeHead :
      dataPosition + 1 ≠ cfg.head := by
    rw [hHead]
    dsimp [dataPosition]
    omega
  have hFuturePositionNeHead₁ :
      dataPosition + 1 ≠ cfg₁.head := by
    rw [hHead₁']
    dsimp [dataPosition]
    omega
  have hFuturePositionNeHead₂ :
      dataPosition + 1 ≠ cfg₂.head := by
    rw [hHead₂']
    dsimp [dataPosition]
    omega
  have hFuturePositionNeHead₃ :
      dataPosition + 1 ≠ cfg₃.head := by
    rw [hDataPositionAtHead₃]
    omega
  have hRawSuffix₁ :
      ∀ position, dataPosition < position →
        (cfg₁.tape position).rawValue = (cfg.tape position).rawValue := by
    intro position hPosition
    have hNe : position ≠ cfg.head := by
      rw [hHead]
      dsimp [dataPosition] at hPosition
      omega
    rw [hTapeOther₁ position hNe]
  have hRawSuffix₂ :
      ∀ position, dataPosition < position →
        (cfg₂.tape position).rawValue = (cfg₁.tape position).rawValue := by
    intro position hPosition
    have hNe : position ≠ cfg₁.head := by
      rw [hHead₁']
      dsimp [dataPosition] at hPosition
      omega
    rw [hTapeOther₂ position hNe]
  have hRawSuffix₃ :
      ∀ position, dataPosition < position →
        (cfg₃.tape position).rawValue = (cfg₂.tape position).rawValue := by
    intro position hPosition
    rw [hSeekTape position]
  have hRawSuffix₄ :
      ∀ position, dataPosition < position →
        (cfg₄.tape position).rawValue = (cfg₃.tape position).rawValue := by
    intro position hPosition
    have hNe : position ≠ cfg₃.head := by
      rw [hDataPositionAtHead₃]
      exact ne_of_gt hPosition
    rw [hCopyTapeOther position hNe]
  have hRawSuffix₅ :
      ∀ position, dataPosition < position →
        (cfg₅.tape position).rawValue = (cfg₄.tape position).rawValue := by
    intro position hPosition
    by_cases hAtHead : position = cfg₄.head
    · subst position
      exact hAdvanceRawHead
    · rw [hAdvanceTapeOther position hAtHead]
  have hRawSuffixFinal :
      ∀ position, dataPosition < position →
        (final.tape position).rawValue = (cfg.tape position).rawValue := by
    intro position hPosition
    calc
      (final.tape position).rawValue =
          (cfg₅.tape position).rawValue := by
            rw [hReturnTape position]
      _ = (cfg₄.tape position).rawValue := hRawSuffix₅ position hPosition
      _ = (cfg₃.tape position).rawValue := hRawSuffix₄ position hPosition
      _ = (cfg₂.tape position).rawValue := hRawSuffix₃ position hPosition
      _ = (cfg₁.tape position).rawValue := hRawSuffix₂ position hPosition
      _ = (cfg.tape position).rawValue := hRawSuffix₁ position hPosition

  have hWorkPrefix₃ :
      ∀ position, position < dataPosition →
        (cfg₃.tape position).workValue M =
          (cfg₂.tape position).workValue M := by
    intro position hPosition
    rw [hSeekTape position]
  have hWorkPrefix₄ :
      ∀ position, position < dataPosition →
        (cfg₄.tape position).workValue M =
          (cfg₃.tape position).workValue M := by
    intro position hPosition
    have hNe : position ≠ cfg₃.head := by
      rw [hDataPositionAtHead₃]
      exact ne_of_lt hPosition
    rw [hCopyTapeOther position hNe]
  have hWorkPrefix₅ :
      ∀ position, position < dataPosition →
        (cfg₅.tape position).workValue M =
          (cfg₄.tape position).workValue M := by
    intro position hPosition
    have hNe : position ≠ cfg₄.head := by
      rw [hHead₄Data]
      omega
    rw [hAdvanceTapeOther position hNe]
  have hWorkPrefixFinal :
      ∀ position, position < dataPosition →
        (final.tape position).workValue M =
          (cfg.tape position).workValue M := by
    intro position hPosition
    calc
      (final.tape position).workValue M =
          (cfg₅.tape position).workValue M := by
            rw [hReturnTape position]
      _ = (cfg₄.tape position).workValue M :=
        hWorkPrefix₅ position hPosition
      _ = (cfg₃.tape position).workValue M :=
        hWorkPrefix₄ position hPosition
      _ = (cfg₂.tape position).workValue M :=
        hWorkPrefix₃ position hPosition
      _ = (cfg₁.tape position).workValue M :=
        hWorkTrack₂ position
      _ = (cfg.tape position).workValue M :=
        hWorkTrack₁ position

  have hWorkSuffix₄ :
      ∀ position, dataPosition < position →
        (cfg₄.tape position).workValue M =
          (cfg₃.tape position).workValue M := by
    intro position hPosition
    have hNe : position ≠ cfg₃.head := by
      rw [hDataPositionAtHead₃]
      exact ne_of_gt hPosition
    rw [hCopyTapeOther position hNe]
  have hWorkSuffix₅ :
      ∀ position, dataPosition < position →
        (cfg₅.tape position).workValue M =
          (cfg₄.tape position).workValue M := by
    intro position hPosition
    by_cases hAtHead : position = cfg₄.head
    · subst position
      exact hAdvanceWorkHead
    · rw [hAdvanceTapeOther position hAtHead]
  have hWorkSuffixFinal :
      ∀ position, dataPosition < position →
        (final.tape position).workValue M =
          (cfg.tape position).workValue M := by
    intro position hPosition
    calc
      (final.tape position).workValue M =
          (cfg₅.tape position).workValue M := by
            rw [hReturnTape position]
      _ = (cfg₄.tape position).workValue M :=
        hWorkSuffix₅ position hPosition
      _ = (cfg₃.tape position).workValue M :=
        hWorkSuffix₄ position hPosition
      _ = (cfg₂.tape position).workValue M := by
        rw [hSeekTape position]
      _ = (cfg₁.tape position).workValue M :=
        hWorkTrack₂ position
      _ = (cfg.tape position).workValue M :=
        hWorkTrack₁ position

  have hPrefixEndTrack₂ :
      ∀ position,
        (cfg₂.tape position).hasMarker M .prefixEnd =
          (cfg₁.tape position).hasMarker M .prefixEnd := by
    intro position
    exact hOther₂ .prefixEnd (by decide) position
  have hPrefixEndTrack₁ :
      ∀ position,
        (cfg₁.tape position).hasMarker M .prefixEnd =
          (cfg.tape position).hasMarker M .prefixEnd := by
    intro position
    exact hOther₁ .prefixEnd (by decide) position
  have hPrefixEndTrack₃ :
      ∀ position,
        (cfg₃.tape position).hasMarker M .prefixEnd =
          (cfg₂.tape position).hasMarker M .prefixEnd := by
    intro position
    rw [hSeekTape position]
  have hPrefixEndTrack₄ :
      ∀ position,
        (cfg₄.tape position).hasMarker M .prefixEnd =
          (cfg₃.tape position).hasMarker M .prefixEnd := by
    intro position
    exact hCopyOther .prefixEnd (by decide) position
  have hPrefixEndTrack₅ :
      ∀ position,
        (cfg₅.tape position).hasMarker M .prefixEnd =
          (cfg₄.tape position).hasMarker M .prefixEnd := by
    intro position
    exact hAdvanceOther .prefixEnd (by decide) position
  have hPrefixEndTrackFinal :
      ∀ position,
        (final.tape position).hasMarker M .prefixEnd =
          (cfg.tape position).hasMarker M .prefixEnd := by
    intro position
    calc
      (final.tape position).hasMarker M .prefixEnd =
          (cfg₅.tape position).hasMarker M .prefixEnd := by
            rw [hReturnTape position]
      _ = (cfg₄.tape position).hasMarker M .prefixEnd :=
        hPrefixEndTrack₅ position
      _ = (cfg₃.tape position).hasMarker M .prefixEnd :=
        hPrefixEndTrack₄ position
      _ = (cfg₂.tape position).hasMarker M .prefixEnd :=
        hPrefixEndTrack₃ position
      _ = (cfg₁.tape position).hasMarker M .prefixEnd :=
        hPrefixEndTrack₂ position
      _ = (cfg.tape position).hasMarker M .prefixEnd :=
        hPrefixEndTrack₁ position

  have hRawCursorTrackFinal :
      ∀ position,
        (final.tape position).hasMarker M .rawCursor =
          (cfg.tape position).hasMarker M .rawCursor := by
    intro position
    calc
      (final.tape position).hasMarker M .rawCursor =
          (cfg₅.tape position).hasMarker M .rawCursor := by
            rw [hReturnTape position]
      _ = (cfg₄.tape position).hasMarker M .rawCursor :=
        hAdvanceOther .rawCursor (by decide) position
      _ = (cfg₃.tape position).hasMarker M .rawCursor :=
        hCopyOther .rawCursor (by decide) position
      _ = (cfg₂.tape position).hasMarker M .rawCursor := by
        rw [hSeekTape position]
      _ = (cfg₁.tape position).hasMarker M .rawCursor :=
        hOther₂ .rawCursor (by decide) position
      _ = (cfg.tape position).hasMarker M .rawCursor :=
        hOther₁ .rawCursor (by decide) position

  have hOriginTrackFinal :
      ∀ position,
        (final.tape position).hasMarker M .origin =
          (cfg.tape position).hasMarker M .origin := by
    intro position
    calc
      (final.tape position).hasMarker M .origin =
          (cfg₅.tape position).hasMarker M .origin := by
            rw [hReturnTape position]
      _ = (cfg₄.tape position).hasMarker M .origin :=
        hAdvanceOther .origin (by decide) position
      _ = (cfg₃.tape position).hasMarker M .origin :=
        hCopyOther .origin (by decide) position
      _ = (cfg₂.tape position).hasMarker M .origin := by
        rw [hSeekTape position]
      _ = (cfg₁.tape position).hasMarker M .origin :=
        hOther₂ .origin (by decide) position
      _ = (cfg.tape position).hasMarker M .origin :=
        hOther₁ .origin (by decide) position

  have hWorkHeadTrackFinal :
      ∀ position,
        (final.tape position).hasMarker M .workHead =
          (cfg.tape position).hasMarker M .workHead := by
    intro position
    calc
      (final.tape position).hasMarker M .workHead =
          (cfg₅.tape position).hasMarker M .workHead := by
            rw [hReturnTape position]
      _ = (cfg₄.tape position).hasMarker M .workHead :=
        hAdvanceOther .workHead (by decide) position
      _ = (cfg₃.tape position).hasMarker M .workHead :=
        hCopyOther .workHead (by decide) position
      _ = (cfg₂.tape position).hasMarker M .workHead := by
        rw [hSeekTape position]
      _ = (cfg₁.tape position).hasMarker M .workHead :=
        hOther₂ .workHead (by decide) position
      _ = (cfg.tape position).hasMarker M .workHead :=
        hOther₁ .workHead (by decide) position

  have hWorkAt₄ :
      (cfg₄.tape dataPosition).workValue M = M.encodeBit bit := by
    simpa [hDataPositionAtHead₃] using hWorkCopied
  have hWorkAt₅ :
      (cfg₅.tape dataPosition).workValue M = M.encodeBit bit := by
    calc
      (cfg₅.tape dataPosition).workValue M =
          (cfg₄.tape dataPosition).workValue M := by
            rw [hAdvanceTapeOther dataPosition hDataPositionNeHead₄]
      _ = M.encodeBit bit := hWorkAt₄
  have hRawAt₅ :
      (cfg₅.tape dataPosition).rawValue = some bit := by
    have hRawAt₄ :
        (cfg₄.tape dataPosition).rawValue = some bit := by
      simpa [hDataPositionAtHead₃] using hRawCopied
    calc
      (cfg₅.tape dataPosition).rawValue =
          (cfg₄.tape dataPosition).rawValue := by
            rw [hAdvanceTapeOther dataPosition hDataPositionNeHead₄]
      _ = some bit := hRawAt₄
  have hWorkAtFinal :
      (final.tape dataPosition).workValue M = M.encodeBit bit := by
    rw [hReturnTape dataPosition]
    exact hWorkAt₅
  have hRawAtFinal :
      (final.tape dataPosition).rawValue = some bit := by
    rw [hReturnTape dataPosition]
    exact hRawAt₅

  -- Compose the six execution segments into one exact bounded run.
  have hSingleSteps :
      ∀ (initial next : VerifierConfiguration q g),
        initial.step M = some next →
        ∀ i, i < 1 →
          ∃ later,
            (VerifierConfiguration.run M i initial).step M = some later := by
    intro initial next hStep i hi
    have hZero : i = 0 := by omega
    subst i
    exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
  have hRun₁ :
      VerifierConfiguration.run M 1 cfg = cfg₁ := by
    simp [VerifierConfiguration.run, hStep₁]
  have hRun₂Single :
      VerifierConfiguration.run M 1 cfg₁ = cfg₂ := by
    simp [VerifierConfiguration.run, hStep₂]
  have hSteps₁ := hSingleSteps cfg cfg₁ hStep₁
  have hSteps₂Single := hSingleSteps cfg₁ cfg₂ hStep₂
  have hSteps₂ :=
    VerifierConfiguration.run_all_steps_of_concat
      M cfg cfg₁ 1 1 hRun₁ hSteps₁ hSteps₂Single
  have hRun₂ :
      VerifierConfiguration.run M 2 cfg = cfg₂ := by
    have hConcat :=
      VerifierConfiguration.run_add_of_all_prefix_steps M 1 1 cfg hSteps₁
    calc
      VerifierConfiguration.run M 2 cfg =
          VerifierConfiguration.run M (1 + 1) cfg := by norm_num
      _ = VerifierConfiguration.run M 1
            (VerifierConfiguration.run M 1 cfg) := hConcat
      _ = VerifierConfiguration.run M 1 cfg₁ := by rw [hRun₁]
      _ = cfg₂ := hRun₂Single

  let seekSteps := tailLength + 1
  have hStepsThroughSeek :=
    VerifierConfiguration.run_all_steps_of_concat
      M cfg cfg₂ 2 seekSteps hRun₂ hSteps₂ hSeekSteps
  have hRunThroughSeek :
      VerifierConfiguration.run M (2 + seekSteps) cfg = cfg₃ := by
    have hConcat :=
      VerifierConfiguration.run_add_of_all_prefix_steps
        M 2 seekSteps cfg hSteps₂
    calc
      VerifierConfiguration.run M (2 + seekSteps) cfg =
          VerifierConfiguration.run M seekSteps
            (VerifierConfiguration.run M 2 cfg) := hConcat
      _ = VerifierConfiguration.run M seekSteps cfg₂ := by rw [hRun₂]
      _ = cfg₃ := hSeekRun

  have hCopySteps := hSingleSteps cfg₃ cfg₄ hCopyStep
  let beforeCopy := 2 + seekSteps
  have hStepsThroughCopy :=
    VerifierConfiguration.run_all_steps_of_concat
      M cfg cfg₃ beforeCopy 1 hRunThroughSeek
      hStepsThroughSeek hCopySteps
  have hRunThroughCopy :
      VerifierConfiguration.run M (beforeCopy + 1) cfg = cfg₄ := by
    have hConcat :=
      VerifierConfiguration.run_add_of_all_prefix_steps
        M beforeCopy 1 cfg hStepsThroughSeek
    calc
      VerifierConfiguration.run M (beforeCopy + 1) cfg =
          VerifierConfiguration.run M 1
            (VerifierConfiguration.run M beforeCopy cfg) := hConcat
      _ = VerifierConfiguration.run M 1 cfg₃ := by
        rw [hRunThroughSeek]
      _ = cfg₄ := by
        simp [VerifierConfiguration.run, hCopyStep]

  have hAdvanceSteps := hSingleSteps cfg₄ cfg₅ hAdvanceStep
  let beforeAdvance := beforeCopy + 1
  have hStepsThroughAdvance :=
    VerifierConfiguration.run_all_steps_of_concat
      M cfg cfg₄ beforeAdvance 1 hRunThroughCopy
      hStepsThroughCopy hAdvanceSteps
  have hRunThroughAdvance :
      VerifierConfiguration.run M (beforeAdvance + 1) cfg = cfg₅ := by
    have hConcat :=
      VerifierConfiguration.run_add_of_all_prefix_steps
        M beforeAdvance 1 cfg hStepsThroughCopy
    calc
      VerifierConfiguration.run M (beforeAdvance + 1) cfg =
          VerifierConfiguration.run M 1
            (VerifierConfiguration.run M beforeAdvance cfg) := hConcat
      _ = VerifierConfiguration.run M 1 cfg₄ := by
        rw [hRunThroughCopy]
      _ = cfg₅ := by
        simp [VerifierConfiguration.run, hAdvanceStep]

  let returnStartSteps := beforeAdvance + 1
  let returnSteps := tailLength + 2
  have hCount :
      returnStartSteps + returnSteps = 2 * tailLength + 7 := by
    dsimp [returnStartSteps, beforeAdvance, beforeCopy, seekSteps, returnSteps]
    omega
  have hFinalRun :
      VerifierConfiguration.run M (2 * tailLength + 7) cfg = final := by
    have hConcat :=
      VerifierConfiguration.run_add_of_all_prefix_steps
        M returnStartSteps returnSteps cfg hStepsThroughAdvance
    calc
      VerifierConfiguration.run M (2 * tailLength + 7) cfg =
          VerifierConfiguration.run M (returnStartSteps + returnSteps) cfg := by
            rw [← hCount]
      _ = VerifierConfiguration.run M returnSteps
            (VerifierConfiguration.run M returnStartSteps cfg) := hConcat
      _ = VerifierConfiguration.run M returnSteps cfg₅ := by
            rw [hRunThroughAdvance]
      _ = final := by
            simpa [returnSteps] using hReturnRun

  have hCycleStepsConcat :=
    VerifierConfiguration.run_all_steps_of_concat
      M cfg cfg₅ returnStartSteps returnSteps
      (by simpa [returnStartSteps] using hRunThroughAdvance)
      (by simpa [returnStartSteps] using hStepsThroughAdvance)
      hReturnSteps
  have hAllCycleSteps :
      ∀ i, i < 2 * tailLength + 7 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next := by
    intro i hi
    have hBound : i < returnStartSteps + returnSteps := by
      rw [hCount]
      exact hi
    exact hCycleStepsConcat i hBound

  exact ⟨final, hFinalRun, hFinalPhase, hFinalHead,
    hFinalPrefixUnique, hFinalDataUnique, hRawAtFinal, hWorkAtFinal,
    hRawSuffixFinal, hWorkPrefixFinal, hWorkSuffixFinal,
    hPrefixEndTrackFinal, hRawCursorTrackFinal,
    hOriginTrackFinal, hWorkHeadTrackFinal, hAllCycleSteps⟩

/--
Repeat the one-bit .copyInput cycle over a finite raw input prefix.

The data cursor stays a fixed distance ahead of the prefix cursor. At each
iteration one raw bit is copied to the work track, the prefix and data
cursors advance together, the raw suffix at and to the right of the new
data cursor is preserved, and all work cells strictly left of the current
data cursor retain their values. These two track invariants are what make
the induction compositional.
-/
theorem VerifierConfiguration.run_copyInput_list
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (tailLength : Nat) (bits : List Bool)
    (hPhase : cfg.control.phase = .copyInput)
    (hHead : cfg.head = start)
    (hPrefixCursor :
      cfg.uniqueMarkerAt M .prefixCursor start)
    (hPrefixEnd :
      cfg.uniqueMarkerAt M .prefixEnd (start + (bits.length : Int)))
    (hDataCursor :
      cfg.uniqueMarkerAt M .dataCursor
        (start + ((tailLength + 2 : Nat) : Int)))
    (hRawBits : ∀ i, i < bits.length →
      (cfg.tape (start + ((tailLength + 2 + i : Nat) : Int))).rawValue =
        bits[i]?) :
    ∃ final,
      VerifierConfiguration.run M
        (bits.length * (2 * tailLength + 7)) cfg = final ∧
      final.control.phase = .copyInput ∧
      final.head = start + (bits.length : Int) ∧
      final.uniqueMarkerAt M .prefixCursor (start + (bits.length : Int)) ∧
      final.uniqueMarkerAt M .prefixEnd (start + (bits.length : Int)) ∧
      final.uniqueMarkerAt M .dataCursor
        (start + ((tailLength + 2 + bits.length : Nat) : Int)) ∧
      (∀ i, i < bits.length →
        ∃ bit, bits[i]? = some bit ∧
          (final.tape
            (start + ((tailLength + 2 + i : Nat) : Int))).workValue M =
              M.encodeBit bit) ∧
      (∀ position,
        position < start + ((tailLength + 2 : Nat) : Int) →
          (final.tape position).workValue M =
            (cfg.tape position).workValue M) ∧
      (∀ position,
        start + ((tailLength + 2 + bits.length : Nat) : Int) ≤ position →
          (final.tape position).workValue M =
            (cfg.tape position).workValue M) ∧
      (∀ position,
        start + ((tailLength + 2 + bits.length : Nat) : Int) ≤ position →
          (final.tape position).rawValue = (cfg.tape position).rawValue) ∧
      (∀ position,
        (final.tape position).hasMarker M .prefixEnd =
          (cfg.tape position).hasMarker M .prefixEnd) ∧
      (∀ position,
        (final.tape position).hasMarker M .rawCursor =
          (cfg.tape position).hasMarker M .rawCursor) ∧
      (∀ position,
        (final.tape position).hasMarker M .origin =
          (cfg.tape position).hasMarker M .origin) ∧
      (∀ position,
        (final.tape position).hasMarker M .workHead =
          (cfg.tape position).hasMarker M .workHead) ∧
      (∀ i, i < bits.length * (2 * tailLength + 7) →
        ∃ next, (VerifierConfiguration.run M i cfg).step M = some next) := by
  induction bits generalizing cfg start with
  | nil =>
      have hPrefixEndUniqueAtStart :
          cfg.uniqueMarkerAt M .prefixEnd start := by
        simpa [List.length] using hPrefixEnd
      refine ⟨cfg, ?_, hPhase, ?_,
        (by simpa [List.length] using hPrefixCursor),
        (by simpa [List.length] using hPrefixEndUniqueAtStart),
        hDataCursor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [VerifierConfiguration.run]
      · simpa using hHead
      · intro i hi
        simp at hi
      · intro position hPosition
        rfl
      · intro position hPosition
        rfl
      · intro position hPosition
        rfl
      · intro position
        rfl
      · intro position
        rfl
      · intro position
        rfl
      · intro position
        rfl
      · intro i hi
        simp at hi
  | cons bit tail ih =>
      rcases hPrefixCursor with ⟨hPrefixCursorAt, hPrefixCursorUnique⟩
      rcases hPrefixEnd with ⟨hPrefixEndAt, hPrefixEndUnique⟩
      rcases hDataCursor with ⟨hDataCursorAt, hDataCursorUnique⟩
      let dataPosition : Int :=
        start + ((tailLength + 2 : Nat) : Int)
      have hEndIndex :
          start + ((bit :: tail).length : Int) =
            start + ((Nat.succ tail.length : Nat) : Int) := by
        simp [List.length]
      have hStartNeEnd :
          start ≠ start + ((Nat.succ tail.length : Nat) : Int) := by
        omega
      have hPrefixEndAtHeadFalse :
          (cfg.tape start).hasMarker M .prefixEnd = false := by
        by_cases hValue : (cfg.tape start).hasMarker M .prefixEnd = true
        · have hPosition := hPrefixEndUnique start hValue
          have hContradiction :
              start = start + ((Nat.succ tail.length : Nat) : Int) := by
            calc
              start = start + ((bit :: tail).length : Int) := hPosition
              _ = start + ((Nat.succ tail.length : Nat) : Int) :=
                hEndIndex
          exact False.elim (hStartNeEnd hContradiction)
        · cases hMarker : (cfg.tape start).hasMarker M .prefixEnd with
          | false => rfl
          | true => exact False.elim (hValue hMarker)
      have hRawHead :
          (cfg.tape dataPosition).rawValue = some bit := by
        simpa [dataPosition] using hRawBits 0 (by simp)
      obtain ⟨afterCycle, hCycleRun, hCyclePhase, hCycleHead,
          hCyclePrefixUnique, hCycleDataUnique, hCycleRawAt,
          hCycleWorkAt, hCycleRawSuffix, hCycleWorkPrefix,
          hCycleWorkSuffix, hCyclePrefixEndTrack, hCycleRawCursorTrack,
          hCycleOriginTrack, hCycleWorkHeadTrack, hCycleSteps⟩ :=
        VerifierConfiguration.run_copyInput_singleBit_cycle
          M cfg start tailLength bit hPhase hHead
          hPrefixEndAtHeadFalse hPrefixCursorAt hPrefixCursorUnique
          hDataCursorAt hDataCursorUnique hRawHead

      have hCyclePrefixEndUnique :
          afterCycle.uniqueMarkerAt M .prefixEnd
            (start + ((Nat.succ tail.length : Nat) : Int)) := by
        unfold VerifierConfiguration.uniqueMarkerAt
          VerifierConfiguration.markerAt
        constructor
        · have hEndpoint :
              start + ((Nat.succ tail.length : Nat) : Int) =
                start + ((bit :: tail).length : Int) := by
            simp [List.length]
          have hPrefixEndAtValue :
              (cfg.tape (start + ((bit :: tail).length : Int))).hasMarker
                M .prefixEnd = true := by
            change
              (cfg.tape (start + ((bit :: tail).length : Int))).hasMarker
                M .prefixEnd = true at hPrefixEndAt
            exact hPrefixEndAt
          rw [hCyclePrefixEndTrack]
          simpa [hEndpoint] using hPrefixEndAtValue
        · intro position hMarker
          have hOriginalMarker :
              (cfg.tape position).hasMarker M .prefixEnd = true := by
            calc
              (cfg.tape position).hasMarker M .prefixEnd =
                  (afterCycle.tape position).hasMarker M .prefixEnd :=
                (hCyclePrefixEndTrack position).symm
              _ = true := hMarker
          exact hPrefixEndUnique position hOriginalMarker

      have hNextEndIndex :
          start + 1 + (tail.length : Int) =
            start + ((Nat.succ tail.length : Nat) : Int) := by
        omega
      have hNextPrefixEndUnique :
          afterCycle.uniqueMarkerAt M .prefixEnd
            (start + 1 + (tail.length : Int)) := by
        rw [hNextEndIndex]
        exact hCyclePrefixEndUnique

      have hNextDataIndex :
          start + 1 + ((tailLength + 2 : Nat) : Int) =
            start + ((tailLength + 3 : Nat) : Int) := by
        omega
      have hNextDataUnique :
          afterCycle.uniqueMarkerAt M .dataCursor
            (start + 1 + ((tailLength + 2 : Nat) : Int)) := by
        rw [hNextDataIndex]
        exact hCycleDataUnique

      have hTailRawBits :
          ∀ i, i < tail.length →
            (afterCycle.tape
              (start + 1 + ((tailLength + 2 + i : Nat) : Int))).rawValue =
                tail[i]? := by
        intro i hi
        let position :=
          start + 1 + ((tailLength + 2 + i : Nat) : Int)
        have hPositionFromCursor :
            position = dataPosition + 1 + (i : Int) := by
          dsimp [position, dataPosition]
          omega
        have hPositionOriginal :
            position =
              start + ((tailLength + 2 + (i + 1 : Nat) : Int)) := by
          dsimp [position]
          omega
        have hPositionRight : dataPosition < position := by
          rw [hPositionFromCursor]
          omega
        calc
          (afterCycle.tape position).rawValue =
              (cfg.tape position).rawValue :=
            hCycleRawSuffix position hPositionRight
          _ = (cfg.tape
                (start + ((tailLength + 2 + (i + 1 : Nat)) : Int))).rawValue := by
                  rw [hPositionOriginal]
          _ = (bit :: tail)[i + 1]? :=
            hRawBits (i + 1) (by simp [List.length]; omega)
          _ = tail[i]? := by rfl

      obtain ⟨final, hTailRun, hTailPhase, hTailHead,
          hTailPrefixCursorUnique, hTailPrefixEndUnique,
          hTailDataUnique, hTailCopiedBits, hTailWorkPrefix,
          hTailWorkSuffix, hTailRawSuffix, hTailPrefixEndTrack, hTailRawCursorTrack,
          hTailOriginTrack, hTailWorkHeadTrack, hTailSteps⟩ :=
        ih afterCycle (start + 1) hCyclePhase hCycleHead
          hCyclePrefixUnique hNextPrefixEndUnique hNextDataUnique
          hTailRawBits

      have hNextDataPosition :
          dataPosition <
            start + 1 + ((tailLength + 2 : Nat) : Int) := by
        dsimp [dataPosition]
        omega
      have hCopiedBits :
          ∀ i, i < (bit :: tail).length →
            ∃ currentBit, (bit :: tail)[i]? = some currentBit ∧
              (final.tape
                (start + ((tailLength + 2 + i : Nat) : Int))).workValue M =
                  M.encodeBit currentBit := by
        intro i hi
        cases i with
        | zero =>
            refine ⟨bit, by rfl, ?_⟩
            calc
              (final.tape dataPosition).workValue M =
                  (afterCycle.tape dataPosition).workValue M :=
                hTailWorkPrefix dataPosition hNextDataPosition
              _ = M.encodeBit bit := by
                simpa [dataPosition] using hCycleWorkAt
        | succ i =>
            have hiTail : i < tail.length := by
              simpa [List.length] using hi
            obtain ⟨currentBit, hGet, hWork⟩ := hTailCopiedBits i hiTail
            have hPosition :
                start + ((tailLength + 2 + (i + 1 : Nat)) : Int) =
                  start + 1 + ((tailLength + 2 + i : Nat) : Int) := by
              omega
            refine ⟨currentBit, ?_, ?_⟩
            · simpa using hGet
            ·
              have hTapeAtSamePosition :
                  final.tape
                    (start + ((tailLength + 2 + (i + 1 : Nat)) : Int)) =
                  final.tape
                    (start + 1 + ((tailLength + 2 + i : Nat) : Int)) :=
                congrArg final.tape hPosition
              have hWorkAtSamePosition :
                  (final.tape
                    (start + ((tailLength + 2 + (i + 1 : Nat)) : Int))).workValue M =
                  (final.tape
                    (start + 1 + ((tailLength + 2 + i : Nat) : Int))).workValue M :=
                congrArg (fun symbol => symbol.workValue M) hTapeAtSamePosition
              exact hWorkAtSamePosition.trans hWork

      have hWorkPrefix :
          ∀ position,
            position < dataPosition →
              (final.tape position).workValue M =
                (cfg.tape position).workValue M := by
        intro position hPosition
        calc
          (final.tape position).workValue M =
              (afterCycle.tape position).workValue M :=
            hTailWorkPrefix position
              (lt_trans hPosition hNextDataPosition)
          _ = (cfg.tape position).workValue M :=
            hCycleWorkPrefix position hPosition

      have hFinalDataIndex :
          start + 1 + ((tailLength + 2 + tail.length : Nat) : Int) =
            start + ((tailLength + 2 + (bit :: tail).length : Nat) : Int) := by
        simp [List.length]
        ring_nf
      have hFinalDataPositionGt :
          dataPosition <
            start + ((tailLength + 2 + (bit :: tail).length : Nat) : Int) := by
        dsimp [dataPosition]
        omega
      have hRawTail :
          ∀ position,
            start + ((tailLength + 2 + (bit :: tail).length : Nat) : Int) ≤
                position →
              (final.tape position).rawValue = (cfg.tape position).rawValue := by
        intro position hPosition
        have hTailBound :
            start + 1 + ((tailLength + 2 + tail.length : Nat) : Int) ≤
              position := by
          rw [hFinalDataIndex]
          exact hPosition
        calc
          (final.tape position).rawValue =
              (afterCycle.tape position).rawValue :=
            hTailRawSuffix position hTailBound
          _ = (cfg.tape position).rawValue :=
            hCycleRawSuffix position
              (lt_of_lt_of_le hFinalDataPositionGt hPosition)

      have hWorkSuffix :
          ∀ position,
            start + ((tailLength + 2 + (bit :: tail).length : Nat) : Int) ≤
                position →
              (final.tape position).workValue M =
                (cfg.tape position).workValue M := by
        intro position hPosition
        have hTailBound :
            start + 1 + ((tailLength + 2 + tail.length : Nat) : Int) ≤
              position := by
          rw [hFinalDataIndex]
          exact hPosition
        calc
          (final.tape position).workValue M =
              (afterCycle.tape position).workValue M :=
            hTailWorkSuffix position hTailBound
          _ = (cfg.tape position).workValue M :=
            hCycleWorkSuffix position
              (lt_of_lt_of_le hFinalDataPositionGt hPosition)

      have hPrefixEndTrack :
          ∀ position,
            (final.tape position).hasMarker M .prefixEnd =
              (cfg.tape position).hasMarker M .prefixEnd := by
        intro position
        calc
          (final.tape position).hasMarker M .prefixEnd =
              (afterCycle.tape position).hasMarker M .prefixEnd :=
            hTailPrefixEndTrack position
          _ = (cfg.tape position).hasMarker M .prefixEnd :=
            hCyclePrefixEndTrack position

      have hRawCursorTrack :
          ∀ position,
            (final.tape position).hasMarker M .rawCursor =
              (cfg.tape position).hasMarker M .rawCursor := by
        intro position
        calc
          (final.tape position).hasMarker M .rawCursor =
              (afterCycle.tape position).hasMarker M .rawCursor :=
            hTailRawCursorTrack position
          _ = (cfg.tape position).hasMarker M .rawCursor :=
            hCycleRawCursorTrack position

      have hOriginTrack :
          ∀ position,
            (final.tape position).hasMarker M .origin =
              (cfg.tape position).hasMarker M .origin := by
        intro position
        calc
          (final.tape position).hasMarker M .origin =
              (afterCycle.tape position).hasMarker M .origin :=
            hTailOriginTrack position
          _ = (cfg.tape position).hasMarker M .origin :=
            hCycleOriginTrack position

      have hWorkHeadTrack :
          ∀ position,
            (final.tape position).hasMarker M .workHead =
              (cfg.tape position).hasMarker M .workHead := by
        intro position
        calc
          (final.tape position).hasMarker M .workHead =
              (afterCycle.tape position).hasMarker M .workHead :=
            hTailWorkHeadTrack position
          _ = (cfg.tape position).hasMarker M .workHead :=
            hCycleWorkHeadTrack position

      let cycleSteps : Nat := 2 * tailLength + 7
      let tailSteps : Nat := tail.length * cycleSteps
      have hCycleAllSteps :
          ∀ i, i < cycleSteps →
            ∃ next, (VerifierConfiguration.run M i cfg).step M = some next := by
        intro i hi
        exact hCycleSteps i (by simpa [cycleSteps] using hi)
      have hCount :
          (bit :: tail).length * cycleSteps =
            cycleSteps + tail.length * cycleSteps := by
        calc
          (bit :: tail).length * cycleSteps =
              Nat.succ tail.length * cycleSteps := by simp
          _ = cycleSteps + tail.length * cycleSteps := by
            rw [Nat.succ_mul]
            ac_rfl
      have hRunCycle :
          VerifierConfiguration.run M cycleSteps cfg = afterCycle := by
        simpa [cycleSteps] using hCycleRun
      have hRunTailConcat :=
        VerifierConfiguration.run_add_of_all_prefix_steps
          M cycleSteps tailSteps cfg hCycleAllSteps
      have hRunFinal :
          VerifierConfiguration.run M
              ((bit :: tail).length * cycleSteps) cfg = final := by
        rw [hCount]
        calc
          VerifierConfiguration.run M (cycleSteps + tailSteps) cfg =
              VerifierConfiguration.run M tailSteps
                (VerifierConfiguration.run M cycleSteps cfg) :=
            hRunTailConcat
          _ = VerifierConfiguration.run M tailSteps afterCycle := by
            rw [hRunCycle]
          _ = final := by
            simpa [tailSteps, cycleSteps] using hTailRun

      have hAllStepsConcat :=
        VerifierConfiguration.run_all_steps_of_concat
          M cfg afterCycle cycleSteps tailSteps hRunCycle
          hCycleAllSteps (by simpa [tailSteps, cycleSteps] using hTailSteps)
      have hAllSteps :
          ∀ i, i < (bit :: tail).length * cycleSteps →
            ∃ next, (VerifierConfiguration.run M i cfg).step M = some next := by
        intro i hi
        have hBound : i < cycleSteps + tailSteps := by
          simpa [tailSteps] using (by
            rw [← hCount]
            exact hi)
        exact hAllStepsConcat i hBound

      have hFinalHead :
          final.head = start + ((bit :: tail).length : Int) := by
        calc
          final.head = start + 1 + (tail.length : Int) := hTailHead
          _ = start + ((Nat.succ tail.length : Nat) : Int) := by omega
          _ = start + ((bit :: tail).length : Int) := by simp

      have hFinalPrefixCursor :
          final.uniqueMarkerAt M .prefixCursor
            (start + ((bit :: tail).length : Int)) := by
        have hIndex :
            start + 1 + (tail.length : Int) =
              start + ((bit :: tail).length : Int) := by omega
        rw [← hIndex]
        exact hTailPrefixCursorUnique

      have hFinalPrefixEnd :
          final.uniqueMarkerAt M .prefixEnd
            (start + ((bit :: tail).length : Int)) := by
        have hIndex :
            start + 1 + (tail.length : Int) =
              start + ((bit :: tail).length : Int) := by omega
        rw [← hIndex]
        exact hTailPrefixEndUnique

      have hFinalDataCursor :
          final.uniqueMarkerAt M .dataCursor
            (start + ((tailLength + 2 + (bit :: tail).length : Nat) : Int)) := by
        rw [← hFinalDataIndex]
        exact hTailDataUnique

      exact ⟨final, hRunFinal, hTailPhase, hFinalHead,
        hFinalPrefixCursor, hFinalPrefixEnd, hFinalDataCursor,
        hCopiedBits, hWorkPrefix, hWorkSuffix, hRawTail, hPrefixEndTrack,
        hRawCursorTrack, hOriginTrack, hWorkHeadTrack, hAllSteps⟩

/--
Starting on the first bit of any nonempty raw input string, initialization
marks that cell as the prefix cursor, scanInputEnd converts every remaining
bit and turns left at the first blank, and returnToPrefix reaches the marked
first cell. The raw track is unchanged at every input position.
-/
theorem VerifierConfiguration.run_initial_reaches_locateDelimiter
    (M : NTM q g) (first : Bool) (suffix : List Bool) :
    ∃ final,
      VerifierConfiguration.run M (2 * (suffix.length + 1) + 1)
        (VerifierConfiguration.initial M (first :: suffix)) = final ∧
      final.control.phase = VerifierPhase.locateDelimiter ∧
      final.head = 0 ∧
      (∀ i, i < suffix.length + 1 →
        (final.tape (i : Int)).rawValue = (first :: suffix)[i]?) ∧
      (∀ i, i < suffix.length →
        (final.tape ((i + 1 : Nat) : Int)).workValue M = M.blankSymbol) ∧
      (∀ i,
        (final.tape ((i + 1 : Nat) : Int)).workValue M = M.blankSymbol) ∧
      (∀ position,
        (final.tape position).workValue M = M.blankSymbol) ∧
      (∀ i, i < 2 * (suffix.length + 1) + 1 →
        ∃ next,
          (VerifierConfiguration.run M i
            (VerifierConfiguration.initial M (first :: suffix))).step M =
              some next) ∧
      VerifierTapeSymbol.hasMarker M (final.tape 0) .prefixCursor = true ∧
      (∀ i, 0 < i → i ≤ suffix.length →
        VerifierTapeSymbol.hasMarker M (final.tape (i : Int))
          .prefixCursor = false) ∧
      final.uniqueMarkerAt M .prefixCursor 0 ∧
      (∀ position,
        (final.tape position).hasMarker M .prefixEnd = false) := by
  let cfg₀ := VerifierConfiguration.initial M (first :: suffix)
  let firstCell :=
    (VerifierTapeCell.fromRaw g (some first) M.blankSymbol).markPrefixCursor true
  let cfg₁ : VerifierConfiguration q g :=
    { control := { cfg₀.control with phase := VerifierPhase.scanInputEnd }
      head := 1
      tape := fun position =>
        if position = 0 then .data firstCell else cfg₀.tape position }
  have hInitStep : cfg₀.step M = some cfg₁ := by
    cases first <;>
      simp [cfg₀, cfg₁, VerifierConfiguration.initial,
        VerifierControlState.initial, VerifierConfiguration.step,
        NTM.verifierControlProgram, firstCell, VerifierTapeCell.markPrefixCursor,
        VerifierTapeCell.fromRaw, moveHead]
  have hScanBits : ∀ i, i < suffix.length →
      cfg₁.tape (1 + (i : Int)) =
        match suffix[i]? with
        | none => .blank
        | some false => .inputZero
        | some true => .inputOne := by
    intro i hi
    have hPosition : 1 + (i : Int) = ((i + 1 : Nat) : Int) := by omega
    have hTape : cfg₁.tape (1 + (i : Int)) =
        cfg₀.tape ((i + 1 : Nat) : Int) := by
      change (if (1 : Int) + (i : Int) = 0 then
          VerifierTapeSymbol.data firstCell
        else cfg₀.tape ((1 : Int) + (i : Int))) =
          cfg₀.tape ((i + 1 : Nat) : Int)
      rw [if_neg (by omega : (1 : Int) + (i : Int) ≠ 0)]
      rw [hPosition]
    rw [hTape]
    have hGet : (first :: suffix)[i + 1]? = suffix[i]? := by rfl
    have hNotNegativePosition : ¬ ((i : Int) + 1 < 0) := by omega
    simp [cfg₀, VerifierConfiguration.initial, hNotNegativePosition, hGet]
  have hBlank : cfg₁.tape (1 + (suffix.length : Int)) = .blank := by
    have hPosition : 1 + (suffix.length : Int) =
        ((suffix.length + 1 : Nat) : Int) := by omega
    have hCellBlank :
        cfg₀.tape ((suffix.length + 1 : Nat) : Int) = .blank := by
      simp [cfg₀, VerifierConfiguration.initial]
    change (if (1 : Int) + (suffix.length : Int) = 0 then
        VerifierTapeSymbol.data firstCell
      else cfg₀.tape ((1 : Int) + (suffix.length : Int))) = .blank
    rw [if_neg (by omega : (1 : Int) + (suffix.length : Int) ≠ 0)]
    rw [hPosition]
    exact hCellBlank
  obtain ⟨cfg₂, hScanRun, hScanPhase, hScanHead,
      hScanCells, hScanLeft, hScanEndCell, hScanRight, hScanSteps⟩ :=
    VerifierConfiguration.run_scanInputEnd_reaches_returnToPrefix
      M cfg₁ 1 suffix (by simp [cfg₁, cfg₀, VerifierControlState.initial])
      (by rfl) hScanBits hBlank
  have hCursorAtZero :
      (cfg₂.tape 0).hasMarker M .prefixCursor = true := by
    calc
      (cfg₂.tape 0).hasMarker M .prefixCursor =
          (cfg₁.tape 0).hasMarker M .prefixCursor := by
            rw [hScanLeft 0 (by omega)]
      _ = true := by
            simp [cfg₁, firstCell, VerifierTapeSymbol.hasMarker,
              VerifierTapeSymbol.toCell, VerifierTapeCell.markPrefixCursor,
              VerifierTapeCell.fromRaw, VerifierTapeCell.setMarker,
              VerifierTapeCell.hasMarker, VerifierMarker.position]
  have hReturnHead : cfg₂.head = (0 : Int) + (suffix.length : Int) := by
    rw [hScanHead]
    omega
  have hNoCursor :
      ∀ i, 0 < i → i ≤ suffix.length →
        (cfg₂.tape (0 + (i : Int))).hasMarker M .prefixCursor = false := by
    intro i hiPositive hiBound
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hJ : j < suffix.length := by omega
    have hCell := hScanCells j hJ
    have hPosition : (Nat.succ j : Int) =
        1 + (j : Int) := by omega
    have hCellAt : cfg₂.tape (Nat.succ j : Int) =
        .data (VerifierTapeCell.fromRaw g (suffix[j]?) M.blankSymbol) := by
      rw [hPosition]
      exact hCell
    simp only [Int.zero_add]
    rw [hCellAt]
    simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
      VerifierTapeCell.fromRaw, VerifierTapeCell.hasMarker,
      VerifierMarker.position]
  have hLeftBlank : ∀ n : Nat,
      cfg₂.tape (Int.negSucc n) = .blank := by
    intro n
    calc
      cfg₂.tape (Int.negSucc n) = cfg₁.tape (Int.negSucc n) :=
        hScanLeft (Int.negSucc n) (by omega)
      _ = .blank := by
        simp [cfg₁, cfg₀, VerifierConfiguration.initial]
  have hRightBlank : ∀ n : Nat, suffix.length < n →
      cfg₂.tape (Int.ofNat (Nat.succ n)) = .blank := by
    intro n hn
    have hCast : Int.ofNat (Nat.succ n) = (n : Int) + 1 := by simp
    have hAfter :
        1 + (suffix.length : Int) < Int.ofNat (Nat.succ n) := by
      rw [hCast]
      omega
    have hSuffixBound : suffix.length ≤ n := by omega
    have hPositionNeZero : Int.ofNat (Nat.succ n) ≠ 0 := by
      rw [hCast]
      omega
    have hCfg₁Tape :
        cfg₁.tape (Int.ofNat (Nat.succ n)) =
          cfg₀.tape (Int.ofNat (Nat.succ n)) := by
      change
        (if Int.ofNat (Nat.succ n) = 0 then
          VerifierTapeSymbol.data firstCell
        else cfg₀.tape (Int.ofNat (Nat.succ n))) =
          cfg₀.tape (Int.ofNat (Nat.succ n))
      split_ifs with hZero
      · exact False.elim (hPositionNeZero hZero)
      · rfl
    have hCfg₀Tape :
        cfg₀.tape (Int.ofNat (Nat.succ n)) = .blank := by
      simp [cfg₀, VerifierConfiguration.initial,
        List.getElem?_eq_none, hSuffixBound]
    calc
      cfg₂.tape (Int.ofNat (Nat.succ n)) =
          cfg₁.tape (Int.ofNat (Nat.succ n)) :=
        hScanRight _ hAfter
      _ = cfg₀.tape (Int.ofNat (Nat.succ n)) := hCfg₁Tape
      _ = .blank := hCfg₀Tape

  have hCursorUniqueScan :
      ∀ position,
        (cfg₂.tape position).hasMarker M .prefixCursor = true →
          position = 0 := by
    intro position hMarker
    cases position with
    | negSucc n =>
        rw [hLeftBlank n] at hMarker
        simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker] at hMarker
    | ofNat n =>
        cases n with
        | zero =>
            rfl
        | succ n =>
            by_cases hBefore : n < suffix.length
            · have hCell := hScanCells n hBefore
              have hPosition :
                  (Int.ofNat (Nat.succ n)) = 1 + (n : Int) := by
                have hCast : Int.ofNat (Nat.succ n) = (n : Int) + 1 := by simp
                rw [hCast]
                ring
              rw [hPosition, hCell] at hMarker
              simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
                VerifierTapeCell.fromRaw, VerifierTapeCell.hasMarker] at hMarker
            · by_cases hAtEnd : n = suffix.length
              · have hPosition :
                    (Int.ofNat (Nat.succ n)) =
                      1 + (suffix.length : Int) := by
                  subst n
                  have hCast :
                      Int.ofNat (Nat.succ suffix.length) =
                        (suffix.length : Int) + 1 := by simp
                  rw [hCast]
                  ring
                rw [hPosition, hScanEndCell] at hMarker
                simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
                  VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker] at hMarker
              · have hAfter : suffix.length < n := by omega
                rw [hRightBlank n hAfter] at hMarker
                simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
                  VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker] at hMarker

  have hPrefixEndAbsentScan :
      ∀ position,
        (cfg₂.tape position).hasMarker M .prefixEnd = false := by
    intro position
    cases position with
    | negSucc n =>
        rw [hLeftBlank n]
        simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
    | ofNat n =>
        cases n with
        | zero =>
            have hFirstTape :
                cfg₂.tape (Int.ofNat 0) = cfg₁.tape (Int.ofNat 0) :=
              hScanLeft (Int.ofNat 0) (by norm_num)
            rw [hFirstTape]
            simp [cfg₁, firstCell, VerifierTapeSymbol.hasMarker,
              VerifierTapeSymbol.toCell, VerifierTapeCell.markPrefixCursor,
              VerifierTapeCell.fromRaw, VerifierTapeCell.setMarker,
              VerifierTapeCell.hasMarker, VerifierMarker.position]
        | succ n =>
            by_cases hBefore : n < suffix.length
            · have hCell := hScanCells n hBefore
              have hPosition :
                  (Int.ofNat (Nat.succ n)) = 1 + (n : Int) := by
                have hCast : Int.ofNat (Nat.succ n) = (n : Int) + 1 := by simp
                rw [hCast]
                ring
              rw [hPosition, hCell]
              simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
                VerifierTapeCell.fromRaw, VerifierTapeCell.hasMarker]
            · by_cases hAtEnd : n = suffix.length
              · have hPosition :
                    (Int.ofNat (Nat.succ n)) =
                      1 + (suffix.length : Int) := by
                  subst n
                  have hCast :
                      Int.ofNat (Nat.succ suffix.length) =
                        (suffix.length : Int) + 1 := by simp
                  rw [hCast]
                  ring
                rw [hPosition, hScanEndCell]
                simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
                  VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]
              · have hAfter : suffix.length < n := by omega
                rw [hRightBlank n hAfter]
                simp [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
                  VerifierTapeCell.defaultCell, VerifierTapeCell.hasMarker]

  obtain ⟨cfg₃, hReturnRun, hReturnPhase, hReturnHead,
      hReturnTape, hReturnSteps⟩ :=
    VerifierConfiguration.run_returnToPrefix_reaches_locateDelimiter
      M cfg₂ 0 suffix.length hScanPhase hReturnHead
      hCursorAtZero hNoCursor
  have hFinalCursorUnique :
      ∀ position,
        (cfg₃.tape position).hasMarker M .prefixCursor = true →
          position = 0 := by
    intro position hMarker
    rw [hReturnTape position] at hMarker
    exact hCursorUniqueScan position hMarker
  have hFinalPrefixEndAbsent :
      ∀ position,
        (cfg₃.tape position).hasMarker M .prefixEnd = false := by
    intro position
    rw [hReturnTape position]
    exact hPrefixEndAbsentScan position
  have hInitSteps : ∀ i, i < 1 →
      ∃ next, (VerifierConfiguration.run M i cfg₀).step M = some next := by
    intro i hi
    have hiZero : i = 0 := by omega
    subst i
    exact ⟨cfg₁, by simpa [VerifierConfiguration.run] using hInitStep⟩
  have hFirstCompose :=
    VerifierConfiguration.run_add_of_all_prefix_steps
      M 1 ((suffix.length + 1) + (suffix.length + 1)) cfg₀ hInitSteps
  have hScanCompose :=
    VerifierConfiguration.run_add_of_all_prefix_steps
      M (suffix.length + 1) (suffix.length + 1) cfg₁ hScanSteps
  have hInitRun :
      VerifierConfiguration.run M 1 cfg₀ = cfg₁ := by
    simp [VerifierConfiguration.run, hInitStep]
  have hFinalRun :
      VerifierConfiguration.run M (2 * (suffix.length + 1) + 1) cfg₀ =
        cfg₃ := by
    have hCount :
        2 * (suffix.length + 1) + 1 =
          1 + ((suffix.length + 1) + (suffix.length + 1)) := by omega
    calc
      VerifierConfiguration.run M (2 * (suffix.length + 1) + 1) cfg₀ =
          VerifierConfiguration.run M
            (1 + ((suffix.length + 1) + (suffix.length + 1))) cfg₀ := by
              rw [hCount]
      _ = VerifierConfiguration.run M
            ((suffix.length + 1) + (suffix.length + 1))
            (VerifierConfiguration.run M 1 cfg₀) := hFirstCompose
      _ = VerifierConfiguration.run M
            ((suffix.length + 1) + (suffix.length + 1)) cfg₁ := by
              rw [hInitRun]
      _ = VerifierConfiguration.run M (suffix.length + 1)
            (VerifierConfiguration.run M (suffix.length + 1) cfg₁) :=
              hScanCompose
      _ = VerifierConfiguration.run M (suffix.length + 1) cfg₂ := by
              rw [hScanRun]
      _ = cfg₃ := hReturnRun
  have hAllSteps :
      ∀ i, i < 2 * (suffix.length + 1) + 1 →
        ∃ next, (VerifierConfiguration.run M i cfg₀).step M =
          some next := by
    intro i hi
    cases i with
    | zero =>
        exact ⟨cfg₁, by simpa [VerifierConfiguration.run] using hInitStep⟩
    | succ j =>
        have hUpper : j < 2 * (suffix.length + 1) := by omega
        have hInitialSegment :
            VerifierConfiguration.run M (Nat.succ j) cfg₀ =
              VerifierConfiguration.run M j cfg₁ := by
          have hConcat :=
            VerifierConfiguration.run_add_of_all_prefix_steps
              M 1 j cfg₀ hInitSteps
          have hIndex : 1 + j = Nat.succ j := by omega
          calc
            VerifierConfiguration.run M (Nat.succ j) cfg₀ =
                VerifierConfiguration.run M (1 + j) cfg₀ := by
                  rw [← hIndex]
            _ = VerifierConfiguration.run M j
                  (VerifierConfiguration.run M 1 cfg₀) := hConcat
            _ = VerifierConfiguration.run M j cfg₁ := by
                  rw [hInitRun]
        by_cases hScanIndex : j < suffix.length + 1
        · obtain ⟨next, hNext⟩ := hScanSteps j hScanIndex
          exact ⟨next, by rw [hInitialSegment]; exact hNext⟩
        · have hReturnLower : suffix.length + 1 ≤ j := by omega
          let returnIndex := j - (suffix.length + 1)
          have hReturnBound : returnIndex < suffix.length + 1 := by
            dsimp [returnIndex]
            omega
          have hIndexSplit : j = (suffix.length + 1) + returnIndex := by
            dsimp [returnIndex]
            omega
          have hScanSegment :
              VerifierConfiguration.run M j cfg₁ =
                VerifierConfiguration.run M returnIndex cfg₂ := by
            have hConcat :=
              VerifierConfiguration.run_add_of_all_prefix_steps
                M (suffix.length + 1) returnIndex cfg₁ hScanSteps
            calc
              VerifierConfiguration.run M j cfg₁ =
                  VerifierConfiguration.run M
                    ((suffix.length + 1) + returnIndex) cfg₁ := by
                      rw [hIndexSplit]
              _ = VerifierConfiguration.run M returnIndex
                    (VerifierConfiguration.run M (suffix.length + 1) cfg₁) :=
                      hConcat
              _ = VerifierConfiguration.run M returnIndex cfg₂ := by
                    rw [hScanRun]
          obtain ⟨next, hNext⟩ := hReturnSteps returnIndex hReturnBound
          exact ⟨next, by rw [hInitialSegment, hScanSegment]; exact hNext⟩
  have hFinalSuffixWorkBlank :
      ∀ i, i < suffix.length →
        (cfg₃.tape ((i + 1 : Nat) : Int)).workValue M = M.blankSymbol := by
    intro i hi
    have hCell := hScanCells i hi
    have hPosition : ((i + 1 : Nat) : Int) = 1 + (i : Int) := by omega
    calc
      (cfg₃.tape ((i + 1 : Nat) : Int)).workValue M =
          (cfg₂.tape ((i + 1 : Nat) : Int)).workValue M := by
            rw [hReturnTape]
      _ = (cfg₂.tape (1 + (i : Int))).workValue M := by
            rw [hPosition]
      _ = M.blankSymbol := by
            rw [hCell]
            simp [VerifierTapeSymbol.workValue, VerifierTapeSymbol.toCell,
              VerifierTapeCell.fromRaw, VerifierTapeCell.workSymbol]
  have hFinalAllSuffixWorkBlank :
      ∀ i,
        (cfg₃.tape ((i + 1 : Nat) : Int)).workValue M = M.blankSymbol := by
    intro i
    by_cases hBefore : i < suffix.length
    · exact hFinalSuffixWorkBlank i hBefore
    · by_cases hAtEnd : i = suffix.length
      · subst i
        have hPosition :
            ((suffix.length + 1 : Nat) : Int) =
              1 + (suffix.length : Int) := by omega
        rw [hReturnTape ((suffix.length + 1 : Nat) : Int), hPosition,
          hScanEndCell]
        simp [VerifierTapeSymbol.workValue, VerifierTapeSymbol.toCell,
          VerifierTapeCell.defaultCell, VerifierTapeCell.workSymbol]
      · have hAfter : suffix.length < i := by omega
        have hPosition :
            ((i + 1 : Nat) : Int) = Int.ofNat (Nat.succ i) := rfl
        rw [hReturnTape ((i + 1 : Nat) : Int), hPosition,
          hRightBlank i hAfter]
        simp [VerifierTapeSymbol.workValue, VerifierTapeSymbol.toCell,
          VerifierTapeCell.defaultCell, VerifierTapeCell.workSymbol]

  have hFinalWorkBlankZero :
      (cfg₃.tape 0).workValue M = M.blankSymbol := by
    rw [hReturnTape 0, hScanLeft 0 (by omega)]
    simp [cfg₁, firstCell, VerifierTapeSymbol.workValue,
      VerifierTapeSymbol.toCell, VerifierTapeCell.markPrefixCursor,
      VerifierTapeCell.setMarker, VerifierTapeCell.fromRaw,
      VerifierTapeCell.workSymbol]
  have hFinalAllWorkBlank :
      ∀ position,
        (cfg₃.tape position).workValue M = M.blankSymbol := by
    intro position
    cases position with
    | negSucc n =>
        rw [hReturnTape (Int.negSucc n), hLeftBlank n]
        simp [VerifierTapeSymbol.workValue, VerifierTapeSymbol.toCell,
          VerifierTapeCell.defaultCell, VerifierTapeCell.workSymbol]
    | ofNat n =>
        cases n with
        | zero => exact hFinalWorkBlankZero
        | succ n => exact hFinalAllSuffixWorkBlank n

  have hFinalUniquePrefixCursor :
      cfg₃.uniqueMarkerAt M .prefixCursor 0 := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · rw [hReturnTape 0]
      exact hCursorAtZero
    · intro position hMarker
      change (cfg₃.tape position).hasMarker M .prefixCursor = true at hMarker
      exact hFinalCursorUnique position hMarker
  refine ⟨cfg₃, hFinalRun, hReturnPhase, ?_, ?_, hFinalSuffixWorkBlank,
    hFinalAllSuffixWorkBlank, hFinalAllWorkBlank, hAllSteps, ?_, ?_, ?_, ?_⟩
  · exact hReturnHead
  · intro i hi
    cases i with
    | zero =>
        change (cfg₃.tape (0 : Int)).rawValue =
          (first :: suffix)[0]?
        have hFinalTapeZero :
            cfg₃.tape (0 : Int) = cfg₁.tape (0 : Int) := by
          calc
            cfg₃.tape (0 : Int) = cfg₂.tape (0 : Int) :=
              hReturnTape 0
            _ = cfg₁.tape (0 : Int) := hScanLeft 0 (by omega)
        rw [hFinalTapeZero]
        simp [cfg₁, cfg₀, firstCell, VerifierTapeSymbol.rawValue,
          VerifierTapeSymbol.updateCell, VerifierTapeCell.fromRaw,
          VerifierTapeCell.markPrefixCursor, VerifierTapeCell.setMarker]
    | succ i =>
        have hI : i < suffix.length := by
          simpa using hi
        have hCell := hScanCells i hI
        have hPosition : ((i + 1 : Nat) : Int) =
            1 + (i : Int) := by omega
        have hFinalTapePos :
            cfg₃.tape ((i + 1 : Nat) : Int) =
              cfg₂.tape ((i + 1 : Nat) : Int) :=
          hReturnTape ((i + 1 : Nat) : Int)
        have hCellPos :
            cfg₂.tape ((i + 1 : Nat) : Int) =
              .data (VerifierTapeCell.fromRaw g (suffix[i]?)
                M.blankSymbol) := by
          rw [hPosition]
          exact hCell
        change (cfg₃.tape ((i + 1 : Nat) : Int)).rawValue =
          (first :: suffix)[i + 1]?
        rw [hFinalTapePos, hCellPos]
        simp [VerifierTapeSymbol.rawValue, VerifierTapeCell.fromRaw,
          list_get?_cons_succ_local]
  · rw [hReturnTape 0]
    exact hCursorAtZero
  · intro i hiPositive hiBound
    rw [hReturnTape (i : Int)]
    simpa using hNoCursor i hiPositive hiBound
  · exact hFinalUniquePrefixCursor
  · exact hFinalPrefixEndAbsent

/-- The pre-origin marker invariant is preserved by every bounded run. -/
theorem VerifierConfiguration.run_preserves_preOriginMarkerInvariant
    (M : NTM q g) (steps : Nat) (cfg : VerifierConfiguration q g)
    (hInvariant :
      VerifierConfiguration.preOriginMarkerInvariant M cfg) :
    VerifierConfiguration.preOriginMarkerInvariant M
      (VerifierConfiguration.run M steps cfg) := by
  induction steps generalizing cfg with
  | zero =>
      exact hInvariant
  | succ steps ih =>
      cases hStep : cfg.step M with
      | none =>
          simpa [VerifierConfiguration.run, hStep] using hInvariant
      | some next =>
          simpa [VerifierConfiguration.run, hStep] using
            ih next
              (VerifierConfiguration.step_preserves_preOriginMarkerInvariant
                M cfg next hInvariant hStep)

/--
Every bounded run from a raw input tape has all three core markers absent
whenever its control reaches .setDataOrigin. This supplies the global
preconditions of step_setDataOrigin for every such reachable configuration.
-/
theorem VerifierConfiguration.run_fromInitial_setDataOrigin_coreMarkersAbsent
    (M : NTM q g) (steps : Nat) (input : Input)
    (hPhase :
      (VerifierConfiguration.run M steps
        (VerifierConfiguration.initial M input)).control.phase = VerifierPhase.setDataOrigin) :
    (VerifierConfiguration.run M steps
      (VerifierConfiguration.initial M input)).coreMarkersAbsent M := by
  have hInvariant :=
    VerifierConfiguration.run_preserves_preOriginMarkerInvariant
      M steps (VerifierConfiguration.initial M input)
      (VerifierConfiguration.initial_preOriginMarkerInvariant M input)
  exact hInvariant (by simp [VerifierPhase.preOrigin, hPhase])

/--
The unary delimiter scan preserves the prefixCursor marker track at every
tape position. On a one-bit it rewrites the scanned symbol unchanged; on
the zero delimiter it writes only prefixEnd, which preserves all other
marker types.
-/
theorem VerifierConfiguration.run_locateDelimiter_preserves_prefixCursor
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (prefixLength : Nat)
    (hPhase : cfg.control.phase = VerifierPhase.locateDelimiter)
    (hHead : cfg.head = start)
    (hPrefix : ∀ i, i < prefixLength →
      (cfg.tape (start + (i : Int))).rawValue = some true)
    (hDelimiter :
      (cfg.tape (start + (prefixLength : Int))).rawValue = some false) :
    ∀ position,
      VerifierTapeSymbol.hasMarker M
        ((VerifierConfiguration.run M (prefixLength + 1) cfg).tape position)
        .prefixCursor =
      VerifierTapeSymbol.hasMarker M (cfg.tape position) .prefixCursor := by
  induction prefixLength generalizing cfg start with
  | zero =>
      have hDelimiterAtHead :
          (cfg.tape cfg.head).rawValue = some false := by
        simpa [hHead] using hDelimiter
      let delimiter :=
        (cfg.tape cfg.head).updateCell M
          (fun current => current.markPrefixEnd true)
      let next : VerifierConfiguration q g :=
        { control := { cfg.control with phase := VerifierPhase.setDataOrigin }
          head := moveHead cfg.head .right
          tape := fun position =>
            if position = cfg.head then delimiter else cfg.tape position }
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          hPhase, hDelimiterAtHead, delimiter, next, moveHead]
      have hRun :
          VerifierConfiguration.run M 1 cfg = next := by
        simp [VerifierConfiguration.run, hStep]
      intro position
      rw [hRun]
      by_cases hPosition : position = cfg.head
      · subst position
        have hPreserve :=
          VerifierTapeSymbol.hasMarker_updateCell_markPrefixEnd
            M (cfg.tape cfg.head) .prefixCursor (by decide)
        simpa [next] using hPreserve
      · simp [next, hPosition]
  | succ prefixLength ih =>
      have hTrueAtHead :
          (cfg.tape cfg.head).rawValue = some true := by
        simpa [hHead] using hPrefix 0 (by omega)
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := moveHead cfg.head .right
          tape := fun position =>
            if position = cfg.head then cfg.tape cfg.head else cfg.tape position }
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          hPhase, hTrueAtHead, next, moveHead]
      have hNextPhase :
          next.control.phase = VerifierPhase.locateDelimiter := by
        simp [next, hPhase]
      have hNextHead : next.head = start + 1 := by
        simp [next, hHead, moveHead]
      have hPrefixNext :
          ∀ i, i < prefixLength →
            (next.tape (start + 1 + (i : Int))).rawValue = some true := by
        intro i hi
        have hIndex : start + 1 + (i : Int) =
            start + ((i + 1 : Nat) : Int) := by omega
        have hPosition :
            start + 1 + (i : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        have hTape :
            next.tape (start + 1 + (i : Int)) =
              cfg.tape (start + 1 + (i : Int)) := by
          simp [next, hPosition]
        rw [hTape, hIndex]
        exact hPrefix (i + 1) (by omega)
      have hDelimiterNext :
          (next.tape (start + 1 + (prefixLength : Int))).rawValue =
            some false := by
        have hIndex : start + 1 + (prefixLength : Int) =
            start + ((prefixLength + 1 : Nat) : Int) := by omega
        have hPosition :
            start + 1 + (prefixLength : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        have hTape :
            next.tape (start + 1 + (prefixLength : Int)) =
              cfg.tape (start + 1 + (prefixLength : Int)) := by
          simp [next, hPosition]
        rw [hTape, hIndex]
        simpa using hDelimiter
      have hRun :
          VerifierConfiguration.run M (Nat.succ prefixLength + 1) cfg =
            VerifierConfiguration.run M (prefixLength + 1) next := by
        simp [VerifierConfiguration.run, hStep]
      have hPreserved :=
        ih next (start + 1) hNextPhase hNextHead
          hPrefixNext hDelimiterNext
      intro position
      rw [hRun]
      calc
        VerifierTapeSymbol.hasMarker M
            ((VerifierConfiguration.run M (prefixLength + 1) next).tape position)
            .prefixCursor =
          (next.tape position).hasMarker M .prefixCursor :=
            hPreserved position
        _ = (cfg.tape position).hasMarker M .prefixCursor := by
          by_cases hPosition : position = cfg.head
          · subst position
            simp [next]
          · simp [next, hPosition]

/--
The unary delimiter scan changes only the delimiter cell. Every other tape
position is preserved exactly, including the complete input/witness suffix.
This exposes the raw data bits after the length prefix for later copy proofs.
-/
theorem VerifierConfiguration.run_locateDelimiter_preserves_tape_offDelimiter
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (prefixLength : Nat)
    (hPhase : cfg.control.phase = VerifierPhase.locateDelimiter)
    (hHead : cfg.head = start)
    (hPrefix : ∀ i, i < prefixLength →
      (cfg.tape (start + (i : Int))).rawValue = some true)
    (hDelimiter :
      (cfg.tape (start + (prefixLength : Int))).rawValue =
        some false) :
    ∀ position, position ≠ start + (prefixLength : Int) →
      (VerifierConfiguration.run M (prefixLength + 1) cfg).tape position =
        cfg.tape position := by
  induction prefixLength generalizing cfg start with
  | zero =>
      have hDelimiterAtHead :
          (cfg.tape cfg.head).rawValue = some false := by
        simpa [hHead] using hDelimiter
      let delimiter :=
        (cfg.tape cfg.head).updateCell M
          (fun current => current.markPrefixEnd true)
      let next : VerifierConfiguration q g :=
        { control := { cfg.control with phase := VerifierPhase.setDataOrigin }
          head := moveHead cfg.head .right
          tape := fun position =>
            if position = cfg.head then delimiter else cfg.tape position }
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          hPhase, hDelimiterAtHead, delimiter, next, moveHead]
      have hRun :
          VerifierConfiguration.run M 1 cfg = next := by
        simp [VerifierConfiguration.run, hStep]
      intro position hPosition
      rw [hRun]
      have hNe : position ≠ cfg.head := by
        rw [hHead]
        simpa using hPosition
      simp [next, hNe]
  | succ prefixLength ih =>
      have hTrueAtHead :
          (cfg.tape cfg.head).rawValue = some true := by
        simpa [hHead] using hPrefix 0 (by omega)
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := moveHead cfg.head .right
          tape := fun position =>
            if position = cfg.head then cfg.tape cfg.head else cfg.tape position }
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          hPhase, hTrueAtHead, next, moveHead]
      have hNextPhase :
          next.control.phase = VerifierPhase.locateDelimiter := by
        simp [next, hPhase]
      have hNextHead : next.head = start + 1 := by
        simp [next, hHead, moveHead]
      have hPrefixNext :
          ∀ i, i < prefixLength →
            (next.tape (start + 1 + (i : Int))).rawValue = some true := by
        intro i hi
        have hIndex : start + 1 + (i : Int) =
            start + ((i + 1 : Nat) : Int) := by omega
        have hPosition : start + 1 + (i : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        have hTape :
            next.tape (start + 1 + (i : Int)) =
              cfg.tape (start + 1 + (i : Int)) := by
          simp [next, hPosition]
        rw [hTape, hIndex]
        exact hPrefix (i + 1) (by omega)
      have hDelimiterNext :
          (next.tape (start + 1 + (prefixLength : Int))).rawValue =
            some false := by
        have hIndex : start + 1 + (prefixLength : Int) =
            start + ((prefixLength + 1 : Nat) : Int) := by omega
        have hPosition :
            start + 1 + (prefixLength : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        have hTape :
            next.tape (start + 1 + (prefixLength : Int)) =
              cfg.tape (start + 1 + (prefixLength : Int)) := by
          simp [next, hPosition]
        rw [hTape, hIndex]
        simpa using hDelimiter
      have hRun :
          VerifierConfiguration.run M (Nat.succ prefixLength + 1) cfg =
            VerifierConfiguration.run M (prefixLength + 1) next := by
        simp [VerifierConfiguration.run, hStep]
      have hFinalDelimiterIndex :
          start + (Nat.succ prefixLength : Int) =
            (start + 1) + (prefixLength : Int) := by
        omega
      intro position hPosition
      have hPositionNext :
          position ≠ (start + 1) + (prefixLength : Int) := by
        intro hEqual
        apply hPosition
        calc
          position = (start + 1) + (prefixLength : Int) := hEqual
          _ = start + (Nat.succ prefixLength : Int) := by
            omega
      rw [hRun]
      calc
        (VerifierConfiguration.run M (prefixLength + 1) next).tape position =
            next.tape position :=
          ih next (start + 1) hNextPhase hNextHead
            hPrefixNext hDelimiterNext position hPositionNext
        _ = cfg.tape position := by
          by_cases hAtHead : position = cfg.head
          · subst position
            simp [next]
          · simp [next, hAtHead]

/--
The unary delimiter scan only sets a prefixEnd marker, so the simulated work
symbol of every tape cell, including the delimiter, is preserved.
-/
theorem VerifierConfiguration.run_locateDelimiter_preserves_workValue
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (prefixLength : Nat)
    (hPhase : cfg.control.phase = VerifierPhase.locateDelimiter)
    (hHead : cfg.head = start)
    (hPrefix : ∀ i, i < prefixLength →
      (cfg.tape (start + (i : Int))).rawValue = some true)
    (hDelimiter :
      (cfg.tape (start + (prefixLength : Int))).rawValue =
        some false) :
    ∀ position,
      ((VerifierConfiguration.run M (prefixLength + 1) cfg).tape
        position).workValue M = (cfg.tape position).workValue M := by
  induction prefixLength generalizing cfg start with
  | zero =>
      have hDelimiterAtHead :
          (cfg.tape cfg.head).rawValue = some false := by
        simpa [hHead] using hDelimiter
      let delimiter :=
        (cfg.tape cfg.head).updateCell M
          (fun current => current.markPrefixEnd true)
      let next : VerifierConfiguration q g :=
        { control := { cfg.control with phase := VerifierPhase.setDataOrigin }
          head := moveHead cfg.head .right
          tape := fun position =>
            if position = cfg.head then delimiter else cfg.tape position }
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          hPhase, hDelimiterAtHead, delimiter, next, moveHead]
      have hRun :
          VerifierConfiguration.run M 1 cfg = next := by
        simp [VerifierConfiguration.run, hStep]
      intro position
      rw [hRun]
      by_cases hAtHead : position = cfg.head
      · subst position
        have hCell : next.tape cfg.head = delimiter := by
          simp [next]
        rw [hCell]
        apply VerifierTapeSymbol.workValue_updateCell_of_work
        intro cell
        simp [VerifierTapeCell.markPrefixEnd, VerifierTapeCell.setMarker]
      · simp [next, hAtHead]
  | succ prefixLength ih =>
      have hTrueAtHead :
          (cfg.tape cfg.head).rawValue = some true := by
        simpa [hHead] using hPrefix 0 (by omega)
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := moveHead cfg.head .right
          tape := fun position =>
            if position = cfg.head then cfg.tape cfg.head else cfg.tape position }
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          hPhase, hTrueAtHead, next, moveHead]
      have hNextPhase :
          next.control.phase = VerifierPhase.locateDelimiter := by
        simp [next, hPhase]
      have hNextHead : next.head = start + 1 := by
        simp [next, hHead, moveHead]
      have hPrefixNext :
          ∀ i, i < prefixLength →
            (next.tape (start + 1 + (i : Int))).rawValue = some true := by
        intro i hi
        have hIndex : start + 1 + (i : Int) =
            start + ((i + 1 : Nat) : Int) := by omega
        have hPosition : start + 1 + (i : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        have hTape :
            next.tape (start + 1 + (i : Int)) =
              cfg.tape (start + 1 + (i : Int)) := by
          simp [next, hPosition]
        rw [hTape, hIndex]
        exact hPrefix (i + 1) (by omega)
      have hDelimiterNext :
          (next.tape (start + 1 + (prefixLength : Int))).rawValue =
            some false := by
        have hIndex : start + 1 + (prefixLength : Int) =
            start + ((prefixLength + 1 : Nat) : Int) := by omega
        have hPosition :
            start + 1 + (prefixLength : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        have hTape :
            next.tape (start + 1 + (prefixLength : Int)) =
              cfg.tape (start + 1 + (prefixLength : Int)) := by
          simp [next, hPosition]
        rw [hTape, hIndex]
        simpa using hDelimiter
      have hRun :
          VerifierConfiguration.run M (Nat.succ prefixLength + 1) cfg =
            VerifierConfiguration.run M (prefixLength + 1) next := by
        simp [VerifierConfiguration.run, hStep]
      intro position
      rw [hRun]
      calc
        ((VerifierConfiguration.run M (prefixLength + 1) next).tape
            position).workValue M = (next.tape position).workValue M :=
          ih next (start + 1) hNextPhase hNextHead
            hPrefixNext hDelimiterNext position
        _ = (cfg.tape position).workValue M := by
          by_cases hAtHead : position = cfg.head
          · subst position
            simp [next]
          · simp [next, hAtHead]

/--
Scanning a self-delimiting unary prefix from the .locateDelimiter phase
reaches .setDataOrigin exactly after the prefix bits and its zero delimiter.
The statement isolates this phase segment from the earlier input-end scan.
-/
theorem VerifierConfiguration.run_locateDelimiter_reaches_setDataOrigin
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (prefixLength : Nat)
    (hPhase : cfg.control.phase = VerifierPhase.locateDelimiter)
    (hHead : cfg.head = start)
    (hPrefix : ∀ i, i < prefixLength →
      (cfg.tape (start + (i : Int))).rawValue = some true)
    (hDelimiter :
      (cfg.tape (start + (prefixLength : Int))).rawValue = some false) :
    (VerifierConfiguration.run M (prefixLength + 1) cfg).control.phase =
        VerifierPhase.setDataOrigin ∧
      (VerifierConfiguration.run M (prefixLength + 1) cfg).head =
        start + Int.ofNat prefixLength + 1 ∧
      VerifierTapeSymbol.hasMarker M
        ((VerifierConfiguration.run M (prefixLength + 1) cfg).tape
          (start + (prefixLength : Int))) .prefixEnd = true ∧
      (∀ i, i < prefixLength + 1 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next) := by
  induction prefixLength generalizing cfg start with
  | zero =>
      have hDelimiterAtHead :
          (cfg.tape cfg.head).rawValue = some false := by
        simpa [hHead] using hDelimiter
      let delimiter :=
        (cfg.tape cfg.head).updateCell M
          (fun current => current.markPrefixEnd true)
      let next : VerifierConfiguration q g :=
        { control := { cfg.control with phase := VerifierPhase.setDataOrigin }
          head := moveHead cfg.head .right
          tape := fun position =>
            if position = cfg.head then delimiter else cfg.tape position }
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          hPhase, hDelimiterAtHead, delimiter, next, moveHead]
      constructor
      · simp [VerifierConfiguration.run, hStep, next]
      constructor
      · simp [VerifierConfiguration.run, hStep, next, hHead, moveHead]
      constructor
      · simp [VerifierConfiguration.run, hStep, next, delimiter, hHead,
          moveHead, VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.updateCell,
          VerifierTapeSymbol.toCell, VerifierTapeCell.markPrefixEnd,
          VerifierTapeCell.setMarker, VerifierTapeCell.hasMarker,
          VerifierMarker.position]
      · intro i hi
        have hIndex : i = 0 := by omega
        subst i
        exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
  | succ prefixLength ih =>
      have hTrueAtHead :
          (cfg.tape cfg.head).rawValue = some true := by
        simpa [hHead] using hPrefix 0 (by omega)
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := moveHead cfg.head .right
          tape := fun position =>
            if position = cfg.head then cfg.tape cfg.head else cfg.tape position }
      have hStep : cfg.step M = some next := by
        simp [VerifierConfiguration.step, NTM.verifierControlProgram,
          hPhase, hTrueAtHead, next, moveHead]
      have hNextPhase :
          next.control.phase = VerifierPhase.locateDelimiter := by
        simp [next, hPhase]
      have hNextHead : next.head = start + 1 := by
        simp [next, hHead, moveHead]
      have hPrefixNext :
          ∀ i, i < prefixLength →
            (next.tape (start + 1 + (i : Int))).rawValue = some true := by
        intro i hi
        have hIndex : start + 1 + (i : Int) =
            start + ((i + 1 : Nat) : Int) := by omega
        have hPosition :
            start + 1 + (i : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        have hTape :
            next.tape (start + 1 + (i : Int)) =
              cfg.tape (start + 1 + (i : Int)) := by
          simp [next, hPosition]
        rw [hTape, hIndex]
        exact hPrefix (i + 1) (by omega)
      have hDelimiterNext :
          (next.tape (start + 1 + (prefixLength : Int))).rawValue =
            some false := by
        have hIndex : start + 1 + (prefixLength : Int) =
            start + ((prefixLength + 1 : Nat) : Int) := by omega
        have hPosition :
            start + 1 + (prefixLength : Int) ≠ cfg.head := by
          rw [hHead]
          omega
        have hTape :
            next.tape (start + 1 + (prefixLength : Int)) =
              cfg.tape (start + 1 + (prefixLength : Int)) := by
          simp [next, hPosition]
        rw [hTape, hIndex]
        simpa using hDelimiter
      have hRun :
          VerifierConfiguration.run M (Nat.succ prefixLength + 1) cfg =
            VerifierConfiguration.run M (prefixLength + 1) next := by
        simp [VerifierConfiguration.run, hStep]
      rcases ih next (start + 1) hNextPhase hNextHead
          hPrefixNext hDelimiterNext with
        ⟨hTailPhase, hTailHead, hTailPrefixEnd, hTailSteps⟩
      have hSteps : ∀ i, i < Nat.succ prefixLength + 1 →
          ∃ later,
            (VerifierConfiguration.run M i cfg).step M = some later := by
        intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            have hiTail : i < prefixLength + 1 := by omega
            obtain ⟨later, hLater⟩ := hTailSteps i hiTail
            have hRun :
                VerifierConfiguration.run M (Nat.succ i) cfg =
                  VerifierConfiguration.run M i next := by
              simp [VerifierConfiguration.run, hStep]
            refine ⟨later, ?_⟩
            rw [hRun]
            exact hLater
      have hNatCast :
          Int.ofNat (Nat.succ prefixLength) =
            Int.ofNat prefixLength + 1 := by
        rfl
      constructor
      · simpa [hRun] using hTailPhase
      constructor
      · rw [hRun]
        calc
          (VerifierConfiguration.run M (prefixLength + 1) next).head =
              (start + 1) + Int.ofNat prefixLength + 1 := hTailHead
          _ = start + (Int.ofNat prefixLength + 1) + 1 := by ring
          _ = start + Int.ofNat (Nat.succ prefixLength) + 1 := by
            rw [← hNatCast]
      constructor
      · rw [hRun]
        have hMarkerPosition :
            start + ((prefixLength + 1 : Nat) : Int) =
              (start + 1) + Int.ofNat prefixLength := by
          change start + Int.ofNat (Nat.succ prefixLength) =
            (start + 1) + Int.ofNat prefixLength
          rw [hNatCast]
          ring
        rw [hMarkerPosition]
        exact hTailPrefixEnd
      · exact hSteps

/--
The canonical one-string input/witness encoding reaches .setDataOrigin
from the raw initial configuration. The theorem composes the initial scan
with the unary delimiter scan and derives the global pre-origin marker
absence invariant at the actual reached configuration.
-/
theorem VerifierConfiguration.run_encodedInputWitness_reaches_setDataOrigin_coreMarkersAbsent
    (M : NTM q g) (input witness : Input) :
    ∃ final,
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input witness).length +
          input.length + 2)
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = final ∧
      final.control.phase = VerifierPhase.setDataOrigin ∧
      final.head = (input.length : Int) + 1 ∧
      final.coreMarkersAbsent M ∧
      VerifierTapeSymbol.hasMarker M (final.tape (input.length : Int))
        .prefixEnd = true ∧
      VerifierTapeSymbol.hasMarker M (final.tape 0) .prefixCursor = true ∧
      (∀ i, 0 < i → i ≤ input.length →
        VerifierTapeSymbol.hasMarker M (final.tape (i : Int))
          .prefixCursor = false) ∧
      (∀ i, i < input.length + witness.length →
        (final.tape ((input.length + 1 + i : Nat) : Int)).rawValue =
          (input ++ witness)[i]?) ∧
      (final.tape ((input.length + 1 : Nat) : Int)).workValue M =
        M.blankSymbol ∧
      (∀ position,
        (final.tape position).workValue M = M.blankSymbol) ∧
      final.uniqueMarkerAt M .prefixCursor 0 ∧
      final.uniqueMarkerAt M .prefixEnd (input.length : Int) ∧
      (∀ i, i < 2 * (encodeInputWitness input witness).length +
          input.length + 2 →
        ∃ next,
          (VerifierConfiguration.run M i
            (VerifierConfiguration.initial M
              (encodeInputWitness input witness))).step M = some next) := by
  let encoded := encodeInputWitness input witness
  let first : Bool := decide (0 < input.length)
  let suffix : List Bool := encoded.drop 1
  have hSplit : encoded = first :: suffix := by
    cases input with
    | nil =>
        simp [encoded, first, suffix, encodeInputWitness]
    | cons bit rest =>
        have hReplicate :
            List.replicate (rest.length + 1) true =
              true :: List.replicate rest.length true := by
          rfl
        simp [encoded, first, suffix, encodeInputWitness, hReplicate]
  have hEncodedLength :
      encoded.length = 2 * input.length + 1 + witness.length := by
    simpa [encoded] using encodeInputWitness_length input witness
  have hEncodedNonempty : 0 < encoded.length := by
    omega
  have hSuffixLength : suffix.length + 1 = encoded.length := by
    dsimp [suffix]
    have hDrop : (encoded.drop 1).length = encoded.length - 1 := by
      simp
    rw [hDrop]
    omega
  have get_append_of_lt :
      ∀ (left right : List Bool) (index : Nat),
        index < left.length →
        (left ++ right)[index]? = left[index]? := by
    intro left
    induction left with
    | nil =>
        intro right index hIndex
        simp at hIndex
    | cons bit tail ih =>
        intro right index hIndex
        cases index with
        | zero =>
            rfl
        | succ index =>
            have hIndex' : index < tail.length := by
              simpa using hIndex
            change (tail ++ right)[index]? = tail[index]?
            exact ih right index hIndex'
  have get_append_at_length :
      ∀ (left right : List Bool),
        (left ++ right)[left.length]? = right[0]? := by
    intro left
    induction left with
    | nil =>
        intro right
        rfl
    | cons bit tail ih =>
        intro right
        change (tail ++ right)[tail.length]? = right[0]?
        exact ih right
  have get_append_of_ge :
      ∀ (left right : List Bool) (index : Nat),
        left.length ≤ index →
        (left ++ right)[index]? = right[index - left.length]? := by
    intro left
    induction left with
    | nil =>
        intro right index hIndex
        simp
    | cons bit tail ih =>
        intro right index hIndex
        cases index with
        | zero =>
            simp at hIndex
        | succ index =>
            have hTail : tail.length ≤ index := by
              simp at hIndex
              omega
            have hSub : Nat.succ index - (tail.length + 1) =
                index - tail.length := by omega
            simpa [List.cons_append, hSub] using ih right index hTail
  have hGetPayload :
      ∀ i, i < input.length + witness.length →
        encoded[input.length + 1 + i]? = (input ++ witness)[i]? := by
    intro i hi
    have hAppend := get_append_of_ge
      (List.replicate input.length true)
      (false :: (input ++ witness))
      (input.length + 1 + i) (by simp; omega)
    have hSub : input.length + 1 + i -
        (List.replicate input.length true).length = i + 1 := by
      simp
      omega
    change
      (List.replicate input.length true ++
        (false :: (input ++ witness)))[input.length + 1 + i]? =
        (input ++ witness)[i]?
    rw [hAppend]
    rw [hSub]
    rfl
  have get_replicate :
      ∀ n index, index < n →
        (List.replicate n true)[index]? = some true := by
    intro n
    induction n with
    | zero =>
        intro index hIndex
        omega
    | succ n ih =>
        intro index hIndex
        cases index with
        | zero =>
            rfl
        | succ index =>
            have hIndex' : index < n := by omega
            change (List.replicate n true)[index]? = some true
            exact ih index hIndex'
  have hGetPrefix :
      ∀ i, i < input.length → encoded[i]? = some true := by
    intro i hi
    change
      (List.replicate input.length true ++
        (false :: (input ++ witness)))[i]? = some true
    rw [get_append_of_lt
      (List.replicate input.length true)
      (false :: (input ++ witness)) i (by simpa using hi)]
    exact get_replicate input.length i hi
  have hGetDelimiter :
      encoded[input.length]? = some false := by
    change
      (List.replicate input.length true ++
        (false :: (input ++ witness)))[input.length]? = some false
    simpa using get_append_at_length
      (List.replicate input.length true)
      (false :: (input ++ witness))
  let initialSteps := 2 * (suffix.length + 1) + 1
  let delimiterSteps := input.length + 1
  obtain ⟨atDelimiter, hInitialRun, hLocatePhase, hLocateHead,
      hRaw, hInitialSuffixWorkBlank, hInitialAllSuffixWorkBlank,
      hInitialAllWorkBlank, hInitialSteps, hInitialCursor, hInitialNoCursor,
      hInitialCursorUnique, hInitialPrefixEndAbsent⟩ :=
    VerifierConfiguration.run_initial_reaches_locateDelimiter
      M first suffix
  rcases hInitialCursorUnique with ⟨_, hInitialCursorUniqueAt⟩
  have hInitialRunEncoded :
      VerifierConfiguration.run M initialSteps
        (VerifierConfiguration.initial M encoded) = atDelimiter := by
    simpa [initialSteps, hSplit] using hInitialRun
  have hInitialStepsEncoded :
      ∀ i, i < initialSteps →
        ∃ next,
          (VerifierConfiguration.run M i
            (VerifierConfiguration.initial M encoded)).step M = some next := by
    intro i hi
    have hStep := hInitialSteps i (by simpa [initialSteps] using hi)
    simpa [hSplit] using hStep
  have hRawEncoded :
      ∀ i, i < encoded.length →
        (atDelimiter.tape (i : Int)).rawValue = encoded[i]? := by
    intro i hi
    have hBound : i < suffix.length + 1 := by
      simpa [hSuffixLength] using hi
    have hRawAt := hRaw i hBound
    rw [← hSplit] at hRawAt
    exact hRawAt
  have hPrefix :
      ∀ i, i < input.length →
        (atDelimiter.tape (0 + (i : Int))).rawValue = some true := by
    intro i hi
    have hRawAt := hRawEncoded i (by rw [← hSuffixLength]; omega)
    have hGet := hGetPrefix i hi
    calc
      (atDelimiter.tape (0 + (i : Int))).rawValue =
          (atDelimiter.tape (i : Int)).rawValue := by simp
      _ = encoded[i]? := hRawAt
      _ = some true := hGet
  have hDelimiter :
      (atDelimiter.tape (0 + (input.length : Int))).rawValue =
        some false := by
    have hRawAt :=
      hRawEncoded input.length (by rw [← hSuffixLength]; omega)
    calc
      (atDelimiter.tape (0 + (input.length : Int))).rawValue =
          (atDelimiter.tape (input.length : Int)).rawValue := by simp
      _ = encoded[input.length]? := hRawAt
      _ = some false := hGetDelimiter
  have hDelimiterRun :=
    VerifierConfiguration.run_locateDelimiter_reaches_setDataOrigin
      M atDelimiter 0 input.length hLocatePhase hLocateHead
      hPrefix hDelimiter
  have hCursorPreserved :=
    VerifierConfiguration.run_locateDelimiter_preserves_prefixCursor
      M atDelimiter 0 input.length hLocatePhase hLocateHead
      hPrefix hDelimiter
  have hTapeOffDelimiter :=
    VerifierConfiguration.run_locateDelimiter_preserves_tape_offDelimiter
      M atDelimiter 0 input.length hLocatePhase hLocateHead
      hPrefix hDelimiter
  have hCursorUniqueAtDelimiter :
      ∀ position,
        VerifierTapeSymbol.hasMarker M
          ((VerifierConfiguration.run M delimiterSteps atDelimiter).tape position)
          .prefixCursor = true →
          position = 0 := by
    intro position hMarker
    have hPreserved := hCursorPreserved position
    rw [hPreserved] at hMarker
    exact hInitialCursorUniqueAt position hMarker
  have hPrefixEndUniqueAtDelimiter :
      ∀ position,
        VerifierTapeSymbol.hasMarker M
          ((VerifierConfiguration.run M delimiterSteps atDelimiter).tape position)
          .prefixEnd = true →
          position = (input.length : Int) := by
    intro position hMarker
    by_cases hDelimiterPosition : position = (input.length : Int)
    · exact hDelimiterPosition
    · have hOther := hTapeOffDelimiter position (by simpa using hDelimiterPosition)
      rw [hOther] at hMarker
      rw [hInitialPrefixEndAbsent position] at hMarker
      contradiction
  have hInputLeSuffix : input.length ≤ suffix.length := by
    omega
  have hNoCursorAtDelimiter :
      ∀ i, 0 < i → i ≤ input.length →
        VerifierTapeSymbol.hasMarker M (atDelimiter.tape (i : Int))
          .prefixCursor = false := by
    intro i hiPositive hiBound
    have hSuffixBound : i ≤ suffix.length :=
      le_trans hiBound hInputLeSuffix
    simpa [Int.zero_add] using
      hInitialNoCursor i hiPositive hSuffixBound
  have hCompose :=
    VerifierConfiguration.run_add_of_all_prefix_steps
      M initialSteps delimiterSteps
      (VerifierConfiguration.initial M encoded) hInitialStepsEncoded
  have hDelimiterSteps :
      ∀ i, i < delimiterSteps →
        ∃ next,
          (VerifierConfiguration.run M i atDelimiter).step M = some next := by
    simpa [delimiterSteps] using hDelimiterRun.2.2.2
  have hAllSteps :=
    VerifierConfiguration.run_all_steps_of_concat
      M (VerifierConfiguration.initial M encoded) atDelimiter
      initialSteps delimiterSteps hInitialRunEncoded
      hInitialStepsEncoded hDelimiterSteps
  have hRunToSetDataOrigin :
      VerifierConfiguration.run M (initialSteps + delimiterSteps)
        (VerifierConfiguration.initial M encoded) =
          VerifierConfiguration.run M delimiterSteps atDelimiter := by
    calc
      VerifierConfiguration.run M (initialSteps + delimiterSteps)
          (VerifierConfiguration.initial M encoded) =
        VerifierConfiguration.run M delimiterSteps
          (VerifierConfiguration.run M initialSteps
            (VerifierConfiguration.initial M encoded)) := hCompose
      _ = VerifierConfiguration.run M delimiterSteps atDelimiter := by
        rw [hInitialRunEncoded]
  have hCount :
      initialSteps + delimiterSteps =
        2 * encoded.length + input.length + 2 := by
    dsimp [initialSteps, delimiterSteps]
    rw [hSuffixLength]
    omega
  have hFinalSteps :
      ∀ i, i < 2 * encoded.length + input.length + 2 →
        ∃ next,
          (VerifierConfiguration.run M i
            (VerifierConfiguration.initial M encoded)).step M = some next := by
    intro i hi
    have hBound : i < initialSteps + delimiterSteps := by
      rw [hCount]
      exact hi
    exact hAllSteps i hBound
  let final :=
    VerifierConfiguration.run M delimiterSteps atDelimiter
  have hFinalRun :
      VerifierConfiguration.run M
        (2 * encoded.length + input.length + 2)
        (VerifierConfiguration.initial M encoded) = final := by
    calc
      VerifierConfiguration.run M
          (2 * encoded.length + input.length + 2)
          (VerifierConfiguration.initial M encoded) =
        VerifierConfiguration.run M (initialSteps + delimiterSteps)
          (VerifierConfiguration.initial M encoded) := by
            rw [← hCount]
      _ = final := by
        exact hRunToSetDataOrigin
  have hFinalPhase : final.control.phase = VerifierPhase.setDataOrigin := by
    dsimp [final]
    exact hDelimiterRun.1
  have hFinalHead : final.head = (input.length : Int) + 1 := by
    dsimp [final]
    simpa using hDelimiterRun.2.1
  have hFinalAbsent : final.coreMarkersAbsent M := by
    have hAbsentRun :=
      VerifierConfiguration.run_fromInitial_setDataOrigin_coreMarkersAbsent
        M (2 * encoded.length + input.length + 2) encoded
        (by rw [hFinalRun]; exact hFinalPhase)
    rw [← hFinalRun]
    exact hAbsentRun
  have hFinalPrefixEnd :
      VerifierTapeSymbol.hasMarker M (final.tape (input.length : Int))
        .prefixEnd = true := by
    change VerifierTapeSymbol.hasMarker M
      ((VerifierConfiguration.run M delimiterSteps atDelimiter).tape
        (input.length : Int)) .prefixEnd = true
    simpa [Int.zero_add] using hDelimiterRun.2.2.1
  have hFinalCursor :
      VerifierTapeSymbol.hasMarker M (final.tape 0) .prefixCursor = true := by
    change VerifierTapeSymbol.hasMarker M
      ((VerifierConfiguration.run M delimiterSteps atDelimiter).tape 0)
      .prefixCursor = true
    rw [hCursorPreserved 0]
    exact hInitialCursor
  have hFinalNoCursor :
      ∀ i, 0 < i → i ≤ input.length →
        VerifierTapeSymbol.hasMarker M (final.tape (i : Int))
          .prefixCursor = false := by
    intro i hiPositive hiBound
    change VerifierTapeSymbol.hasMarker M
      ((VerifierConfiguration.run M delimiterSteps atDelimiter).tape (i : Int))
      .prefixCursor = false
    rw [hCursorPreserved (i : Int)]
    exact hNoCursorAtDelimiter i hiPositive hiBound
  have hFinalPayloadWorkBlank :
      (final.tape ((input.length + 1 : Nat) : Int)).workValue M =
        M.blankSymbol := by
    have hTargetOffDelimiter :
        ((input.length + 1 : Nat) : Int) ≠ (input.length : Int) := by
      exact_mod_cast (Nat.ne_of_gt (Nat.lt_succ_self input.length))
    change
      ((VerifierConfiguration.run M delimiterSteps atDelimiter).tape
        ((input.length + 1 : Nat) : Int)).workValue M = M.blankSymbol
    rw [hTapeOffDelimiter _ (by simpa using hTargetOffDelimiter)]
    exact hInitialAllSuffixWorkBlank input.length

  have hFinalAllWorkBlank :
      ∀ position, (final.tape position).workValue M = M.blankSymbol := by
    intro position
    change
      ((VerifierConfiguration.run M delimiterSteps atDelimiter).tape
        position).workValue M = M.blankSymbol
    exact
      (VerifierConfiguration.run_locateDelimiter_preserves_workValue
        M atDelimiter 0 input.length hLocatePhase hLocateHead
        hPrefix hDelimiter position).trans
        (hInitialAllWorkBlank position)

  have hFinalRawSuffix :
      ∀ i, i < input.length + witness.length →
        (final.tape ((input.length + 1 + i : Nat) : Int)).rawValue =
          (input ++ witness)[i]? := by
    intro i hi
    let position := input.length + 1 + i
    have hIndexBound : position < encoded.length := by
      dsimp [position]
      rw [hEncodedLength]
      omega
    have hPositionNe :
        (position : Int) ≠ (input.length : Int) := by
      dsimp [position]
      omega
    have hTape :=
      hTapeOffDelimiter (position : Int) (by simpa using hPositionNe)
    have hRaw := hRawEncoded position hIndexBound
    change
      (final.tape (position : Int)).rawValue = (input ++ witness)[i]?
    dsimp [final]
    calc
      ((VerifierConfiguration.run M delimiterSteps atDelimiter).tape
          (position : Int)).rawValue =
        (atDelimiter.tape (position : Int)).rawValue := by
          exact congrArg VerifierTapeSymbol.rawValue hTape
      _ = encoded[position]? := hRaw
      _ = (input ++ witness)[i]? := hGetPayload i hi
  have hFinalUniquePrefixCursor :
      final.uniqueMarkerAt M .prefixCursor 0 := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · exact hFinalCursor
    · intro position hMarker
      change (final.tape position).hasMarker M .prefixCursor = true at hMarker
      exact hCursorUniqueAtDelimiter position hMarker
  have hFinalUniquePrefixEnd :
      final.uniqueMarkerAt M .prefixEnd (input.length : Int) := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · exact hFinalPrefixEnd
    · intro position hMarker
      change (final.tape position).hasMarker M .prefixEnd = true at hMarker
      exact hPrefixEndUniqueAtDelimiter position hMarker
  exact ⟨final, hFinalRun, hFinalPhase, hFinalHead, hFinalAbsent,
    hFinalPrefixEnd, hFinalCursor, hFinalNoCursor, hFinalRawSuffix,
    hFinalPayloadWorkBlank, hFinalAllWorkBlank, hFinalUniquePrefixCursor,
    hFinalUniquePrefixEnd,
    (by simpa [encoded] using hFinalSteps)⟩

/--
The canonical encoded input/witness execution reaches .setDataOrigin with
the global marker-absence precondition, so the very next transition
initializes unique origin, dataCursor, and workHead markers immediately
to the right of the unary delimiter.
-/
theorem VerifierConfiguration.run_encodedInputWitness_initializesCoreMarkers
    (M : NTM q g) (input witness : Input) :
    ∃ reached next,
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input witness).length +
          input.length + 2)
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = reached ∧
      reached.head = (input.length : Int) + 1 ∧
      reached.control.phase = VerifierPhase.setDataOrigin ∧
      reached.step M = some next ∧
      next.control.phase = .returnToPrefixCursor ∧
      next.head = (input.length : Int) ∧
      next.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      next.uniqueMarkerAt M .dataCursor ((input.length : Int) + 1) ∧
      next.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      (∀ position,
        (next.tape position).hasMarker M .rawCursor = false) ∧
      VerifierTapeSymbol.hasMarker M (next.tape (input.length : Int))
        .prefixEnd = true ∧
      VerifierTapeSymbol.hasMarker M (next.tape 0) .prefixCursor = true ∧
      (∀ i, 0 < i → i ≤ input.length →
        VerifierTapeSymbol.hasMarker M (next.tape (i : Int))
          .prefixCursor = false) ∧
      (∀ i, i < input.length + witness.length →
        (next.tape ((input.length + 1 + i : Nat) : Int)).rawValue =
          (input ++ witness)[i]?) ∧
      (next.tape ((input.length + 1 : Nat) : Int)).workValue M =
        M.blankSymbol ∧
      (∀ position, (next.tape position).workValue M = M.blankSymbol) ∧
      next.uniqueMarkerAt M .prefixCursor 0 ∧
      next.uniqueMarkerAt M .prefixEnd (input.length : Int) ∧
      VerifierControlState.initialBlockAccumulator M next.control := by
  obtain ⟨reached, hReach⟩ :=
    VerifierConfiguration.run_encodedInputWitness_reaches_setDataOrigin_coreMarkersAbsent
      M input witness
  rcases hReach with ⟨hRun, hPhase, hHead, hRest⟩
  rcases hRest with ⟨hAbsent, hRest⟩
  rcases hRest with ⟨hPrefixEndReached, hRest⟩
  rcases hRest with ⟨hCursorReached, hNoCursorReached, hRawSuffixReached,
    hFinalPayloadWorkBlank, hReachedAllWorkBlank,
    hPrefixCursorUniqueReached,
    hPrefixEndUniqueReached, hInitialSteps⟩
  rcases hPrefixCursorUniqueReached with ⟨_, hPrefixCursorUniqueAtReached⟩
  rcases hPrefixEndUniqueReached with ⟨_, hPrefixEndUniqueAtReached⟩
  change
    (∀ position, (reached.tape position).hasMarker M .origin = false) ∧
    (∀ position, (reached.tape position).hasMarker M .dataCursor = false) ∧
    (∀ position, (reached.tape position).hasMarker M .workHead = false) ∧
    (∀ position, (reached.tape position).hasMarker M .rawCursor = false)
      at hAbsent
  rcases hAbsent with
    ⟨hOriginAbsent, hDataCursorAbsent, hWorkHeadAbsent, hRawCursorAbsent⟩
  obtain ⟨next, hStep, hNextPhase, hNextHead, hTapeOther,
      hOriginUnique, hDataCursorUnique, hWorkHeadUnique, hRawAtHead,
      hWorkValueTrack, hPrefixCursorTrack, hPrefixEndTrack,
      hRawCursorTrack⟩ :=
    VerifierConfiguration.step_setDataOrigin
      M reached hPhase hOriginAbsent hDataCursorAbsent hWorkHeadAbsent
      hRawCursorAbsent
  have hInitialPristine :
      VerifierControlState.initialBlockAccumulator M
        (VerifierConfiguration.initial M (encodeInputWitness input witness)).control := by
    simp [VerifierConfiguration.initial,
      VerifierControlState.initialBlockAccumulator,
      VerifierControlState.initial]
  have hReachBeforeRead :
      VerifierPhase.beforeFirstCertificateRead reached.control.phase := by
    simp [VerifierPhase.beforeFirstCertificateRead, hPhase]
  have hReachedPristine :
      VerifierControlState.initialBlockAccumulator M reached.control := by
    rw [← hRun]
    exact VerifierConfiguration.run_preserves_initialBlockAccumulator_of_beforeFirstEndpoint
      M (2 * (encodeInputWitness input witness).length +
          input.length + 2)
      (VerifierConfiguration.initial M (encodeInputWitness input witness))
      hInitialPristine hInitialSteps (by
        rw [hRun]
        exact hReachBeforeRead)
  have hInitializedPristine :=
    VerifierConfiguration.step_preserves_initialBlockAccumulator
      M reached next
      (by simp [VerifierPhase.beforeFirstCertificateRead, hPhase])
      hReachedPristine hStep
  have hNextHeadInput : next.head = (input.length : Int) := by
    calc
      next.head = moveHead reached.head .left := hNextHead
      _ = moveHead ((input.length : Int) + 1) .left := by rw [hHead]
      _ = (input.length : Int) := by simp [moveHead]
  have hPrefixEndNext :
      VerifierTapeSymbol.hasMarker M (next.tape (input.length : Int))
        .prefixEnd = true := by
    have hPosition : (input.length : Int) ≠ reached.head := by
      rw [hHead]
      omega
    rw [hTapeOther (input.length : Int) hPosition]
    exact hPrefixEndReached
  have hCursorNext :
      VerifierTapeSymbol.hasMarker M (next.tape 0) .prefixCursor = true := by
    have hPosition : (0 : Int) ≠ reached.head := by
      rw [hHead]
      omega
    rw [hTapeOther 0 hPosition]
    exact hCursorReached
  have hNextPayloadWorkBlank :
      (next.tape ((input.length + 1 : Nat) : Int)).workValue M =
        M.blankSymbol := by
    calc
      (next.tape ((input.length + 1 : Nat) : Int)).workValue M =
          (reached.tape ((input.length + 1 : Nat) : Int)).workValue M :=
        hWorkValueTrack _
      _ = M.blankSymbol := hFinalPayloadWorkBlank
  have hNextAllWorkBlank :
      ∀ position, (next.tape position).workValue M = M.blankSymbol := by
    intro position
    calc
      (next.tape position).workValue M =
          (reached.tape position).workValue M := hWorkValueTrack position
      _ = M.blankSymbol := hReachedAllWorkBlank position

  have hRawSuffixNext :
      ∀ i, i < input.length + witness.length →
        (next.tape ((input.length + 1 + i : Nat) : Int)).rawValue =
          (input ++ witness)[i]? := by
    intro i hi
    by_cases hZero : i = 0
    · subst i
      have hFirstPayloadPosition :
          ((input.length + 1 + 0 : Nat) : Int) = reached.head := by
        simp [hHead]
      have hRawAtReachHead :
          (reached.tape reached.head).rawValue =
            (input ++ witness)[0]? := by
        simpa [hFirstPayloadPosition] using hRawSuffixReached 0 hi
      calc
        (next.tape ((input.length + 1 + 0 : Nat) : Int)).rawValue =
            (next.tape reached.head).rawValue := by
              rw [hFirstPayloadPosition]
        _ = (input ++ witness)[0]? :=
          hRawAtHead.trans hRawAtReachHead
    · have hPosition :
          ((input.length + 1 + i : Nat) : Int) ≠ reached.head := by
        rw [hHead]
        omega
      rw [hTapeOther _ hPosition]
      exact hRawSuffixReached i hi
  have hNoCursorNext :
      ∀ i, 0 < i → i ≤ input.length →
        VerifierTapeSymbol.hasMarker M (next.tape (i : Int))
          .prefixCursor = false := by
    intro i hiPositive hiBound
    have hPosition : (i : Int) ≠ reached.head := by
      rw [hHead]
      omega
    rw [hTapeOther (i : Int) hPosition]
    exact hNoCursorReached i hiPositive hiBound
  have hNextCursorUnique :
      next.uniqueMarkerAt M .prefixCursor 0 := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · exact hCursorNext
    · intro position hMarker
      have hReachedMarker :
          (reached.tape position).hasMarker M .prefixCursor = true := by
        calc
          (reached.tape position).hasMarker M .prefixCursor =
              (next.tape position).hasMarker M .prefixCursor :=
            (hPrefixCursorTrack position).symm
          _ = true := hMarker
      exact hPrefixCursorUniqueAtReached position hReachedMarker
  have hNextPrefixEndUnique :
      next.uniqueMarkerAt M .prefixEnd (input.length : Int) := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · exact hPrefixEndNext
    · intro position hMarker
      have hReachedMarker :
          (reached.tape position).hasMarker M .prefixEnd = true := by
        calc
          (reached.tape position).hasMarker M .prefixEnd =
              (next.tape position).hasMarker M .prefixEnd :=
            (hPrefixEndTrack position).symm
          _ = true := hMarker
      exact hPrefixEndUniqueAtReached position hReachedMarker
  refine ⟨reached, next, hRun, hHead, hPhase, hStep,
    hNextPhase, hNextHeadInput, ?_, ?_, ?_, hRawCursorTrack,
    hPrefixEndNext, hCursorNext, hNoCursorNext, ?_,
    hNextPayloadWorkBlank, hNextAllWorkBlank, hNextCursorUnique,
    hNextPrefixEndUnique, hInitializedPristine⟩
  · simpa [hHead] using hOriginUnique
  · simpa [hHead] using hDataCursorUnique
  · simpa [hHead] using hWorkHeadUnique
  · exact hRawSuffixNext

/--
For the canonical encoded input/witness string, the actual verifier run reaches
.setDataOrigin, initializes the core markers, then returns to the first-cell
prefix cursor and enters .copyInput. The return scan takes exactly
|input| + 1 steps and does not modify the tape.
-/
theorem VerifierConfiguration.run_encodedInputWitness_reaches_copyInput
    (M : NTM q g) (input witness : Input) :
    ∃ reached initialized copied,
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input witness).length +
          input.length + 2)
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = reached ∧
      reached.step M = some initialized ∧
      initialized.control.phase = VerifierPhase.returnToPrefixCursor ∧
      initialized.head = (input.length : Int) ∧
      initialized.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      initialized.uniqueMarkerAt M .dataCursor ((input.length : Int) + 1) ∧
      initialized.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      VerifierConfiguration.run M (input.length + 1) initialized = copied ∧
      copied.control.phase = VerifierPhase.copyInput ∧
      copied.head = 0 ∧
      VerifierTapeSymbol.hasMarker M
        (copied.tape (input.length : Int)) .prefixEnd = true ∧
      (∀ position, copied.tape position = initialized.tape position) ∧
      (∀ i, i < input.length + witness.length →
        (copied.tape ((input.length + 1 + i : Nat) : Int)).rawValue =
          (input ++ witness)[i]?) ∧
      (copied.tape ((input.length + 1 : Nat) : Int)).workValue M =
        M.blankSymbol ∧
      (∀ position, (copied.tape position).workValue M = M.blankSymbol) ∧
      copied.uniqueMarkerAt M .prefixCursor 0 ∧
      copied.uniqueMarkerAt M .prefixEnd (input.length : Int) ∧
      (∀ position,
        (copied.tape position).hasMarker M .rawCursor = false) ∧
      VerifierControlState.initialBlockAccumulator M copied.control := by
  obtain ⟨reached, initialized, hInitialRun, hReachedHead, hSetPhase,
      hSetStep, hReturnPhase, hReturnHead,
      ⟨hOriginAt, hOriginUnique⟩,
      ⟨hDataCursorAt, hDataCursorUnique⟩,
      ⟨hWorkHeadAt, hWorkHeadUnique⟩,
      hRawCursorAbsent, hPrefixEndInitialized, hCursorAtZero, hNoCursor,
      hRawSuffixInitialized, hInitialPayloadWorkBlank,
      hInitialAllWorkBlank, hCursorUniqueInitialized, hPrefixEndUniqueInitialized,
      hInitializedPristine⟩ :=
    VerifierConfiguration.run_encodedInputWitness_initializesCoreMarkers
      M input witness
  obtain ⟨copied, hReturnRun, hCopyPhase, hCopyHead,
      hTapePreserved, hReturnSteps⟩ :=
    VerifierConfiguration.run_returnToPrefixCursor_reaches_copyInput
      M initialized 0 input.length hReturnPhase
      (by simpa using hReturnHead) hCursorAtZero
      (by
        intro i hiPositive hiBound
        simpa [Int.zero_add] using hNoCursor i hiPositive hiBound)
  have hCopiedPristine :
      VerifierControlState.initialBlockAccumulator M copied.control := by
    have hCopyPhaseOnRun :
        VerifierPhase.beforeFirstCertificateRead
          (VerifierConfiguration.run M (input.length + 1) initialized).control.phase := by
      rw [hReturnRun]
      simp [VerifierPhase.beforeFirstCertificateRead, hCopyPhase]
    have hPristineRun :=
      VerifierConfiguration.run_preserves_initialBlockAccumulator_of_beforeFirstEndpoint
        M (input.length + 1) initialized hInitializedPristine
        hReturnSteps hCopyPhaseOnRun
    rw [hReturnRun] at hPristineRun
    exact hPristineRun
  have hPrefixEndCopied :
      VerifierTapeSymbol.hasMarker M
        (copied.tape (input.length : Int)) .prefixEnd = true := by
    rw [hTapePreserved (input.length : Int)]
    exact hPrefixEndInitialized
  have hRawSuffixCopied :
      ∀ i, i < input.length + witness.length →
        (copied.tape ((input.length + 1 + i : Nat) : Int)).rawValue =
          (input ++ witness)[i]? := by
    intro i hi
    rw [hTapePreserved ((input.length + 1 + i : Nat) : Int)]
    exact hRawSuffixInitialized i hi
  have hCopiedPayloadWorkBlank :
      (copied.tape ((input.length + 1 : Nat) : Int)).workValue M =
        M.blankSymbol := by
    rw [hTapePreserved]
    exact hInitialPayloadWorkBlank
  have hCopiedAllWorkBlank :
      ∀ position, (copied.tape position).workValue M = M.blankSymbol := by
    intro position
    rw [hTapePreserved position]
    exact hInitialAllWorkBlank position
  have hCopiedRawCursorAbsent :
      ∀ position, (copied.tape position).hasMarker M .rawCursor = false := by
    intro position
    rw [hTapePreserved position]
    exact hRawCursorAbsent position
  have hCopiedCursorUnique :
      copied.uniqueMarkerAt M .prefixCursor 0 := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · rw [hTapePreserved 0]
      exact hCursorUniqueInitialized.1
    · intro position hMarker
      change (copied.tape position).hasMarker M .prefixCursor = true at hMarker
      rw [hTapePreserved position] at hMarker
      exact hCursorUniqueInitialized.2 position hMarker
  have hCopiedPrefixEndUnique :
      copied.uniqueMarkerAt M .prefixEnd (input.length : Int) := by
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · rw [hTapePreserved (input.length : Int)]
      exact hPrefixEndUniqueInitialized.1
    · intro position hMarker
      change (copied.tape position).hasMarker M .prefixEnd = true at hMarker
      rw [hTapePreserved position] at hMarker
      exact hPrefixEndUniqueInitialized.2 position hMarker
  refine ⟨reached, initialized, copied, hInitialRun, hSetStep,
    hReturnPhase, hReturnHead, ⟨hOriginAt, hOriginUnique⟩,
    ⟨hDataCursorAt, hDataCursorUnique⟩,
    ⟨hWorkHeadAt, hWorkHeadUnique⟩,
    hReturnRun, hCopyPhase, ?_, hPrefixEndCopied,
    hTapePreserved, hRawSuffixCopied, hCopiedPayloadWorkBlank,
    hCopiedAllWorkBlank, hCopiedCursorUnique, hCopiedPrefixEndUnique,
    hCopiedRawCursorAbsent, hCopiedPristine⟩
  simpa using hCopyHead

/-- Indexing into the left operand of an append stays in that operand. -/
theorem list_getElem?_append_left_of_lt
    (left right : List Bool) (i : Nat) (h : i < left.length) :
    (left ++ right)[i]? = left[i]? := by
  induction left generalizing i with
  | nil =>
      simp at h
  | cons first rest ih =>
      cases i with
      | zero =>
          rfl
      | succ i =>
          have hRest : i < rest.length := by simpa using h
          simpa using ih i hRest

/-- Indexing into the right operand of an append adjusts by the left length. -/
theorem list_getElem?_append_right_of_ge
    (left right : List Bool) (i : Nat) (h : left.length ≤ i) :
    (left ++ right)[i]? = right[i - left.length]? := by
  induction left generalizing i with
  | nil =>
      simp
  | cons first rest ih =>
      cases i with
      | zero =>
          simp at h
      | succ i =>
          have hRest : rest.length ≤ i := by
            simp at h
            omega
          have hOffset :
              Nat.succ i - (rest.length + 1) = i - rest.length := by
            omega
          simpa [List.cons_append, List.length, hOffset] using ih i hRest

/-- Read an encoded finite field at one position. -/
theorem encodeFinBits_getElem?_eq (n : Nat) (bits : Fin n → Bool)
    (index : Nat) (hIndex : index < n) :
    (encodeFinBits n bits)[index]? =
      some (bits ⟨index, hIndex⟩) := by
  induction n generalizing index with
  | zero =>
      omega
  | succ n ih =>
      cases index with
      | zero =>
          simp [encodeFinBits]
      | succ index =>
          have hTail : index < n := by omega
          simpa [encodeFinBits] using
            (ih (fun i => bits i.succ) index hTail)

/-- The first flattened action-block bit is its tag. -/
theorem flattenNTMActionBitBlock_getElem?_tag
    (q g : Nat) (block : NTMActionBitBlock q g) :
    (flattenNTMActionBitBlock q g block)[0]? = some block.tag := by
  simp [flattenNTMActionBitBlock]

/-- The state field occupies the q positions immediately after the tag. -/
theorem flattenNTMActionBitBlock_getElem?_state
    (q g : Nat) (block : NTMActionBitBlock q g) (i : Fin q) :
    (flattenNTMActionBitBlock q g block)[i.val + 1]? =
      some (block.stateBits i) := by
  simp only [flattenNTMActionBitBlock, Nat.add_one,
    List.getElem?_cons_succ]
  rw [List.append_assoc]
  have hStateLength :
      (encodeFinBits q block.stateBits).length = q :=
    encodeFinBits_length q block.stateBits
  have hIndex : i.val < (encodeFinBits q block.stateBits).length := by
    simpa [hStateLength] using i.isLt
  rw [list_getElem?_append_left_of_lt
    (encodeFinBits q block.stateBits)
    (encodeFinBits g block.symbolBits ++ encodeFinBits 3 block.moveBits)
    i.val hIndex]
  exact encodeFinBits_getElem?_eq q block.stateBits i.val i.isLt

/-- The symbol field follows the q-bit state field. -/
theorem flattenNTMActionBitBlock_getElem?_symbol
    (q g : Nat) (block : NTMActionBitBlock q g) (i : Fin g) :
    (flattenNTMActionBitBlock q g block)[q + i.val + 1]? =
      some (block.symbolBits i) := by
  simp only [flattenNTMActionBitBlock, Nat.add_one,
    List.getElem?_cons_succ]
  rw [List.append_assoc]
  have hStateLength :
      (encodeFinBits q block.stateBits).length = q :=
    encodeFinBits_length q block.stateBits
  have hSymbolLength :
      (encodeFinBits g block.symbolBits).length = g :=
    encodeFinBits_length g block.symbolBits
  rw [list_getElem?_append_right_of_ge
    (encodeFinBits q block.stateBits)
    (encodeFinBits g block.symbolBits ++ encodeFinBits 3 block.moveBits)
    (q + i.val) (by rw [hStateLength]; omega)]
  have hShift :
      q + i.val - (encodeFinBits q block.stateBits).length = i.val := by
    rw [hStateLength]
    omega
  rw [hShift]
  rw [list_getElem?_append_left_of_lt
    (encodeFinBits g block.symbolBits)
    (encodeFinBits 3 block.moveBits) i.val (by
      simpa [hSymbolLength] using i.isLt)]
  exact encodeFinBits_getElem?_eq g block.symbolBits i.val i.isLt

/-- The movement field follows the q-bit state and g-bit symbol fields. -/
theorem flattenNTMActionBitBlock_getElem?_move
    (q g : Nat) (block : NTMActionBitBlock q g) (i : Fin 3) :
    (flattenNTMActionBitBlock q g block)[q + g + i.val + 1]? =
      some (block.moveBits i) := by
  simp only [flattenNTMActionBitBlock, Nat.add_one,
    List.getElem?_cons_succ]
  rw [List.append_assoc]
  have hStateLength :
      (encodeFinBits q block.stateBits).length = q :=
    encodeFinBits_length q block.stateBits
  have hSymbolLength :
      (encodeFinBits g block.symbolBits).length = g :=
    encodeFinBits_length g block.symbolBits
  rw [list_getElem?_append_right_of_ge
    (encodeFinBits q block.stateBits)
    (encodeFinBits g block.symbolBits ++ encodeFinBits 3 block.moveBits)
    (q + g + i.val) (by rw [hStateLength]; omega)]
  have hAfterState :
      q + g + i.val - (encodeFinBits q block.stateBits).length =
        g + i.val := by
    rw [hStateLength]
    omega
  rw [hAfterState]
  rw [list_getElem?_append_right_of_ge
    (encodeFinBits g block.symbolBits)
    (encodeFinBits 3 block.moveBits)
    (g + i.val) (by rw [hSymbolLength]; omega)]
  have hAfterSymbol :
      g + i.val - (encodeFinBits g block.symbolBits).length = i.val := by
    rw [hSymbolLength]
    omega
  rw [hAfterSymbol]
  exact encodeFinBits_getElem?_eq 3 block.moveBits i.val i.isLt

/--
A finite-control buffer whose positions match the flattened fixed-width
block reconstructs exactly that NTM action-block structure.
-/
theorem VerifierControlState.bufferedBlock_eq_of_flatten
    (control : VerifierControlState q g)
    (block : NTMActionBitBlock q g)
    (hBuffer : ∀ i, ∀ hIndex : i < NTMActionBitBlock.width q g,
      (flattenNTMActionBitBlock q g block)[i]? =
        some (control.blockBuffer ⟨i, hIndex⟩)) :
    control.bufferedBlock = block := by
  cases block with
  | mk tag stateBits symbolBits moveBits =>
      have hZero : 0 < NTMActionBitBlock.width q g := by
        simp [NTMActionBitBlock.width]
      have hTag :
          control.blockBuffer ⟨0, by omega⟩ = tag := by
        have hFlat := flattenNTMActionBitBlock_getElem?_tag q g
          ⟨tag, stateBits, symbolBits, moveBits⟩
        have hStored := hBuffer 0 hZero
        exact (Option.some.inj (hFlat.symm.trans hStored)).symm

      have hState :
          (fun i : Fin q =>
            control.blockBuffer ⟨i.val + 1, by
              have hi := i.isLt
              simp [NTMActionBitBlock.width]
              omega⟩) = stateBits := by
        funext i
        have hIndex : i.val + 1 < NTMActionBitBlock.width q g := by
          simp [NTMActionBitBlock.width]
          omega
        have hFlat := flattenNTMActionBitBlock_getElem?_state q g
          ⟨tag, stateBits, symbolBits, moveBits⟩ i
        have hStored := hBuffer (i.val + 1) hIndex
        exact (Option.some.inj (hFlat.symm.trans hStored)).symm

      have hSymbol :
          (fun i : Fin g =>
            control.blockBuffer ⟨q + i.val + 1, by
              have hi := i.isLt
              simp [NTMActionBitBlock.width]
              omega⟩) = symbolBits := by
        funext i
        have hIndex : q + i.val + 1 < NTMActionBitBlock.width q g := by
          simp [NTMActionBitBlock.width]
          omega
        have hFlat := flattenNTMActionBitBlock_getElem?_symbol q g
          ⟨tag, stateBits, symbolBits, moveBits⟩ i
        have hStored := hBuffer (q + i.val + 1) hIndex
        exact (Option.some.inj (hFlat.symm.trans hStored)).symm

      have hMove :
          (fun i : Fin 3 =>
            control.blockBuffer ⟨q + g + i.val + 1, by
              have hi := i.isLt
              change q + g + i.val + 1 < q + g + 4
              omega⟩) = moveBits := by
        funext i
        have hIndex : q + g + i.val + 1 < NTMActionBitBlock.width q g := by
          have hi := i.isLt
          change q + g + i.val + 1 < q + g + 4
          omega
        have hFlat := flattenNTMActionBitBlock_getElem?_move q g
          ⟨tag, stateBits, symbolBits, moveBits⟩ i
        have hStored := hBuffer (q + g + i.val + 1) hIndex
        exact (Option.some.inj (hFlat.symm.trans hStored)).symm

      simp [VerifierControlState.bufferedBlock, hTag, hState,
        hSymbol, hMove]

/-- Taking the full left operand of an append returns that operand. -/
theorem list_take_append_left_eq {α : Type} (left right : List α) :
    (left ++ right).take left.length = left := by
  induction left with
  | nil =>
      simp
  | cons head tail ih =>
      simp [ih]

/--
The flattened encoding of a nonempty block certificate begins with exactly
the flattened encoding of its first block.
-/
theorem NTM.flattenBitPathCertificate_take_cons
    (M : NTM q g) (block : NTMActionBitBlock q g)
    (rest : NTMBitPathCertificate q g) :
    (M.flattenBitPathCertificate (block :: rest)).take
        (NTMActionBitBlock.width q g) =
      flattenNTMActionBitBlock q g block := by
  change
    (flattenNTMActionBitBlock q g block ++
      M.flattenBitPathCertificate rest).take
        (NTMActionBitBlock.width q g) =
      flattenNTMActionBitBlock q g block
  rw [← flattenNTMActionBitBlock_length q g block]
  exact list_take_append_left_eq
    (flattenNTMActionBitBlock q g block)
    (M.flattenBitPathCertificate rest)

/--
For the canonical path-level encoding, the first |block|-bit prefix of its
flat serialization is exactly the first path symbol's flattened block.
-/
theorem NTM.flattenBitPathCertificate_encodePathCertificate_take_head
    (M : NTM q g) (choice : Option (NTMAction q g))
    (rest : NTMPathCertificate q g) :
    (M.flattenBitPathCertificate
      (M.encodePathCertificate (choice :: rest))).take
        (NTMActionBitBlock.width q g) =
      flattenNTMActionBitBlock q g
        (encodeNTMActionBitBlock q g choice) := by
  change
    (M.flattenBitPathCertificate
      (encodeNTMActionBitBlock q g choice ::
        M.encodePathCertificate rest)).take
        (NTMActionBitBlock.width q g) =
      flattenNTMActionBitBlock q g
        (encodeNTMActionBitBlock q g choice)
  exact NTM.flattenBitPathCertificate_take_cons M
    (encodeNTMActionBitBlock q g choice)
    (M.encodePathCertificate rest)

/--
The canonical encoded instance reaches .seekDataCursorForWitness after the
instance bits have been copied to the work track. For a nonempty instance,
the finite-list theorem is instantiated with tailLength = |input| - 1;
for an empty instance, .copyInput is already at .prefixEnd and takes the
direct transition.
-/
theorem VerifierConfiguration.run_encodedInputWitness_reaches_seekDataCursorForWitness
    (M : NTM q g) (input witness : Input) :
    ∃ reached initialized copied afterCopy next,
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input witness).length +
          input.length + 2)
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = reached ∧
      reached.step M = some initialized ∧
      initialized.control.phase = VerifierPhase.returnToPrefixCursor ∧
      VerifierConfiguration.run M (input.length + 1) initialized = copied ∧
      copied.control.phase = .copyInput ∧
      copied.head = 0 ∧
      copied.uniqueMarkerAt M .prefixCursor 0 ∧
      copied.uniqueMarkerAt M .prefixEnd (input.length : Int) ∧
      copied.uniqueMarkerAt M .dataCursor ((input.length : Int) + 1) ∧
      (∀ i, i < input.length + witness.length →
        (copied.tape ((input.length + 1 + i : Nat) : Int)).rawValue =
          (input ++ witness)[i]?) ∧
      VerifierConfiguration.run M
        (input.length * (2 * (input.length - 1) + 7)) copied = afterCopy ∧
      afterCopy.control.phase = .copyInput ∧
      afterCopy.head = (input.length : Int) ∧
      afterCopy.uniqueMarkerAt M .prefixCursor (input.length : Int) ∧
      afterCopy.uniqueMarkerAt M .prefixEnd (input.length : Int) ∧
      afterCopy.uniqueMarkerAt M .dataCursor
        ((2 * input.length + 1 : Nat) : Int) ∧
      afterCopy.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      afterCopy.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      (∀ position,
        (afterCopy.tape position).hasMarker M .rawCursor = false) ∧
      (∀ i, i < input.length →
        ∃ bit, input[i]? = some bit ∧
          (afterCopy.tape ((input.length + 1 + i : Nat) : Int)).workValue M =
            M.encodeBit bit) ∧
      (afterCopy.tape ((input.length + 1 : Nat) : Int)).workValue M =
        (M.initialConfig input).tape (M.initialConfig input).head ∧
      (∀ position, position < (input.length : Int) + 1 →
        (afterCopy.tape position).workValue M = M.blankSymbol) ∧
      (∀ position, ((2 * input.length + 1 : Nat) : Int) ≤ position →
        (afterCopy.tape position).workValue M = M.blankSymbol) ∧
      (∀ i, i < witness.length →
        (afterCopy.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue =
          witness[i]?) ∧
      afterCopy.step M = some next ∧
      next.control.phase = .seekDataCursorForWitness ∧
      next.head = ((input.length + 1 : Nat) : Int) ∧
      (∀ position, next.tape position = afterCopy.tape position) ∧
      next.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      next.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      VerifierControlState.initialBlockAccumulator M next.control := by
  obtain ⟨reached, initialized, copied, hInitialRun, hSetStep,
      hReturnPhase, hReturnHead,
      hOriginUnique, hDataUnique, hWorkUnique,
      hReturnRun, hCopyPhase, hCopyHead, hPrefixEndAtCopied,
      hTapePreserved, hRawSuffixCopied, hCopiedPayloadWorkBlank,
      hCopiedAllWorkBlank, hPrefixCursorUnique, hPrefixEndUnique,
      hCopiedRawCursorAbsent, hCopiedPristine⟩ :=
    VerifierConfiguration.run_encodedInputWitness_reaches_copyInput
      M input witness
  have hCopiedDataUnique :
      copied.uniqueMarkerAt M .dataCursor ((input.length : Int) + 1) := by
    rcases hDataUnique with ⟨hDataAt, hDataUniqueAt⟩
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · have hAt :
          (initialized.tape ((input.length : Int) + 1)).hasMarker
            M .dataCursor = true := by
        simpa [VerifierConfiguration.markerAt] using hDataAt
      rw [hTapePreserved ((input.length : Int) + 1)]
      exact hAt
    · intro position hMarker
      have hInitializedMarker :
          (initialized.tape position).hasMarker M .dataCursor = true := by
        rw [← hTapePreserved position]
        exact hMarker
      exact hDataUniqueAt position (by
        simpa [VerifierConfiguration.markerAt] using hInitializedMarker)

  have hCopiedOriginUnique :
      copied.uniqueMarkerAt M .origin ((input.length : Int) + 1) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := initialized) (after := copied)
      .origin ((input.length : Int) + 1) hTapePreserved hOriginUnique
  have hCopiedWorkHeadUnique :
      copied.uniqueMarkerAt M .workHead ((input.length : Int) + 1) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := initialized) (after := copied)
      .workHead ((input.length : Int) + 1) hTapePreserved hWorkUnique

  have hInputAppendPrefix :
      ∀ i, i < input.length →
        (input ++ witness)[i]? = input[i]? := by
    intro i hi
    exact list_getElem?_append_left_of_lt input witness i hi

  have hInputAppendSuffix :
      ∀ i, (input ++ witness)[input.length + i]? = witness[i]? := by
    intro i
    have hAppend :=
      list_getElem?_append_right_of_ge
        input witness (input.length + i) (by omega)
    have hIndex : input.length + i - input.length = i := by omega
    simpa [hIndex] using hAppend

  by_cases hInputEmpty : input.length = 0
  · have hAfterCopyRun :
        VerifierConfiguration.run M
          (input.length * (2 * (input.length - 1) + 7)) copied = copied := by
      simp [hInputEmpty, VerifierConfiguration.run]
    have hAfterCopyHead : copied.head = (input.length : Int) := by
      simpa [hInputEmpty] using hCopyHead
    have hAfterPrefixCursorUnique :
        copied.uniqueMarkerAt M .prefixCursor (input.length : Int) := by
      simpa [hInputEmpty] using hPrefixCursorUnique
    have hAfterPrefixEndUnique :
        copied.uniqueMarkerAt M .prefixEnd (input.length : Int) := by
      exact hPrefixEndUnique
    have hAfterDataUnique :
        copied.uniqueMarkerAt M .dataCursor
          ((2 * input.length + 1 : Nat) : Int) := by
      simpa [hInputEmpty] using hCopiedDataUnique
    have hAfterOriginUnique :
        copied.uniqueMarkerAt M .origin ((input.length : Int) + 1) := by
      simpa [hInputEmpty] using hCopiedOriginUnique
    have hAfterWorkHeadUnique :
        copied.uniqueMarkerAt M .workHead ((input.length : Int) + 1) := by
      simpa [hInputEmpty] using hCopiedWorkHeadUnique
    have hAfterRawCursorAbsent :
        ∀ position, (copied.tape position).hasMarker M .rawCursor = false :=
      hCopiedRawCursorAbsent
    have hAfterCopySteps :
        ∀ i, i < input.length * (2 * (input.length - 1) + 7) →
          ∃ later,
            (VerifierConfiguration.run M i copied).step M = some later := by
      intro i hi
      simp [hInputEmpty] at hi
    have hAfterCopyInitialWork :
        (copied.tape ((input.length + 1 : Nat) : Int)).workValue M =
          (M.initialConfig input).tape (M.initialConfig input).head := by
      have hInputNil : input = [] := by
        cases input with
        | nil => rfl
        | cons bit tail => simp at hInputEmpty
      simpa [hInputEmpty, hInputNil, NTM.initialConfig,
        initialConfigurationFrom, NTM.blankSymbol] using
        hCopiedPayloadWorkBlank
    have hAfterCopyPristine :
        VerifierControlState.initialBlockAccumulator M copied.control :=
      hCopiedPristine
    have hAfterCopiedBits :
        ∀ i, i < input.length →
          ∃ bit, input[i]? = some bit ∧
            (copied.tape ((input.length + 1 + i : Nat) : Int)).workValue M =
              M.encodeBit bit := by
      intro i hi
      omega
    have hInputNil : input = [] := by
      cases input with
      | nil => rfl
      | cons bit tail => simp at hInputEmpty
    have hWitnessRaw :
        ∀ i, i < witness.length →
          (copied.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue =
            witness[i]? := by
      intro i hi
      have hRaw := hRawSuffixCopied i (by simpa [hInputEmpty] using hi)
      simpa [hInputEmpty, hInputNil] using hRaw
    have hEndAtPosition :
        (copied.tape (input.length : Int)).hasMarker M .prefixEnd = true := by
      simpa [VerifierConfiguration.markerAt] using hPrefixEndUnique.1
    have hEndAtHead :
        (copied.tape copied.head).hasMarker M .prefixEnd = true := by
      simpa [hAfterCopyHead] using hEndAtPosition
    obtain ⟨next, hEndStep, hSeekPhase, hSeekHead, hNextTape⟩ :=
      VerifierConfiguration.step_copyInput_reaches_seekDataCursorForWitness
        M copied hCopyPhase hEndAtHead
    have hFinalHead :
        next.head = ((input.length + 1 : Nat) : Int) := by
      calc
        next.head = moveHead copied.head .right := hSeekHead
        _ = moveHead 0 .right := by rw [hCopyHead]
        _ = ((input.length + 1 : Nat) : Int) := by
          simp [hInputEmpty, moveHead]
    have hNextOriginUnique :
        next.uniqueMarkerAt M .origin ((input.length : Int) + 1) :=
      VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
        (M := M) (before := copied) (after := next)
        .origin ((input.length : Int) + 1) hNextTape hAfterOriginUnique
    have hNextWorkHeadUnique :
        next.uniqueMarkerAt M .workHead ((input.length : Int) + 1) :=
      VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
        (M := M) (before := copied) (after := next)
        .workHead ((input.length : Int) + 1) hNextTape hAfterWorkHeadUnique
    have hNextPristine :=
      VerifierConfiguration.step_preserves_initialBlockAccumulator
        M copied next
        (by simp [VerifierPhase.beforeFirstCertificateRead, hCopyPhase])
        hAfterCopyPristine hEndStep
    exact ⟨reached, initialized, copied, copied, next,
      hInitialRun, hSetStep, hReturnPhase, hReturnRun,
      hCopyPhase, hCopyHead, hPrefixCursorUnique, hPrefixEndUnique,
      hCopiedDataUnique, hRawSuffixCopied,
      hAfterCopyRun, hCopyPhase, hAfterCopyHead,
      hAfterPrefixCursorUnique, hAfterPrefixEndUnique,
      hAfterDataUnique, hAfterOriginUnique, hAfterWorkHeadUnique,
      hAfterRawCursorAbsent, hAfterCopiedBits, hAfterCopyInitialWork,
      (fun position _ => hCopiedAllWorkBlank position),
      (fun position _ => hCopiedAllWorkBlank position),
      hWitnessRaw, hEndStep, hSeekPhase, hFinalHead, hNextTape,
      hNextOriginUnique, hNextWorkHeadUnique, hNextPristine⟩
  · let tailLength := input.length - 1
    have hTailLengthPlusTwo :
        tailLength + 2 = input.length + 1 := by
      dsimp [tailLength]
      omega
    have hListPrefixCursor :
        copied.uniqueMarkerAt M .prefixCursor (0 : Int) := by
      simpa using hPrefixCursorUnique
    have hListPrefixEnd :
        copied.uniqueMarkerAt M .prefixEnd
          (0 + (input.length : Int)) := by
      simpa using hPrefixEndUnique
    have hListDataCursor :
        copied.uniqueMarkerAt M .dataCursor
          (0 + ((tailLength + 2 : Nat) : Int)) := by
      have hPosition :
          (0 : Int) + ((tailLength + 2 : Nat) : Int) =
            (input.length : Int) + 1 := by
        simp [hTailLengthPlusTwo]
      rw [hPosition]
      exact hCopiedDataUnique
    have hListRawBits :
        ∀ i, i < input.length →
          (copied.tape
            (0 + ((tailLength + 2 + i : Nat) : Int))).rawValue =
              input[i]? := by
      intro i hi
      have hPosition :
          (0 : Int) + ((tailLength + 2 + i : Nat) : Int) =
            ((input.length + 1 + i : Nat) : Int) := by
        have hNatPosition :
            tailLength + 2 + i = input.length + 1 + i := by
          omega
        simp [hNatPosition]
      have hSameCell :
          copied.tape
            (0 + ((tailLength + 2 + i : Nat) : Int)) =
          copied.tape ((input.length + 1 + i : Nat) : Int) :=
        congrArg copied.tape hPosition
      calc
        (copied.tape
            (0 + ((tailLength + 2 + i : Nat) : Int))).rawValue =
            (copied.tape ((input.length + 1 + i : Nat) : Int)).rawValue :=
          congrArg VerifierTapeSymbol.rawValue hSameCell
        _ = (input ++ witness)[i]? := hRawSuffixCopied i (by omega)
        _ = input[i]? := hInputAppendPrefix i hi

    obtain ⟨afterCopy, hListRun, hListPhase, hListHead,
        hListPrefixCursor, hListPrefixEnd, hListDataCursor,
        hListCopiedBits, hListWorkPrefix, hListWorkSuffix, hListRawSuffix,
        hListPrefixEndTrack, hListRawCursorTrack,
        hListOriginTrack, hListWorkHeadTrack, hListSteps⟩ :=
      VerifierConfiguration.run_copyInput_list
        M copied 0 tailLength input hCopyPhase hCopyHead
        hListPrefixCursor hListPrefixEnd hListDataCursor hListRawBits
    have hAfterCopyRun :
        VerifierConfiguration.run M
          (input.length * (2 * (input.length - 1) + 7)) copied =
            afterCopy := by
      simpa [tailLength] using hListRun
    have hAfterCopySteps :
        ∀ i, i < input.length * (2 * (input.length - 1) + 7) →
          ∃ later,
            (VerifierConfiguration.run M i copied).step M = some later := by
      intro i hi
      have hIndex : i < input.length * (2 * tailLength + 7) := by
        simpa [tailLength] using hi
      simpa [tailLength] using hListSteps i hIndex
    have hAfterCopyPristine :
        VerifierControlState.initialBlockAccumulator M afterCopy.control := by
      have hListPhaseOnRun :
          VerifierPhase.beforeFirstCertificateRead
            (VerifierConfiguration.run M
              (input.length * (2 * (input.length - 1) + 7)) copied).control.phase := by
        rw [hAfterCopyRun]
        simp [VerifierPhase.beforeFirstCertificateRead, hListPhase]
      have hPristineRun :=
        VerifierConfiguration.run_preserves_initialBlockAccumulator_of_beforeFirstEndpoint
          M (input.length * (2 * (input.length - 1) + 7))
          copied hCopiedPristine hAfterCopySteps hListPhaseOnRun
      rw [hAfterCopyRun] at hPristineRun
      exact hPristineRun
    have hAfterCopyInitialWork :
        (afterCopy.tape ((input.length + 1 : Nat) : Int)).workValue M =
          (M.initialConfig input).tape (M.initialConfig input).head := by
      obtain ⟨bit, hBit, hWork⟩ := hListCopiedBits 0 (by omega)
      have hPosition :
          ((input.length + 1 + 0 : Nat) : Int) =
            0 + ((tailLength + 2 + 0 : Nat) : Int) := by
        simp [hTailLengthPlusTwo]
      have hWorkAtPhysical :
          (afterCopy.tape ((input.length + 1 + 0 : Nat) : Int)).workValue M =
            M.encodeBit bit := by
        calc
          (afterCopy.tape ((input.length + 1 + 0 : Nat) : Int)).workValue M =
              (afterCopy.tape
                (0 + ((tailLength + 2 + 0 : Nat) : Int))).workValue M := by
                  exact congrArg (fun symbol => symbol.workValue M)
                    (congrArg afterCopy.tape hPosition)
          _ = M.encodeBit bit := hWork
      have hInitialWork :
          (M.initialConfig input).tape (M.initialConfig input).head =
            M.encodeBit bit := by
        simp [NTM.initialConfig, initialConfigurationFrom,
          NTM.encodeBit, hBit]
        cases bit <;> rfl
      exact hWorkAtPhysical.trans hInitialWork.symm
    have hAfterCopyHead :
        afterCopy.head = (input.length : Int) := by
      simpa using hListHead
    have hAfterPrefixCursorUnique :
        afterCopy.uniqueMarkerAt M .prefixCursor
          (input.length : Int) := by
      simpa using hListPrefixCursor
    have hAfterPrefixEndUnique :
        afterCopy.uniqueMarkerAt M .prefixEnd
          (input.length : Int) := by
      simpa using hListPrefixEnd
    have hAfterOriginUnique :
        afterCopy.uniqueMarkerAt M .origin ((input.length : Int) + 1) :=
      VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
        (M := M) (before := copied) (after := afterCopy)
        .origin ((input.length : Int) + 1) hListOriginTrack hCopiedOriginUnique
    have hAfterWorkHeadUnique :
        afterCopy.uniqueMarkerAt M .workHead ((input.length : Int) + 1) :=
      VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
        (M := M) (before := copied) (after := afterCopy)
        .workHead ((input.length : Int) + 1)
        hListWorkHeadTrack hCopiedWorkHeadUnique
    have hFinalDataIndex :
        tailLength + 2 + input.length = 2 * input.length + 1 := by
      dsimp [tailLength]
      omega
    have hAfterDataUnique :
        afterCopy.uniqueMarkerAt M .dataCursor
          ((2 * input.length + 1 : Nat) : Int) := by
      simpa [hFinalDataIndex] using hListDataCursor
    have hAfterPrefixWorkBlank :
        ∀ position, position < (input.length : Int) + 1 →
          (afterCopy.tape position).workValue M = M.blankSymbol := by
      intro position hPosition
      have hBound : position < 0 + ((tailLength + 2 : Nat) : Int) := by
        omega
      exact (hListWorkPrefix position hBound).trans
        (hCopiedAllWorkBlank position)
    have hAfterSuffixWorkBlank :
        ∀ position, ((2 * input.length + 1 : Nat) : Int) ≤ position →
          (afterCopy.tape position).workValue M = M.blankSymbol := by
      intro position hPosition
      have hBound :
          0 + ((tailLength + 2 + input.length : Nat) : Int) ≤ position := by
        omega
      exact (hListWorkSuffix position hBound).trans
        (hCopiedAllWorkBlank position)
    have hWitnessRaw :
        ∀ i, i < witness.length →
          (afterCopy.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue =
            witness[i]? := by
      intro i hi
      let payloadIndex := input.length + i
      have hPayloadIndexBound : payloadIndex < input.length + witness.length := by
        dsimp [payloadIndex]
        omega
      have hWitnessPosition :
          ((2 * input.length + 1 + i : Nat) : Int) =
            ((input.length + 1 + payloadIndex : Nat) : Int) := by
        have hNat :
            2 * input.length + 1 + i =
              input.length + 1 + payloadIndex := by
          dsimp [payloadIndex]
          omega
        exact_mod_cast hNat
      have hSuffixBound :
          ((tailLength + 2 + input.length : Nat) : Int) ≤
            ((2 * input.length + 1 + i : Nat) : Int) := by
        have hNat :
            tailLength + 2 + input.length ≤
              2 * input.length + 1 + i := by
          rw [hFinalDataIndex]
          omega
        exact_mod_cast hNat
      have hAfterCopySuffix :=
        hListRawSuffix ((2 * input.length + 1 + i : Nat) : Int)
          (by simpa using hSuffixBound)
      have hSourceRaw := hRawSuffixCopied payloadIndex hPayloadIndexBound
      calc
        (afterCopy.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue =
            (copied.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue :=
          hAfterCopySuffix
        _ = (copied.tape ((input.length + 1 + payloadIndex : Nat) : Int)).rawValue := by
          rw [hWitnessPosition]
        _ = (input ++ witness)[payloadIndex]? := hSourceRaw
        _ = witness[i]? := hInputAppendSuffix i
    have hAfterRawCursorAbsent :
        ∀ position, (afterCopy.tape position).hasMarker M .rawCursor = false := by
      intro position
      rw [hListRawCursorTrack position]
      exact hCopiedRawCursorAbsent position
    have hAfterCopiedBits :
        ∀ i, i < input.length →
          ∃ bit, input[i]? = some bit ∧
            (afterCopy.tape ((input.length + 1 + i : Nat) : Int)).workValue M =
              M.encodeBit bit := by
      intro i hi
      obtain ⟨bit, hBit, hWork⟩ := hListCopiedBits i hi
      have hPosition :
          ((input.length + 1 + i : Nat) : Int) =
            0 + ((tailLength + 2 + i : Nat) : Int) := by
        have hNatPosition :
            input.length + 1 + i = tailLength + 2 + i := by
          omega
        simp [hNatPosition]
      have hSameCell :
          afterCopy.tape ((input.length + 1 + i : Nat) : Int) =
            afterCopy.tape
              (0 + ((tailLength + 2 + i : Nat) : Int)) :=
        congrArg afterCopy.tape hPosition
      have hSameWork :
          (afterCopy.tape ((input.length + 1 + i : Nat) : Int)).workValue M =
            (afterCopy.tape
              (0 + ((tailLength + 2 + i : Nat) : Int))).workValue M :=
        congrArg (fun symbol => symbol.workValue M) hSameCell
      exact ⟨bit, hBit, hSameWork.trans hWork⟩
    have hEndAtPosition :
        (afterCopy.tape (input.length : Int)).hasMarker M .prefixEnd = true := by
      simpa [VerifierConfiguration.markerAt] using hAfterPrefixEndUnique.1
    have hEndAtHead :
        (afterCopy.tape afterCopy.head).hasMarker M .prefixEnd = true := by
      simpa [hAfterCopyHead] using hEndAtPosition
    obtain ⟨next, hEndStep, hSeekPhase, hSeekHead, hNextTape⟩ :=
      VerifierConfiguration.step_copyInput_reaches_seekDataCursorForWitness
        M afterCopy hListPhase hEndAtHead
    have hFinalHead :
        next.head = ((input.length + 1 : Nat) : Int) := by
      calc
        next.head = moveHead afterCopy.head .right := hSeekHead
        _ = moveHead (input.length : Int) .right := by rw [hAfterCopyHead]
        _ = ((input.length + 1 : Nat) : Int) := by
          change (input.length : Int) + 1 =
            ((input.length + 1 : Nat) : Int)
          exact_mod_cast
            (show input.length + 1 = input.length + 1 from rfl)
    have hNextOriginUnique :
        next.uniqueMarkerAt M .origin ((input.length : Int) + 1) :=
      VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
        (M := M) (before := afterCopy) (after := next)
        .origin ((input.length : Int) + 1) hNextTape hAfterOriginUnique
    have hNextWorkHeadUnique :
        next.uniqueMarkerAt M .workHead ((input.length : Int) + 1) :=
      VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
        (M := M) (before := afterCopy) (after := next)
        .workHead ((input.length : Int) + 1) hNextTape hAfterWorkHeadUnique
    have hNextPristine :=
      VerifierConfiguration.step_preserves_initialBlockAccumulator
        M afterCopy next
        (by simp [VerifierPhase.beforeFirstCertificateRead, hListPhase])
        hAfterCopyPristine hEndStep
    exact ⟨reached, initialized, copied, afterCopy, next,
      hInitialRun, hSetStep, hReturnPhase, hReturnRun,
      hCopyPhase, hCopyHead, hPrefixCursorUnique, hPrefixEndUnique,
      hCopiedDataUnique, hRawSuffixCopied,
      hAfterCopyRun, hListPhase, hAfterCopyHead,
      hAfterPrefixCursorUnique, hAfterPrefixEndUnique,
      hAfterDataUnique, hAfterOriginUnique, hAfterWorkHeadUnique,
      hAfterRawCursorAbsent, hAfterCopiedBits, hAfterCopyInitialWork,
      hAfterPrefixWorkBlank, hAfterSuffixWorkBlank,
      hWitnessRaw, hEndStep, hSeekPhase, hFinalHead, hNextTape,
      hNextOriginUnique, hNextWorkHeadUnique, hNextPristine⟩

/-- Taking at least as many elements as a list contains preserves its length. -/
theorem list_length_take_eq_of_le {α : Type} (values : List α)
    (count : Nat) (hCount : count ≤ values.length) :
    (values.take count).length = count := by
  induction values generalizing count with
  | nil =>
      simp at hCount
      simp [hCount]
  | cons head tail ih =>
      cases count with
      | zero =>
          simp
      | succ count =>
          have hTail : count ≤ tail.length := by
            simp at hCount
            omega
          change (head :: tail.take count).length = Nat.succ count
          simp [ih count hTail]

/-- Taking a prefix does not change an indexed element inside that prefix. -/
theorem list_getElem?_take_of_lt {α : Type} (values : List α)
    (count index : Nat) (hIndex : index < count) :
    (values.take count)[index]? = values[index]? := by
  induction values generalizing count index with
  | nil =>
      simp
  | cons head tail ih =>
      cases count with
      | zero =>
          omega
      | succ count =>
          cases index with
          | zero =>
              rfl
          | succ index =>
              change (tail.take count)[index]? = tail[index]?
              exact ih count index (by omega)

/--
For the canonical encoded input/witness string, after copying the instance
prefix the verifier scans exactly |input| cells to the unique dataCursor.
Because rawCursor is absent throughout that scan, the terminal transition
creates the unique rawCursor at the first witness cell and enters
.readCertificateBlock. The dataCursor is removed globally.
-/
theorem VerifierConfiguration.run_encodedInputWitness_reaches_readCertificateBlock
    (M : NTM q g) (input witness : Input) :
    ∃ reached initialized copied afterCopy next final,
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input witness).length +
          input.length + 2)
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = reached ∧
      reached.step M = some initialized ∧
      initialized.control.phase = .returnToPrefixCursor ∧
      VerifierConfiguration.run M (input.length + 1) initialized = copied ∧
      copied.control.phase = .copyInput ∧
      copied.head = 0 ∧
      copied.uniqueMarkerAt M .prefixCursor 0 ∧
      copied.uniqueMarkerAt M .prefixEnd (input.length : Int) ∧
      copied.uniqueMarkerAt M .dataCursor ((input.length : Int) + 1) ∧
      VerifierConfiguration.run M
        (input.length * (2 * (input.length - 1) + 7)) copied = afterCopy ∧
      afterCopy.control.phase = .copyInput ∧
      afterCopy.head = (input.length : Int) ∧
      afterCopy.uniqueMarkerAt M .prefixCursor (input.length : Int) ∧
      afterCopy.uniqueMarkerAt M .prefixEnd (input.length : Int) ∧
      afterCopy.uniqueMarkerAt M .dataCursor
        ((2 * input.length + 1 : Nat) : Int) ∧
      afterCopy.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      afterCopy.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      (∀ position,
        (afterCopy.tape position).hasMarker M .rawCursor = false) ∧
      afterCopy.step M = some next ∧
      next.control.phase = .seekDataCursorForWitness ∧
      next.head = ((input.length + 1 : Nat) : Int) ∧
      (∀ position, next.tape position = afterCopy.tape position) ∧
      VerifierConfiguration.run M (input.length + 1) next = final ∧
      final.control.phase = .readCertificateBlock ∧
      final.head = ((2 * input.length + 1 : Nat) : Int) ∧
      final.uniqueMarkerAt M .rawCursor
        ((2 * input.length + 1 : Nat) : Int) ∧
      final.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      final.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      (∀ position,
        (final.tape position).hasMarker M .dataCursor = false) ∧
      (∀ position,
        (final.tape position).hasMarker M .origin =
          (afterCopy.tape position).hasMarker M .origin) ∧
      (∀ position,
        (final.tape position).hasMarker M .workHead =
          (afterCopy.tape position).hasMarker M .workHead) ∧
      (∀ position,
        (final.tape position).rawValue = (afterCopy.tape position).rawValue) ∧
      (∀ position,
        (final.tape position).workValue M =
          (afterCopy.tape position).workValue M) ∧
      (final.tape ((input.length + 1 : Nat) : Int)).workValue M =
        (M.initialConfig input).tape (M.initialConfig input).head ∧
      (∀ i, i < input.length →
        ∃ bit, input[i]? = some bit ∧
          (final.tape ((input.length + 1 + i : Nat) : Int)).workValue M =
            M.encodeBit bit) ∧
      (∀ position, position < (input.length : Int) + 1 →
        (final.tape position).workValue M = M.blankSymbol) ∧
      (∀ position, ((2 * input.length + 1 : Nat) : Int) ≤ position →
        (final.tape position).workValue M = M.blankSymbol) ∧
      (∀ i, i < witness.length →
        (final.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue =
          witness[i]?) ∧
      (∀ i, i < input.length + 1 →
        ∃ later,
          (VerifierConfiguration.run M i next).step M = some later) ∧
      VerifierControlState.initialBlockAccumulator M final.control := by
  obtain ⟨reached, initialized, copied, afterCopy, next,
      hInitialRun, hSetStep, hReturnPhase, hReturnRun,
      hCopyPhase, hCopyHead, hPrefixCursorUnique, hPrefixEndUnique,
      hCopiedDataUnique, _,
      hAfterCopyRun, hAfterCopyPhase, hAfterCopyHead,
      hAfterPrefixCursorUnique, hAfterPrefixEndUnique, hAfterDataUnique,
      hAfterOriginUnique, hAfterWorkHeadUnique,
      hAfterRawCursorAbsent, hAfterCopiedBits, hAfterCopyInitialWork,
      hAfterPrefixWorkBlank, hAfterSuffixWorkBlank,
      hWitnessRaw, hEndStep, hSeekPhase, hSeekHead, hNextTape,
      hNextOriginUnique, hNextWorkHeadUnique, hNextPristine⟩ :=
    VerifierConfiguration.run_encodedInputWitness_reaches_seekDataCursorForWitness
      M input witness

  let start : Int := ((input.length + 1 : Nat) : Int)
  have hStartHead : next.head = start := by
    simpa [start] using hSeekHead
  have hFinalDataPosition :
      start + (input.length : Int) =
        ((2 * input.length + 1 : Nat) : Int) := by
    dsimp [start]
    push_cast
    omega

  have hNextDataUnique :
      next.uniqueMarkerAt M .dataCursor
        (start + (input.length : Int)) := by
    rcases hAfterDataUnique with ⟨hDataAt, hDataUnique⟩
    unfold VerifierConfiguration.uniqueMarkerAt
      VerifierConfiguration.markerAt
    constructor
    · rw [hNextTape (start + (input.length : Int))]
      rw [hFinalDataPosition]
      exact hDataAt
    · intro position hMarker
      have hAfterMarker :
          (afterCopy.tape position).hasMarker M .dataCursor = true := by
        rw [← hNextTape position]
        exact hMarker
      have hPosition := hDataUnique position (by
        simpa [VerifierConfiguration.markerAt] using hAfterMarker)
      calc
        position = ((2 * input.length + 1 : Nat) : Int) := hPosition
        _ = start + (input.length : Int) := hFinalDataPosition.symm

  have hNoDataCursor :
      ∀ i, i < input.length →
        (next.tape (start + (i : Int))).hasMarker M .dataCursor = false := by
    intro i hi
    by_cases hMarker :
        (next.tape (start + (i : Int))).hasMarker M .dataCursor = true
    · have hAfterMarker :
          (afterCopy.tape (start + (i : Int))).hasMarker
            M .dataCursor = true := by
        rw [← hNextTape (start + (i : Int))]
        exact hMarker
      have hPosition := hNextDataUnique.2 (start + (i : Int)) (by
        simpa [VerifierConfiguration.markerAt] using hMarker)
      omega
    · cases hActual :
        (next.tape (start + (i : Int))).hasMarker M .dataCursor with
      | false => rfl
      | true => exact False.elim (hMarker hActual)

  have hNextRawCursorAbsent :
      ∀ position, (next.tape position).hasMarker M .rawCursor = false := by
    intro position
    rw [hNextTape position]
    exact hAfterRawCursorAbsent position

  obtain ⟨final, hScanRun, hFinalPhase, hScanHead, hScanPhases,
      hFinalRawUnique, hFinalDataGone, hScanOriginPreserved,
      hScanWorkHeadPreserved, hScanSteps,
      hScanRawValuePreserved, hScanWorkValuePreserved⟩ :=
    VerifierConfiguration.run_seekDataCursorForWitness_reaches_readCertificateBlock
      M next start input.length hSeekPhase hStartHead
      hNextDataUnique hNoDataCursor hNextRawCursorAbsent

  have hFinalPristine :
      VerifierControlState.initialBlockAccumulator M final.control := by
    have hScanPristine :=
      VerifierConfiguration.run_seekDataCursorForWitness_preserves_initialBlockAccumulator
        M next start input.length hSeekPhase hStartHead hNextDataUnique
        hNoDataCursor hNextRawCursorAbsent hNextPristine
    rw [← hScanRun]
    exact hScanPristine

  have hFinalHead :
      final.head = ((2 * input.length + 1 : Nat) : Int) := by
    calc
      final.head = start + (input.length : Int) := hScanHead
      _ = ((2 * input.length + 1 : Nat) : Int) := hFinalDataPosition

  have hFinalRawCursorUnique :
      final.uniqueMarkerAt M .rawCursor
        ((2 * input.length + 1 : Nat) : Int) := by
    rw [← hFinalDataPosition]
    exact hFinalRawUnique

  have hFinalOriginPreserved :
      ∀ position,
        (final.tape position).hasMarker M .origin =
          (afterCopy.tape position).hasMarker M .origin := by
    intro position
    calc
      (final.tape position).hasMarker M .origin =
          (next.tape position).hasMarker M .origin :=
        hScanOriginPreserved position
      _ = (afterCopy.tape position).hasMarker M .origin := by
        rw [hNextTape position]

  have hFinalWorkHeadPreserved :
      ∀ position,
        (final.tape position).hasMarker M .workHead =
          (afterCopy.tape position).hasMarker M .workHead := by
    intro position
    calc
      (final.tape position).hasMarker M .workHead =
          (next.tape position).hasMarker M .workHead :=
        hScanWorkHeadPreserved position
      _ = (afterCopy.tape position).hasMarker M .workHead := by
        rw [hNextTape position]

  have hFinalOriginUnique :
      final.uniqueMarkerAt M .origin ((input.length : Int) + 1) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := afterCopy) (after := final)
      .origin ((input.length : Int) + 1)
      hFinalOriginPreserved hAfterOriginUnique

  have hFinalWorkHeadUnique :
      final.uniqueMarkerAt M .workHead ((input.length : Int) + 1) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := afterCopy) (after := final)
      .workHead ((input.length : Int) + 1)
      hFinalWorkHeadPreserved hAfterWorkHeadUnique

  have hFinalRawValuePreserved :
      ∀ position,
        (final.tape position).rawValue = (afterCopy.tape position).rawValue := by
    intro position
    calc
      (final.tape position).rawValue = (next.tape position).rawValue :=
        hScanRawValuePreserved position
      _ = (afterCopy.tape position).rawValue := by
        rw [hNextTape position]

  have hFinalWorkValuePreserved :
      ∀ position,
        (final.tape position).workValue M =
          (afterCopy.tape position).workValue M := by
    intro position
    calc
      (final.tape position).workValue M =
          (next.tape position).workValue M :=
        hScanWorkValuePreserved position
      _ = (afterCopy.tape position).workValue M := by
        rw [hNextTape position]

  have hFinalInitialWork :
      (final.tape ((input.length + 1 : Nat) : Int)).workValue M =
        (M.initialConfig input).tape (M.initialConfig input).head := by
    calc
      (final.tape ((input.length + 1 : Nat) : Int)).workValue M =
          (afterCopy.tape ((input.length + 1 : Nat) : Int)).workValue M :=
        hFinalWorkValuePreserved _
      _ = (M.initialConfig input).tape (M.initialConfig input).head :=
        hAfterCopyInitialWork

  have hFinalCopiedBits :
      ∀ i, i < input.length →
        ∃ bit, input[i]? = some bit ∧
          (final.tape ((input.length + 1 + i : Nat) : Int)).workValue M =
            M.encodeBit bit := by
    intro i hi
    obtain ⟨bit, hBit, hWork⟩ := hAfterCopiedBits i hi
    exact ⟨bit, hBit, (hFinalWorkValuePreserved _).trans hWork⟩
  have hFinalPrefixWorkBlank :
      ∀ position, position < (input.length : Int) + 1 →
        (final.tape position).workValue M = M.blankSymbol := by
    intro position hPosition
    exact (hFinalWorkValuePreserved position).trans
      (hAfterPrefixWorkBlank position hPosition)
  have hFinalSuffixWorkBlank :
      ∀ position, ((2 * input.length + 1 : Nat) : Int) ≤ position →
        (final.tape position).workValue M = M.blankSymbol := by
    intro position hPosition
    exact (hFinalWorkValuePreserved position).trans
      (hAfterSuffixWorkBlank position hPosition)

  have hFinalWitnessRaw :
      ∀ i, i < witness.length →
        (final.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue =
          witness[i]? := by
    intro i hi
    calc
      (final.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue =
          (afterCopy.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue :=
        hFinalRawValuePreserved _
      _ = witness[i]? := hWitnessRaw i hi

  exact ⟨reached, initialized, copied, afterCopy, next, final,
    hInitialRun, hSetStep, hReturnPhase, hReturnRun,
    hCopyPhase, hCopyHead, hPrefixCursorUnique, hPrefixEndUnique,
    hCopiedDataUnique,
    hAfterCopyRun, hAfterCopyPhase, hAfterCopyHead,
    hAfterPrefixCursorUnique, hAfterPrefixEndUnique, hAfterDataUnique,
    hAfterOriginUnique, hAfterWorkHeadUnique,
    hAfterRawCursorAbsent, hEndStep, hSeekPhase, hSeekHead, hNextTape,
    hScanRun, hFinalPhase, hFinalHead, hFinalRawCursorUnique,
    hFinalOriginUnique, hFinalWorkHeadUnique,
    hFinalDataGone, hFinalOriginPreserved, hFinalWorkHeadPreserved,
    hFinalRawValuePreserved, hFinalWorkValuePreserved,
    hFinalInitialWork, hFinalCopiedBits, hFinalPrefixWorkBlank,
    hFinalSuffixWorkBlank, hFinalWitnessRaw, hScanSteps, hFinalPristine⟩

/--
For a canonical encoded input/witness whose witness contains at least one
complete action block, the actual one-tape run reads the first fixed-width
block from the raw witness track. The finite-control accumulator enters with
zero offset and an all-false buffer; after the read/restore cycles, each
buffer position contains exactly the corresponding witness bit and the
control enters .seekOrigin.
-/
theorem VerifierConfiguration.run_encodedInputWitness_readsFirstBlock
    (M : NTM q g) (input witness : Input)
    (hEnough :
      NTMActionBitBlock.width q g ≤ witness.length) :
    ∃ reached initialized copied afterCopy next readStart readEnd,
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input witness).length +
          input.length + 2)
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = reached ∧
      reached.step M = some initialized ∧
      initialized.control.phase = VerifierPhase.returnToPrefixCursor ∧
      VerifierConfiguration.run M (input.length + 1) initialized = copied ∧
      copied.control.phase = VerifierPhase.copyInput ∧
      copied.head = 0 ∧
      VerifierConfiguration.run M
        (input.length * (2 * (input.length - 1) + 7)) copied = afterCopy ∧
      afterCopy.control.phase = VerifierPhase.copyInput ∧
      afterCopy.head = (input.length : Int) ∧
      afterCopy.step M = some next ∧
      next.control.phase = VerifierPhase.seekDataCursorForWitness ∧
      VerifierConfiguration.run M (input.length + 1) next = readStart ∧
      readStart.control.phase = VerifierPhase.readCertificateBlock ∧
      readStart.head =
        ((2 * input.length + 1 : Nat) : Int) ∧
      readStart.uniqueMarkerAt M .rawCursor
        ((2 * input.length + 1 : Nat) : Int) ∧
      readStart.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      readStart.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      VerifierControlState.initialBlockAccumulator M readStart.control ∧
      VerifierConfiguration.run M
        (2 * NTMActionBitBlock.width q g) readStart = readEnd ∧
      (∀ i, i < 2 * NTMActionBitBlock.width q g →
        ∃ next,
          (VerifierConfiguration.run M i readStart).step M = some next) ∧
      readEnd.control.phase = VerifierPhase.seekOrigin ∧
      readEnd.head =
        ((2 * input.length + 1 + NTMActionBitBlock.width q g : Nat) : Int) ∧
      readEnd.uniqueMarkerAt M .rawCursor readEnd.head ∧
      readEnd.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      readEnd.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      readEnd.control.blockOffset.val = NTMActionBitBlock.width q g ∧
      (∀ marker, marker ≠ .rawCursor → ∀ position,
        (readEnd.tape position).hasMarker M marker =
          (readStart.tape position).hasMarker M marker) ∧
      (∀ position,
        (readEnd.tape position).rawValue =
          (readStart.tape position).rawValue) ∧
      (∀ position,
        (readEnd.tape position).workValue M =
          (readStart.tape position).workValue M) ∧
      readEnd.control.simulatedState = readStart.control.simulatedState ∧
      readEnd.control.workHeadNegative = readStart.control.workHeadNegative ∧
      (readEnd.tape ((input.length + 1 : Nat) : Int)).workValue M =
        (M.initialConfig input).tape (M.initialConfig input).head ∧
      (∀ i, ∀ hIndex : i < NTMActionBitBlock.width q g,
        readEnd.control.blockBuffer ⟨i, hIndex⟩ = witness[i]?) := by
  obtain ⟨reached, initialized, copied, afterCopy, next, readStart,
      hInitialRun, hSetStep, hReturnPhase, hReturnRun,
      hCopyPhase, hCopyHead, hPrefixCursorUnique, hPrefixEndUnique,
      hCopiedDataUnique, hAfterCopyRun, hAfterCopyPhase, hAfterCopyHead,
      hAfterPrefixCursorUnique, hAfterPrefixEndUnique, hAfterDataUnique,
      hAfterOriginUnique, hAfterWorkHeadUnique,
      hAfterRawCursorAbsent, hEndStep, hSeekPhase, hSeekHead, hNextTape,
      hScanRun, hReadPhase, hReadHead, hRawCursorUnique,
      hReadStartOriginUnique, hReadStartWorkHeadUnique, hDataGone,
      hOriginPreserved, hWorkHeadPreserved, hRawTrackPreserved,
      hWorkTrackPreserved, hFinalInitialWork, hFinalCopiedBits,
      hFinalPrefixWorkBlank, hFinalSuffixWorkBlank, hWitnessRaw, hScanSteps,
      hReadStartPristine⟩ :=
    VerifierConfiguration.run_encodedInputWitness_reaches_readCertificateBlock
      M input witness

  let width := NTMActionBitBlock.width q g
  let bits := witness.take width
  let start : Int := ((2 * input.length + 1 : Nat) : Int)
  have hBitsLength : bits.length = width := by
    dsimp [bits, width]
    exact list_length_take_eq_of_le witness
      (NTMActionBitBlock.width q g) hEnough
  have hReadHeadStart : readStart.head = start := by
    simpa [start] using hReadHead
  have hOffsetValue : readStart.control.blockOffset.val = 0 := by
    rcases hReadStartPristine with ⟨_, hOffset, _, _⟩
    have hValue := congrArg Fin.val hOffset
    simpa using hValue
  have hCapacity :
      readStart.control.blockOffset.val + bits.length ≤ width := by
    rw [hOffsetValue, hBitsLength]
    omega
  obtain ⟨consumedControl, hConsume⟩ :=
    VerifierControlState.consumeBlockBits_succeeds
      readStart.control bits (by simpa [width] using hCapacity)

  have hStartPosition :
      ∀ (i : Nat), start + (i : Int) =
        ((2 * input.length + 1 + i : Nat) : Int) := by
    intro i
    simp [start, Nat.cast_add]

  have hRawBits :
      ∀ i, i < bits.length →
        (readStart.tape (start + (i : Int))).rawValue = bits[i]? := by
    intro i hi
    have hIndex : i < width := by
      simpa [hBitsLength] using hi
    have hPosition := hStartPosition i
    have hWitnessAt := hWitnessRaw i (by omega)
    have hTakeAt :=
      list_getElem?_take_of_lt witness width i (by simpa [width] using hIndex)
    calc
      (readStart.tape (start + (i : Int))).rawValue =
          (readStart.tape ((2 * input.length + 1 + i : Nat) : Int)).rawValue := by
            rw [hPosition]
      _ = witness[i]? := hWitnessAt
      _ = bits[i]? := hTakeAt.symm

  obtain ⟨readEnd, hRunRead, hOffsetAtEnd, hBufferAtEnd,
      hSimulatedStateAtEnd, hWorkHeadNegativeAtEnd,
      hHeadAfterRead, hCursorAfterRead, hPhaseAfterRead,
      hOtherMarkersAfterRead, hRawTrackAfterRead,
      hWorkTrackAfterRead, hReadStepProgress⟩ :=
    VerifierConfiguration.run_readCertificateBlock_bits
      M readStart start bits hReadPhase hReadHeadStart
      (by simpa [start] using hRawCursorUnique)
      hRawBits consumedControl hConsume

  have hConsumedOffset :
      consumedControl.blockOffset.val = width := by
    have hOffset :=
      VerifierControlState.consumeBlockBits_offset
        readStart.control consumedControl bits hConsume
    rw [hOffsetValue, hBitsLength] at hOffset
    simpa [width] using hOffset

  have hWidthPositive : 0 < width := by
    have hLowerBound := NTMActionBitBlock.width_ge_nine M
    dsimp [width]
    omega
  have hLengthPositive : 0 < bits.length := by
    rw [hBitsLength]
    exact hWidthPositive
  have hBitsNeNil : bits ≠ [] := by
    intro hNil
    have hLengthZero : bits.length = 0 := by
      simp [hNil]
    omega
  have hBitsNonempty : bits.isEmpty = false := by
    cases hBits : bits with
    | nil =>
        exact False.elim (hBitsNeNil hBits)
    | cons bit tail =>
        rfl

  have hConsumeControlFields :=
    VerifierControlState.consumeBlockBits_preserves_control_fields
      readStart.control consumedControl bits hConsume
  have hReadEndSimulatedState :
      readEnd.control.simulatedState = readStart.control.simulatedState :=
    hSimulatedStateAtEnd.trans hConsumeControlFields.2.1
  have hReadEndWorkHeadNegative :
      readEnd.control.workHeadNegative =
        readStart.control.workHeadNegative :=
    hWorkHeadNegativeAtEnd.trans hConsumeControlFields.2.2
  have hReadEndPhase : readEnd.control.phase = VerifierPhase.seekOrigin := by
    rw [hPhaseAfterRead]
    simp [hBitsNonempty, hConsumedOffset, width]

  have hRunReadWidth :
      VerifierConfiguration.run M (2 * width) readStart = readEnd := by
    simpa [hBitsLength, width] using hRunRead

  have hReadEndHead :
      readEnd.head =
        ((2 * input.length + 1 + NTMActionBitBlock.width q g : Nat) : Int) := by
    calc
      readEnd.head = start + (bits.length : Int) := hHeadAfterRead
      _ = ((2 * input.length + 1 + NTMActionBitBlock.width q g : Nat) : Int) := by
        dsimp [start]
        have hNat :
            2 * input.length + 1 + bits.length =
              2 * input.length + 1 + NTMActionBitBlock.width q g := by
          rw [hBitsLength]
        exact_mod_cast hNat

  have hReadEndOffset :
      readEnd.control.blockOffset.val = NTMActionBitBlock.width q g := by
    rw [hOffsetAtEnd]
    simpa [width] using hConsumedOffset

  have hReadEndRawCursor :
      readEnd.uniqueMarkerAt M .rawCursor readEnd.head := by
    rw [hHeadAfterRead]
    exact hCursorAfterRead

  have hReadEndOriginUnique :
      readEnd.uniqueMarkerAt M .origin ((input.length : Int) + 1) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := readStart) (after := readEnd)
      .origin ((input.length : Int) + 1)
      (by
        intro position
        exact hOtherMarkersAfterRead .origin (by decide) position)
      hReadStartOriginUnique

  have hReadEndWorkHeadUnique :
      readEnd.uniqueMarkerAt M .workHead ((input.length : Int) + 1) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := readStart) (after := readEnd)
      .workHead ((input.length : Int) + 1)
      (by
        intro position
        exact hOtherMarkersAfterRead .workHead (by decide) position)
      hReadStartWorkHeadUnique

  have hReadEndInitialWork :
      (readEnd.tape ((input.length + 1 : Nat) : Int)).workValue M =
        (M.initialConfig input).tape (M.initialConfig input).head := by
    calc
      (readEnd.tape ((input.length + 1 : Nat) : Int)).workValue M =
          (readStart.tape ((input.length + 1 : Nat) : Int)).workValue M :=
        hWorkTrackAfterRead _
      _ = (M.initialConfig input).tape (M.initialConfig input).head :=
        hFinalInitialWork


  have hStoredBuffer :
      ∀ i, ∀ hIndex : i < NTMActionBitBlock.width q g,
        consumedControl.blockBuffer ⟨i, hIndex⟩ = witness[i]? := by
    intro i hIndex
    have hStored := VerifierControlState.consumeBlockBits_stores
      readStart.control consumedControl bits hConsume i
      (by simpa [width, hBitsLength] using hIndex)
    have hTake := list_getElem?_take_of_lt
      witness width i (by simpa [width] using hIndex)
    have hStoredAtPosition :
        consumedControl.blockBuffer ⟨i, hIndex⟩ = bits[i]? := by
      simpa [hOffsetValue] using hStored
    exact hStoredAtPosition.trans hTake

  have hFinalBuffer :
      ∀ i, ∀ hIndex : i < NTMActionBitBlock.width q g,
        readEnd.control.blockBuffer ⟨i, hIndex⟩ = witness[i]? := by
    intro i hIndex
    rw [hBufferAtEnd]
    exact hStoredBuffer i hIndex

  have hReadStepsWidth :
      ∀ i, i < 2 * NTMActionBitBlock.width q g →
        ∃ next,
          (VerifierConfiguration.run M i readStart).step M = some next := by
    intro i hi
    have hBound : i < 2 * bits.length := by
      simpa [hBitsLength, width] using hi
    exact hReadStepProgress i hBound
  exact ⟨reached, initialized, copied, afterCopy, next,
    readStart, readEnd,
    hInitialRun, hSetStep, hReturnPhase, hReturnRun,
    hCopyPhase, hCopyHead, hAfterCopyRun, hAfterCopyPhase,
    hAfterCopyHead, hEndStep, hSeekPhase, hScanRun,
    hReadPhase,
    (by simpa [start] using hReadHead),
    (by simpa [start] using hRawCursorUnique),
    hReadStartOriginUnique, hReadStartWorkHeadUnique,
    hReadStartPristine, hRunReadWidth, hReadStepsWidth,
    hReadEndPhase, hReadEndHead,
    hReadEndRawCursor, hReadEndOriginUnique, hReadEndWorkHeadUnique,
    hReadEndOffset, hOtherMarkersAfterRead,
    hRawTrackAfterRead, hWorkTrackAfterRead,
    hReadEndSimulatedState, hReadEndWorkHeadNegative,
    hReadEndInitialWork, hFinalBuffer⟩

/--
At the origin marker, the .seekOrigin phase switches to .seekWorkHead
without moving the head or changing the tape.
-/
theorem VerifierConfiguration.step_seekOrigin_reaches_seekWorkHead
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .seekOrigin)
    (hOriginAtHead :
      (cfg.tape cfg.head).hasMarker M .origin = true) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .seekWorkHead ∧
      next.head = cfg.head ∧
      next.control.simulatedState = cfg.control.simulatedState ∧
      next.control.blockBuffer = cfg.control.blockBuffer ∧
      next.control.workHeadNegative = cfg.control.workHeadNegative ∧
      (∀ position, next.tape position = cfg.tape position) := by
  let nextControl := { cfg.control with phase := .seekWorkHead }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := cfg.head
      tape := cfg.tape }
  have hOriginAtCell :
      ((cfg.tape cfg.head).toCell M).hasMarker .origin = true := by
    simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using
      hOriginAtHead
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, cfg.tape cfg.head, .stay) := by
    simp [NTM.verifierControlProgram, hPhase, hOriginAtCell,
      nextControl]
  refine ⟨next, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [VerifierConfiguration.step, hProgram]
    apply congrArg some
    apply VerifierConfiguration.ext
    · rfl
    · simp [next, moveHead]
    · intro position
      by_cases h : position = cfg.head
      · subst position
        simp [next, moveHead]
      · simp [next, moveHead, h]
  · simp [next, nextControl]
  · simp [next, nextControl]
  · simp [next, nextControl]
  · simp [next, nextControl]
  · intro position
    rfl

/--
At the work-head marker, .seekWorkHead switches to .checkCertificateAction.
The finite-control block, simulated state, side bit, head, and tape are
unchanged by this handoff.
-/
theorem VerifierConfiguration.step_seekWorkHead_reaches_checkCertificateAction
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .seekWorkHead)
    (hWorkHeadAtHead :
      (cfg.tape cfg.head).hasMarker M .workHead = true) :
    ∃ next,
      cfg.step M = some next ∧
      next.control.phase = .checkCertificateAction ∧
      next.head = cfg.head ∧
      next.control.blockBuffer = cfg.control.blockBuffer ∧
      next.control.simulatedState = cfg.control.simulatedState ∧
      next.control.workHeadNegative = cfg.control.workHeadNegative ∧
      (∀ position, next.tape position = cfg.tape position) := by
  let nextControl := { cfg.control with phase := .checkCertificateAction }
  let next : VerifierConfiguration q g :=
    { control := nextControl
      head := cfg.head
      tape := cfg.tape }
  have hWorkHeadAtCell :
      ((cfg.tape cfg.head).toCell M).hasMarker .workHead = true := by
    simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell] using
      hWorkHeadAtHead
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (nextControl, cfg.tape cfg.head, .stay) := by
    simp [NTM.verifierControlProgram, hPhase, hWorkHeadAtCell,
      nextControl]
  refine ⟨next, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [VerifierConfiguration.step, hProgram]
    apply congrArg some
    apply VerifierConfiguration.ext
    · rfl
    · simp [next, moveHead]
    · intro position
      by_cases h : position = cfg.head
      · subst position
        simp [next, moveHead]
      · simp [next, moveHead, h]
  · simp [next, nextControl]
  · simp [next, nextControl]
  · simp [next, nextControl]
  · simp [next, nextControl]
  · intro position
    rfl

/--
From a .seekOrigin configuration, a unique origin marker at a fixed distance
to the left is reached after exactly distance + 1 transitions. Every
intermediate transition exists, and the scan changes neither the tape nor the
block buffer, simulated state, or work-head side bit.
-/
theorem VerifierConfiguration.run_seekOrigin_reaches_seekWorkHead
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (distance : Nat)
    (hPhase : cfg.control.phase = .seekOrigin)
    (hHead : cfg.head = start)
    (hOrigin :
      cfg.uniqueMarkerAt M .origin (start - (distance : Int))) :
    ∃ final,
      VerifierConfiguration.run M (distance + 1) cfg = final ∧
      final.control.phase = .seekWorkHead ∧
      final.head = start - (distance : Int) ∧
      final.uniqueMarkerAt M .origin (start - (distance : Int)) ∧
      final.control.simulatedState = cfg.control.simulatedState ∧
      final.control.blockBuffer = cfg.control.blockBuffer ∧
      final.control.workHeadNegative = cfg.control.workHeadNegative ∧
      (∀ position, final.tape position = cfg.tape position) ∧
      (∀ i, i < distance + 1 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next) := by
  induction distance generalizing cfg start with
  | zero =>
      have hOriginAtHead :
          (cfg.tape cfg.head).hasMarker M .origin = true := by
        simpa [VerifierConfiguration.markerAt, hHead] using hOrigin.1
      obtain ⟨next, hStep, hNextPhase, hNextHead,
          hNextSimulatedState, hNextBuffer, hNextNegative,
          hNextTape⟩ :=
        VerifierConfiguration.step_seekOrigin_reaches_seekWorkHead
          M cfg hPhase hOriginAtHead
      have hRun :
          VerifierConfiguration.run M (0 + 1) cfg = next := by
        simp [VerifierConfiguration.run, hStep]
      have hNextOrigin :
          next.uniqueMarkerAt M .origin (start - (0 : Int)) := by
        unfold VerifierConfiguration.uniqueMarkerAt
          VerifierConfiguration.markerAt at *
        constructor
        · simpa [hNextTape, hHead] using hOrigin.1
        · intro position hMarker
          have hOriginal :
              (cfg.tape position).hasMarker M .origin = true := by
            simpa [hNextTape] using hMarker
          exact hOrigin.2 position (by
            simpa [VerifierConfiguration.markerAt] using hOriginal)
      refine ⟨next, hRun, hNextPhase, ?_, hNextOrigin,
        ?_, ?_, ?_, hNextTape, ?_⟩
      · simpa [hNextHead, hHead]
      · exact hNextSimulatedState
      · exact hNextBuffer
      · exact hNextNegative
      · intro i hi
        have hIndex : i = 0 := by omega
        subst i
        exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
  | succ distance ih =>
      have hOriginAtTarget :
          (cfg.tape (start - (Nat.succ distance : Nat) : Int)).hasMarker
            M .origin = true := by
        simpa [VerifierConfiguration.markerAt] using hOrigin.1
      have hOriginAbsentAtHead :
          (cfg.tape start).hasMarker M .origin = false := by
        cases hAtHead : (cfg.tape start).hasMarker M .origin with
        | false => simpa using hAtHead
        | true =>
            have hPosition :=
              hOrigin.2 start (by
                simpa [VerifierConfiguration.markerAt] using hAtHead)
            have hDifferent :
                start ≠ start - (Nat.succ distance : Nat) := by
              omega
            exact False.elim (hDifferent hPosition)
      have hOriginAbsentAtHeadCell :
          ((cfg.tape cfg.head).toCell M).hasMarker .origin = false := by
        simpa [VerifierTapeSymbol.hasMarker, VerifierTapeSymbol.toCell,
          hHead] using hOriginAbsentAtHead
      let next : VerifierConfiguration q g :=
        { control := cfg.control
          head := start - 1
          tape := cfg.tape }
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (cfg.control, cfg.tape cfg.head, .left) := by
        simp [NTM.verifierControlProgram, hPhase,
          hOriginAbsentAtHeadCell]
      have hStep : cfg.step M = some next := by
        simp only [VerifierConfiguration.step, hProgram]
        apply congrArg some
        apply VerifierConfiguration.ext
        · rfl
        · simp [next, hHead, moveHead]
        · intro position
          by_cases h : position = cfg.head
          · subst position
            simp [next, moveHead]
          · simp [next, moveHead, h]
      have hNextPhase :
          next.control.phase = .seekOrigin := by
        simp [next, hPhase]
      have hNextHead : next.head = start - 1 := rfl
      have hTargetIndex :
          start - 1 - (distance : Int) =
            start - (Nat.succ distance : Int) := by
        omega
      have hOriginNext :
          next.uniqueMarkerAt M .origin
            (start - 1 - (distance : Int)) := by
        unfold VerifierConfiguration.uniqueMarkerAt
          VerifierConfiguration.markerAt
        constructor
        · rw [hTargetIndex]
          simpa [next, VerifierConfiguration.markerAt] using
            hOriginAtTarget
        · intro position hMarker
          have hOriginal :
              (cfg.tape position).hasMarker M .origin = true := by
            simpa [next, VerifierConfiguration.markerAt] using hMarker
          have hPosition :=
            hOrigin.2 position (by
              simpa [VerifierConfiguration.markerAt] using hOriginal)
          omega
      obtain ⟨final, hTailRun, hFinalPhase, hFinalHead,
          hFinalOrigin, hFinalSimulatedState, hFinalBuffer,
          hFinalNegative, hFinalTape, hTailSteps⟩ :=
        ih next (start - 1) hNextPhase hNextHead hOriginNext
      have hRunStep :
          VerifierConfiguration.run M (Nat.succ distance + 1) cfg =
            VerifierConfiguration.run M (distance + 1) next := by
        simp [VerifierConfiguration.run, hStep]
      have hSteps :
          ∀ i, i < Nat.succ distance + 1 →
            ∃ later,
              (VerifierConfiguration.run M i cfg).step M = some later := by
        intro i hi
        cases i with
        | zero =>
            exact ⟨next, by simpa [VerifierConfiguration.run] using hStep⟩
        | succ i =>
            obtain ⟨later, hLater⟩ := hTailSteps i (by omega)
            refine ⟨later, ?_⟩
            have hRun :
                VerifierConfiguration.run M (i + 1) cfg =
                  VerifierConfiguration.run M i next := by
              simp [VerifierConfiguration.run, hStep]
            rw [hRun]
            exact hLater
      have hFinalHead' :
          final.head = start - (Nat.succ distance : Int) := by
        calc
          final.head = start - 1 - (distance : Int) := hFinalHead
          _ = start - (Nat.succ distance : Int) := by omega
      have hFinalOrigin' :
          final.uniqueMarkerAt M .origin
            (start - (Nat.succ distance : Int)) := by
        simpa [hTargetIndex] using hFinalOrigin
      have hFinalTape' :
          ∀ position, final.tape position = cfg.tape position := by
        intro position
        calc
          final.tape position = next.tape position := hFinalTape position
          _ = cfg.tape position := rfl
      refine ⟨final, ?_, hFinalPhase, hFinalHead', hFinalOrigin',
        ?_, ?_, ?_, hFinalTape', hSteps⟩
      · exact hRunStep.trans hTailRun
      · simpa [next] using hFinalSimulatedState
      · simpa [next] using hFinalBuffer
      · simpa [next] using hFinalNegative

/--
If the unique work-head marker is at the origin marker, the sequential
.seekOrigin/.seekWorkHead scans reach .checkCertificateAction. The complete
scan takes distance + 2 transitions, all transitions exist, and the
simulated state and decoded block are unchanged at the check phase.
-/
theorem VerifierConfiguration.run_seekOriginAndSeekWorkHead_reaches_checkCertificateAction
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (distance : Nat)
    (hPhase : cfg.control.phase = .seekOrigin)
    (hHead : cfg.head = start)
    (hOrigin :
      cfg.uniqueMarkerAt M .origin (start - (distance : Int)))
    (hWorkHead :
      cfg.uniqueMarkerAt M .workHead (start - (distance : Int))) :
    ∃ final,
      VerifierConfiguration.run M (distance + 2) cfg = final ∧
      final.control.phase = .checkCertificateAction ∧
      final.head = start - (distance : Int) ∧
      final.uniqueMarkerAt M .origin (start - (distance : Int)) ∧
      final.uniqueMarkerAt M .workHead (start - (distance : Int)) ∧
      final.control.simulatedState = cfg.control.simulatedState ∧
      final.control.blockBuffer = cfg.control.blockBuffer ∧
      final.control.workHeadNegative = cfg.control.workHeadNegative ∧
      (final.tape (start - (distance : Int))).workValue M =
        (cfg.tape (start - (distance : Int))).workValue M ∧
      (∀ i, i < distance + 2 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next) ∧
      (∀ position, final.tape position = cfg.tape position) := by
  obtain ⟨atOrigin, hOriginRun, hWorkPhase, hOriginHead,
      hOriginAtOrigin, hSimulatedState, hBuffer, hNegative,
      hOriginTape, hOriginSteps⟩ :=
    VerifierConfiguration.run_seekOrigin_reaches_seekWorkHead
      M cfg start distance hPhase hHead hOrigin
  have hWorkHeadAtOrigin :
      (atOrigin.tape atOrigin.head).hasMarker M .workHead = true := by
    have hAtCfg :
        (cfg.tape (start - (distance : Int))).hasMarker M .workHead = true := by
      simpa [VerifierConfiguration.markerAt] using hWorkHead.1
    have hAt :
        (atOrigin.tape (start - (distance : Int))).hasMarker M .workHead = true := by
      rw [hOriginTape (start - (distance : Int))]
      exact hAtCfg
    simpa [VerifierConfiguration.markerAt, hOriginHead] using hAt
  have hWorkHeadUniqueAtOrigin :
      atOrigin.uniqueMarkerAt M .workHead
        (start - (distance : Int)) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := cfg) (after := atOrigin)
      .workHead (start - (distance : Int)) hOriginTape hWorkHead
  have hOriginUniqueAtOrigin :
      atOrigin.uniqueMarkerAt M .origin
        (start - (distance : Int)) :=
    hOriginAtOrigin
  obtain ⟨final, hFinalStep, hFinalPhase, hFinalHead,
      hFinalBuffer, hFinalSimulatedState, hFinalNegative, hFinalTape⟩ :=
    VerifierConfiguration.step_seekWorkHead_reaches_checkCertificateAction
      M atOrigin hWorkPhase
      (by simpa [VerifierConfiguration.markerAt, hOriginHead] using
        hWorkHeadAtOrigin)
  have hOneRun :
      VerifierConfiguration.run M 1 atOrigin = final := by
    simp [VerifierConfiguration.run, hFinalStep]
  have hRun :
      VerifierConfiguration.run M (distance + 2) cfg = final := by
    have hConcat :=
      VerifierConfiguration.run_add_of_all_prefix_steps
        M (distance + 1) 1 cfg hOriginSteps
    calc
      VerifierConfiguration.run M (distance + 2) cfg =
          VerifierConfiguration.run M ((distance + 1) + 1) cfg := by
            congr 1 <;> omega
      _ = VerifierConfiguration.run M 1
            (VerifierConfiguration.run M (distance + 1) cfg) := hConcat
      _ = VerifierConfiguration.run M 1 atOrigin := by rw [hOriginRun]
      _ = final := hOneRun
  have hAllSteps :
      ∀ i, i < distance + 2 →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next := by
    have hConcat :=
      VerifierConfiguration.run_all_steps_of_concat
        M cfg atOrigin (distance + 1) 1 hOriginRun hOriginSteps
        (by
          intro i hi
          have hIndex : i = 0 := by omega
          subst i
          exact ⟨final, by simpa [VerifierConfiguration.run] using hFinalStep⟩)
    intro i hi
    have hBound : i < (distance + 1) + 1 := by omega
    exact hConcat i hBound
  have hFinalOriginUnique :
      final.uniqueMarkerAt M .origin
        (start - (distance : Int)) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := atOrigin) (after := final)
      .origin (start - (distance : Int)) hFinalTape hOriginAtOrigin
  have hFinalWorkHeadUnique :
      final.uniqueMarkerAt M .workHead
        (start - (distance : Int)) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := atOrigin) (after := final)
      .workHead (start - (distance : Int)) hFinalTape hWorkHeadUniqueAtOrigin
  have hFinalHead' :
      final.head = start - (distance : Int) :=
    hFinalHead.trans hOriginHead
  have hWorkValue :
      (final.tape (start - (distance : Int))).workValue M =
        (cfg.tape (start - (distance : Int))).workValue M := by
    rw [hFinalTape, hOriginTape]
  refine ⟨final, hRun, hFinalPhase, hFinalHead', hFinalOriginUnique,
    hFinalWorkHeadUnique, ?_, ?_, ?_, hWorkValue, hAllSteps,
    fun position => (hFinalTape position).trans (hOriginTape position)⟩
  · exact hFinalSimulatedState.trans hSimulatedState
  · exact hFinalBuffer.trans hBuffer
  · exact hFinalNegative.trans hNegative



/--
The complete canonical execution chain, together with the first fixed-width
block read and its decoded certificate symbol. Keeping this proposition as a
named interface prevents downstream theorems from dropping the reachability
and successful-transition premises when they specialize the witness.
-/
def CanonicalFirstBlockDecode
    (M : NTM q g) (input witness : Input)
    (choice : Option (NTMAction q g)) : Prop :=
    ∃ reached initialized copied afterCopy next readStart readEnd checked,
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input witness).length +
          input.length + 2)
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = reached ∧
      reached.step M = some initialized ∧
      initialized.control.phase = VerifierPhase.returnToPrefixCursor ∧
      VerifierConfiguration.run M (input.length + 1) initialized = copied ∧
      copied.control.phase = VerifierPhase.copyInput ∧
      copied.head = 0 ∧
      VerifierConfiguration.run M
        (input.length * (2 * (input.length - 1) + 7)) copied = afterCopy ∧
      afterCopy.control.phase = VerifierPhase.copyInput ∧
      afterCopy.head = (input.length : Int) ∧
      afterCopy.step M = some next ∧
      next.control.phase = VerifierPhase.seekDataCursorForWitness ∧
      VerifierConfiguration.run M (input.length + 1) next = readStart ∧
      readStart.control.phase = VerifierPhase.readCertificateBlock ∧
      readStart.head =
        ((2 * input.length + 1 : Nat) : Int) ∧
      readStart.uniqueMarkerAt M .rawCursor
        ((2 * input.length + 1 : Nat) : Int) ∧
      readStart.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      readStart.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      VerifierControlState.initialBlockAccumulator M readStart.control ∧
      VerifierConfiguration.run M
        (2 * NTMActionBitBlock.width q g) readStart = readEnd ∧
      (∀ i, i < 2 * NTMActionBitBlock.width q g →
        ∃ next,
          (VerifierConfiguration.run M i readStart).step M = some next) ∧
      readEnd.control.phase = VerifierPhase.seekOrigin ∧
      readEnd.head =
        ((2 * input.length + 1 + NTMActionBitBlock.width q g : Nat) : Int) ∧
      readEnd.uniqueMarkerAt M .rawCursor readEnd.head ∧
      readEnd.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      readEnd.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      readEnd.control.blockOffset.val = NTMActionBitBlock.width q g ∧
      (∀ marker, marker ≠ .rawCursor → ∀ position,
        (readEnd.tape position).hasMarker M marker =
          (readStart.tape position).hasMarker M marker) ∧
      (∀ position,
        (readEnd.tape position).rawValue =
          (readStart.tape position).rawValue) ∧
      (∀ i, ∀ hIndex : i < NTMActionBitBlock.width q g,
        readEnd.control.blockBuffer ⟨i, hIndex⟩ = witness[i]?) ∧
      readEnd.control.bufferedBlock =
        encodeNTMActionBitBlock q g choice ∧
      decodeNTMActionBitBlock q g readEnd.control.bufferedBlock =
        some choice ∧
      VerifierConfiguration.run M
        (input.length + NTMActionBitBlock.width q g + 2) readEnd =
          checked ∧
      checked.control.phase = VerifierPhase.checkCertificateAction ∧
      checked.head = ((input.length + 1 : Nat) : Int) ∧
      checked.control.simulatedState = (M.initialConfig input).state ∧
      (checked.tape checked.head).workValue M =
        (M.initialConfig input).tape (M.initialConfig input).head ∧
      checked.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      checked.uniqueMarkerAt M .workHead ((input.length : Int) + 1) ∧
      checked.control.simulatedState = readEnd.control.simulatedState ∧
      checked.control.blockBuffer = readEnd.control.blockBuffer ∧
      checked.control.workHeadNegative = readEnd.control.workHeadNegative ∧
      (∀ position, checked.tape position = readEnd.tape position)

/--
Once the witness prefix is the canonical flattened encoding of one action
block, the canonical bounded execution reads that block into finite control,
reconstructs the exact block structure, and decodes the original transition
or stop symbol. The conclusion retains the full preparation and read chain
from the canonical encoded-input initial configuration.
-/
theorem VerifierConfiguration.run_encodedInputWitness_decodesFirstBlock
    (M : NTM q g) (input witness : Input)
    (choice : Option (NTMAction q g))
    (hEnough :
      NTMActionBitBlock.width q g ≤ witness.length)
    (hPrefix :
      witness.take (NTMActionBitBlock.width q g) =
        flattenNTMActionBitBlock q g
          (encodeNTMActionBitBlock q g choice)) :
    CanonicalFirstBlockDecode M input witness choice := by
  obtain ⟨reached, initialized, copied, afterCopy, next, readStart,
      readEnd, hInitialRun, hSetStep, hReturnPhase, hReturnRun,
      hCopyPhase, hCopyHead, hAfterCopyRun, hAfterCopyPhase,
      hAfterCopyHead, hEndStep, hSeekPhase, hScanRun,
      hReadPhase, hReadHead, hRawCursorUnique,
      hReadStartOriginUnique, hReadStartWorkHeadUnique,
      hReadStartPristine, hRunReadWidth, hReadStepsWidth, hReadEndPhase, hReadEndHead,
      hReadEndRawCursor, hReadEndOriginUnique, hReadEndWorkHeadUnique,
      hReadEndOffset, hOtherMarkersAfterRead,
      hRawTrackAfterRead, hReadEndWorkValuePreserved,
      hReadEndSimulatedState, hReadEndWorkHeadNegative,
      hReadEndInitialWork, hFinalBuffer⟩ :=
    VerifierConfiguration.run_encodedInputWitness_readsFirstBlock
      M input witness hEnough

  have hBuffer :
      ∀ i, ∀ hIndex : i < NTMActionBitBlock.width q g,
        (flattenNTMActionBitBlock q g
          (encodeNTMActionBitBlock q g choice))[i]? =
          some (readEnd.control.blockBuffer ⟨i, hIndex⟩) := by
    intro i hIndex
    have hFlatTake :
        (flattenNTMActionBitBlock q g
          (encodeNTMActionBitBlock q g choice))[i]? =
          (witness.take (NTMActionBitBlock.width q g))[i]? := by
      rw [← hPrefix]
    have hTake :
        (witness.take (NTMActionBitBlock.width q g))[i]? =
          witness[i]? :=
      list_getElem?_take_of_lt witness
        (NTMActionBitBlock.width q g) i hIndex
    have hStored := hFinalBuffer i hIndex
    calc
      (flattenNTMActionBitBlock q g
        (encodeNTMActionBitBlock q g choice))[i]? =
          (witness.take (NTMActionBitBlock.width q g))[i]? := hFlatTake
      _ = witness[i]? := hTake
      _ = some (readEnd.control.blockBuffer ⟨i, hIndex⟩) := by
        simpa using hStored.symm

  have hBufferedBlock :=
    VerifierControlState.bufferedBlock_eq_of_flatten
      readEnd.control (encodeNTMActionBitBlock q g choice) hBuffer
  have hDecode :
      decodeNTMActionBitBlock q g readEnd.control.bufferedBlock =
        some choice := by
    rw [hBufferedBlock]
    exact decodeNTMActionBitBlock_encode q g choice

  let distance := input.length + NTMActionBitBlock.width q g
  have hMarkerPosition :
      readEnd.head - (distance : Int) =
        ((input.length + 1 : Nat) : Int) := by
    dsimp [distance]
    rw [hReadEndHead]
    push_cast
    omega
  have hOriginForScan :
      readEnd.uniqueMarkerAt M .origin
        (readEnd.head - (distance : Int)) := by
    rw [hMarkerPosition]
    exact hReadEndOriginUnique
  have hWorkHeadForScan :
      readEnd.uniqueMarkerAt M .workHead
        (readEnd.head - (distance : Int)) := by
    rw [hMarkerPosition]
    exact hReadEndWorkHeadUnique
  obtain ⟨checked, hCheckRun, hCheckPhase, hCheckHead,
      hCheckedOriginUnique, hCheckedWorkHeadUnique,
      hCheckedState, hCheckedBuffer, hCheckedNegative,
      hCheckedWorkValue, hCheckSteps, hCheckedTape⟩ :=
    VerifierConfiguration.run_seekOriginAndSeekWorkHead_reaches_checkCertificateAction
      M readEnd readEnd.head distance hReadEndPhase rfl
      hOriginForScan hWorkHeadForScan
  have hCheckHead' :
      checked.head = ((input.length + 1 : Nat) : Int) := by
    rw [hCheckHead, hMarkerPosition]
  have hCheckedOriginUnique' :
      checked.uniqueMarkerAt M .origin ((input.length : Int) + 1) := by
    simpa [hMarkerPosition] using hCheckedOriginUnique
  have hCheckedWorkHeadUnique' :
      checked.uniqueMarkerAt M .workHead ((input.length : Int) + 1) := by
    simpa [hMarkerPosition] using hCheckedWorkHeadUnique

  have hReadEndInitialState :
      readEnd.control.simulatedState = (M.initialConfig input).state := by
    calc
      readEnd.control.simulatedState = readStart.control.simulatedState :=
        hReadEndSimulatedState
      _ = M.initialState := hReadStartPristine.1
      _ = (M.initialConfig input).state := by rfl

  have hCheckedInitialState :
      checked.control.simulatedState = (M.initialConfig input).state :=
    hCheckedState.trans hReadEndInitialState

  have hCheckedCellPosition :
      checked.head = readEnd.head - (distance : Int) := by
    rw [hCheckHead, hMarkerPosition]

  have hCheckedInitialWork :
      (checked.tape checked.head).workValue M =
        (M.initialConfig input).tape (M.initialConfig input).head := by
    calc
      (checked.tape checked.head).workValue M =
          (checked.tape (readEnd.head - (distance : Int))).workValue M := by
            rw [hCheckedCellPosition]
      _ = (readEnd.tape (readEnd.head - (distance : Int))).workValue M :=
        hCheckedWorkValue
      _ = (readEnd.tape ((input.length + 1 : Nat) : Int)).workValue M := by
        rw [hMarkerPosition]
      _ = (M.initialConfig input).tape (M.initialConfig input).head :=
        hReadEndInitialWork

  exact ⟨reached, initialized, copied, afterCopy, next, readStart,
    readEnd, checked, hInitialRun, hSetStep, hReturnPhase, hReturnRun,
    hCopyPhase, hCopyHead, hAfterCopyRun, hAfterCopyPhase,
    hAfterCopyHead, hEndStep, hSeekPhase, hScanRun,
    hReadPhase, hReadHead, hRawCursorUnique,
    hReadStartOriginUnique, hReadStartWorkHeadUnique,
    hReadStartPristine, hRunReadWidth, hReadStepsWidth,
    hReadEndPhase, hReadEndHead, hReadEndRawCursor,
    hReadEndOriginUnique, hReadEndWorkHeadUnique,
    hReadEndOffset, hOtherMarkersAfterRead,
    hRawTrackAfterRead, hFinalBuffer, hBufferedBlock, hDecode,
    hCheckRun, hCheckPhase, hCheckHead',
    hCheckedInitialState, hCheckedInitialWork,
    hCheckedOriginUnique', hCheckedWorkHeadUnique',
    hCheckedState, hCheckedBuffer, hCheckedNegative, hCheckedTape⟩

/--
For a nonempty canonical NTM path certificate, the actual encoded-input
execution reads and decodes its first path symbol. This includes the final
stop symbol: it is decoded as none, but acceptance of that symbol is handled
by a separate verifier-phase proof obligation.
-/
theorem VerifierConfiguration.run_encodedInputWitness_decodesFirstPathCertificateStep
    (M : NTM q g) (input : Input)
    (choice : Option (NTMAction q g))
    (rest : NTMPathCertificate q g) :
    CanonicalFirstBlockDecode M input
      (M.flattenBitPathCertificate
        (M.encodePathCertificate (choice :: rest))) choice := by
  let witness :=
    M.flattenBitPathCertificate
      (M.encodePathCertificate (choice :: rest))
  have hBlockLength :
      (M.encodePathCertificate (choice :: rest)).length =
        (choice :: rest).length :=
    NTM.encodePathCertificate_length M (choice :: rest)
  have hWitnessLength :
      witness.length =
        NTMActionBitBlock.width q g * (rest.length + 1) := by
    dsimp [witness]
    rw [NTM.flattenBitPathCertificate_length, hBlockLength]
    simp
  have hWidthPositive :
      0 < NTMActionBitBlock.width q g := by
    have hLowerBound := NTMActionBitBlock.width_ge_nine M
    omega
  have hEnough :
      NTMActionBitBlock.width q g ≤ witness.length := by
    rw [hWitnessLength]
    have hAtLeastOne : 1 ≤ rest.length + 1 := by omega
    have hMul :=
      Nat.mul_le_mul_left (NTMActionBitBlock.width q g) hAtLeastOne
    simpa using hMul
  have hPrefix :
      witness.take (NTMActionBitBlock.width q g) =
        flattenNTMActionBitBlock q g
          (encodeNTMActionBitBlock q g choice) := by
    dsimp [witness]
    exact NTM.flattenBitPathCertificate_encodePathCertificate_take_head
      M choice rest
  simpa [witness] using
    (VerifierConfiguration.run_encodedInputWitness_decodesFirstBlock
      M input witness choice hEnough hPrefix)

/--
Decoding commutes with every bounded execution of the compiled DTM.
This isolates the remaining correctness obligation to the structured
finite-control program itself.
-/
theorem NTM.oneTapeVerifier_run_simulation (M : NTM q g)
    (steps : Nat)
    (cfg : Configuration
      (VerifierControlState.count q g) (VerifierTapeAlphabetSize g)) :
    decodeVerifierConfiguration M (run M.oneTapeVerifier steps cfg) =
      VerifierConfiguration.run M steps
        (decodeVerifierConfiguration M cfg) := by
  induction steps generalizing cfg with
  | zero =>
      rfl
  | succ steps ih =>
      cases hStep : step M.oneTapeVerifier cfg with
      | none =>
          have hStructured :
              (decodeVerifierConfiguration M cfg).step M = none := by
            have h := M.oneTapeVerifier_step_simulation cfg
            simpa [hStep] using h.symm
          simp [run, hStep, VerifierConfiguration.run, hStructured]
      | some next =>
          have hStructured :
              (decodeVerifierConfiguration M cfg).step M =
                some (decodeVerifierConfiguration M next) := by
            have h := M.oneTapeVerifier_step_simulation cfg
            simpa [hStep] using h.symm
          simp [run, hStep, VerifierConfiguration.run,
            hStructured, ih next]


/-- The selected DTM's accepting state is exactly the encoded accept control. -/
theorem NTM.oneTapeVerifier_state_accepting_iff
    (M : NTM q g)
    (cfg : Configuration
      (VerifierControlState.count q g) (VerifierTapeAlphabetSize g)) :
    cfg.state = M.oneTapeVerifier.acceptingState ↔
      (decodeVerifierConfiguration M cfg).control =
        VerifierControlState.accepting M := by
  constructor
  · intro hState
    have hControl :
        decodeVerifierControlState cfg.state =
          VerifierControlState.accepting M := by
      rw [hState]
      exact M.oneTapeVerifier_acceptingState_decoded
    exact hControl
  · intro hControl
    have hEncoded := congrArg encodeVerifierControlState hControl
    calc
      cfg.state =
          encodeVerifierControlState
            (decodeVerifierControlState cfg.state) := by
              exact (Equiv.apply_symm_apply
                (Fintype.equivFin (VerifierControlState q g)) cfg.state).symm
      _ = encodeVerifierControlState (VerifierControlState.accepting M) :=
        hEncoded
      _ = M.oneTapeVerifier.acceptingState := rfl

/-- The selected DTM's rejecting state is exactly the encoded reject control. -/
theorem NTM.oneTapeVerifier_state_rejecting_iff
    (M : NTM q g)
    (cfg : Configuration
      (VerifierControlState.count q g) (VerifierTapeAlphabetSize g)) :
    cfg.state = M.oneTapeVerifier.rejectingState ↔
      (decodeVerifierConfiguration M cfg).control =
        VerifierControlState.rejecting M := by
  constructor
  · intro hState
    have hControl :
        decodeVerifierControlState cfg.state =
          VerifierControlState.rejecting M := by
      rw [hState]
      exact M.oneTapeVerifier_rejectingState_decoded
    exact hControl
  · intro hControl
    have hEncoded := congrArg encodeVerifierControlState hControl
    calc
      cfg.state =
          encodeVerifierControlState
            (decodeVerifierControlState cfg.state) := by
              exact (Equiv.apply_symm_apply
                (Fintype.equivFin (VerifierControlState q g)) cfg.state).symm
      _ = encodeVerifierControlState (VerifierControlState.rejecting M) :=
        hEncoded
      _ = M.oneTapeVerifier.rejectingState := rfl

/-- Bounded DTM execution from its raw binary input agrees with the structured run. -/
theorem NTM.oneTapeVerifier_run_from_input
    (M : NTM q g) (steps : Nat) (input : Input) :
    decodeVerifierConfiguration M
      (run M.oneTapeVerifier steps
        (initialConfiguration M.oneTapeVerifier input)) =
      VerifierConfiguration.run M steps
        (VerifierConfiguration.initial M input) := by
  rw [NTM.oneTapeVerifier_run_simulation]
  rw [NTM.decodeVerifierConfiguration_initial]

/-- Bounded structured runs compose, including runs that stop early. -/
theorem VerifierConfiguration.run_add_eq
    (M : NTM q g) (first second : Nat)
    (cfg : VerifierConfiguration q g) :
    VerifierConfiguration.run M (first + second) cfg =
      VerifierConfiguration.run M second
        (VerifierConfiguration.run M first cfg) := by
  induction first generalizing cfg with
  | zero => simp [VerifierConfiguration.run]
  | succ n ih =>
      have hCount : n + 1 + second = (n + second) + 1 := by omega
      rw [hCount]
      cases hStep : cfg.step M with
      | none =>
          have hStuck : ∀ k, VerifierConfiguration.run M k cfg = cfg := by
            intro k
            cases k <;> simp [VerifierConfiguration.run, hStep]
          simp only [hStuck]
      | some next =>
          simp only [VerifierConfiguration.run, hStep]
          exact ih next

/-- Chain two bounded structured runs through a shared configuration. -/
theorem VerifierConfiguration.run_chain
    (M : NTM q g) {first second : Nat}
    {start middle finish : VerifierConfiguration q g}
    (hFirst : VerifierConfiguration.run M first start = middle)
    (hSecond : VerifierConfiguration.run M second middle = finish) :
    VerifierConfiguration.run M (first + second) start = finish := by
  rw [VerifierConfiguration.run_add_eq, hFirst, hSecond]

/-- A successful structured step is a bounded run of length one. -/
theorem VerifierConfiguration.run_one_of_step
    (M : NTM q g) {cfg next : VerifierConfiguration q g}
    (hStep : cfg.step M = some next) :
    VerifierConfiguration.run M 1 cfg = next := by
  show VerifierConfiguration.run M (Nat.succ 0) cfg = next
  simp [VerifierConfiguration.run, hStep]

/--
An accepted canonical certificate whose first symbol is `some action` enables
the two one-tape steps that apply that action at the action-check
configuration supplied by the canonical first-block decoder.
-/
theorem VerifierConfiguration.decodedFirstAction_executes
    (M : NTM q g) (input : Input)
    (action : NTMAction q g) (rest : NTMPathCertificate q g)
    (hVerify :
      M.verifyEncodedInputWitness
        (encodeInputWitness input
          (M.flattenBitPathCertificate
            (M.encodePathCertificate (some action :: rest)))) = true) :
    ∃ checked pending after : VerifierConfiguration q g,
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input
              (M.flattenBitPathCertificate
                (M.encodePathCertificate (some action :: rest)))).length +
            input.length + 2 +
          1 +
          (input.length + 1) +
          input.length * (2 * (input.length - 1) + 7) +
          1 +
          (input.length + 1) +
          2 * NTMActionBitBlock.width q g +
          (input.length + NTMActionBitBlock.width q g + 2))
        (VerifierConfiguration.initial M
          (encodeInputWitness input
            (M.flattenBitPathCertificate
              (M.encodePathCertificate (some action :: rest))))) = checked ∧
      checked.control.phase = .checkCertificateAction ∧
      checked.step M = some pending ∧
      pending.step M = some after ∧
      after.control.phase = .returnToWitnessCursor ∧
      after.control.simulatedState = action.1 ∧
      after.head = moveHead ((input.length : Int) + 1) action.2.2 ∧
      (after.tape ((input.length : Int) + 1)).workValue M = action.2.1 ∧
      after.uniqueMarkerAt M .workHead after.head ∧
      after.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      after.control.workHeadNegative = decide (action.2.2 = .left) ∧
      after.control.blockOffset.val = 0 ∧
      (∀ bit, after.control.blockBuffer bit = false) ∧
      after.uniqueMarkerAt M .rawCursor
        ((2 * input.length + 1 + NTMActionBitBlock.width q g : Nat) : Int) := by
  have hValid :=
    M.verifyEncodedInputWitness_firstAction_valid input action rest hVerify
  obtain ⟨_, _, _, _, _, _, readEnd, checked,
      hInitialRun, hSetStep, _, hReturnRun, _, _, hCopyRun, _, _, hEndStep,
      _, hScanRun, _, _, _, _, _, _,
      hReadRun, _, _, hReadHead, hRawEnd, _, _, _, _, _,
      _, _, hDecoded, hCheckRun, hPhase, hHead, hState, hWork, hOrigin,
      hWorkHead, _, hBuffer, _, hCheckTape⟩ :=
    VerifierConfiguration.run_encodedInputWitness_decodesFirstPathCertificateStep
      M input (some action) rest
  have hHead' : checked.head = (input.length : Int) + 1 := by omega
  have hBlock :
      checked.control.bufferedBlock = readEnd.control.bufferedBlock := by
    unfold VerifierControlState.bufferedBlock
    rw [hBuffer]
  obtain ⟨pending, hStep₁, hPhase₁, hState₁, hOffset₁, hBuffer₁, hMove,
      hNegative₁, hAbsent,
      hKeep₁, hWritten⟩ :=
    VerifierConfiguration.step_checkCertificateAction_clearWorkHead
      M checked action hPhase
      (by rw [hBlock]; exact hDecoded)
      (by rw [hState]; exact hValid.2.1)
      (by rw [hState]; exact hValid.2.2)
      (by rw [hState, hWork]; exact hValid.1)
      (by rw [hHead']; exact hWorkHead.1)
      (fun position hMarker => by
        rw [hHead']; exact hWorkHead.2 position hMarker)
  obtain ⟨after, hStep₂, hSame, hPhase₂, hNegative₂, hUnique, hKeep₂,
      hState₂, hWork₂, hOffset₂, hBuffer₂⟩ :=
    VerifierConfiguration.step_advanceWorkHead_restoreWorkHead
      M pending hPhase₁ hAbsent
  have hOriginTrack : ∀ position,
      (after.tape position).hasMarker M .origin =
        (checked.tape position).hasMarker M .origin :=
    fun position =>
      (hKeep₂ .origin (by decide) position).trans
        (hKeep₁ .origin (by decide) position)
  have hRun :=
      (VerifierConfiguration.run_chain M
        (VerifierConfiguration.run_chain M
          (VerifierConfiguration.run_chain M
            (VerifierConfiguration.run_chain M
              (VerifierConfiguration.run_chain M
                (VerifierConfiguration.run_chain M
                  (VerifierConfiguration.run_chain M hInitialRun
                    (VerifierConfiguration.run_one_of_step M hSetStep))
                  hReturnRun)
                hCopyRun)
              (VerifierConfiguration.run_one_of_step M hEndStep))
            hScanRun)
          hReadRun)
        hCheckRun)
  have hOriginHere :
      ((checked.tape checked.head).toCell M).hasMarker .origin = true := by
    rw [hHead']
    exact hOrigin.1
  rw [if_pos hOriginHere] at hNegative₁
  have hNegative :
      after.control.workHeadNegative = decide (action.2.2 = .left) := by
    rw [hNegative₂]
    by_cases hAt : (pending.tape pending.head).hasMarker M .origin = true
    · have hChecked : checked.markerAt M .origin pending.head := by
        unfold VerifierConfiguration.markerAt
        rw [← hKeep₁ .origin (by decide)]
        exact hAt
      have hPosition := hOrigin.2 _ hChecked
      rw [hMove, hHead'] at hPosition
      have hNotLeft : action.2.2 ≠ .left := by
        intro hLeft
        rw [hLeft] at hPosition
        simp only [moveHead] at hPosition
        omega
      rw [if_pos (show
        ((pending.tape pending.head).toCell M).hasMarker .origin = true
          from hAt)]
      simp [hNotLeft]
    · rw [if_neg (show
        ¬ ((pending.tape pending.head).toCell M).hasMarker .origin = true
          from hAt)]
      exact hNegative₁
  have hRawTrack : ∀ position,
      (after.tape position).hasMarker M .rawCursor =
        (readEnd.tape position).hasMarker M .rawCursor := by
    intro position
    rw [hKeep₂ .rawCursor (by decide) position,
      hKeep₁ .rawCursor (by decide) position, hCheckTape position]
  rw [hReadHead] at hRawEnd
  refine ⟨checked, pending, after, hRun, hPhase, hStep₁, hStep₂, hPhase₂,
    hState₂.trans hState₁, ?_, ?_, ?_, ?_, hNegative, ?_, ?_, ?_⟩
  · rw [hSame, hMove, hHead']
  · rw [← hHead', hWork₂]
    exact hWritten
  · rw [hSame]
    exact hUnique
  · constructor
    · unfold VerifierConfiguration.markerAt
      rw [hOriginTrack]
      exact hOrigin.1
    · intro other hOther
      apply hOrigin.2 other
      unfold VerifierConfiguration.markerAt at hOther ⊢
      rw [hOriginTrack] at hOther
      exact hOther
  · rw [hOffset₂]
    exact hOffset₁
  · intro bit
    rw [hBuffer₂]
    exact hBuffer₁ bit
  · constructor
    · unfold VerifierConfiguration.markerAt
      rw [hRawTrack]
      exact hRawEnd.1
    · intro other hOther
      apply hRawEnd.2 other
      unfold VerifierConfiguration.markerAt at hOther ⊢
      rw [hRawTrack] at hOther
      exact hOther

/--
An accepted canonical certificate whose first symbol is `some action` drives
the one-tape verifier from its initial configuration, in one bounded run,
through the application of that action.
-/
theorem VerifierConfiguration.run_encodedInputWitness_executesFirstAction
    (M : NTM q g) (input : Input)
    (action : NTMAction q g) (rest : NTMPathCertificate q g)
    (hVerify :
      M.verifyEncodedInputWitness
        (encodeInputWitness input
          (M.flattenBitPathCertificate
            (M.encodePathCertificate (some action :: rest)))) = true) :
    ∃ after : VerifierConfiguration q g,
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input
              (M.flattenBitPathCertificate
                (M.encodePathCertificate (some action :: rest)))).length +
            input.length + 2 +
          1 +
          (input.length + 1) +
          input.length * (2 * (input.length - 1) + 7) +
          1 +
          (input.length + 1) +
          2 * NTMActionBitBlock.width q g +
          (input.length + NTMActionBitBlock.width q g + 2) +
          1 + 1)
        (VerifierConfiguration.initial M
          (encodeInputWitness input
            (M.flattenBitPathCertificate
              (M.encodePathCertificate (some action :: rest))))) = after ∧
      after.control.phase = .returnToWitnessCursor ∧
      after.control.simulatedState = action.1 ∧
      after.head = moveHead ((input.length : Int) + 1) action.2.2 ∧
      (after.tape ((input.length : Int) + 1)).workValue M = action.2.1 ∧
      after.uniqueMarkerAt M .workHead after.head ∧
      after.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      after.control.workHeadNegative = decide (action.2.2 = .left) ∧
      after.control.blockOffset.val = 0 ∧
      (∀ bit, after.control.blockBuffer bit = false) ∧
      after.uniqueMarkerAt M .rawCursor
        ((2 * input.length + 1 + NTMActionBitBlock.width q g : Nat) : Int) := by
  obtain ⟨_, _, after, hRun, _, hStep₁, hStep₂, hRest⟩ :=
    VerifierConfiguration.decodedFirstAction_executes
      M input action rest hVerify
  exact ⟨after,
    VerifierConfiguration.run_chain M
      (VerifierConfiguration.run_chain M hRun
        (VerifierConfiguration.run_one_of_step M hStep₁))
      (VerifierConfiguration.run_one_of_step M hStep₂),
    hRest⟩

/--
The scan back to the witness cursor moves right until the first cell carrying
`rawCursor`, then enters the next block read without changing the tape.
-/
theorem VerifierConfiguration.run_returnToWitnessCursor
    (M : NTM q g) (distance : Nat) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .returnToWitnessCursor)
    (hTarget :
      (cfg.tape (cfg.head + (distance : Int))).hasMarker M .rawCursor = true)
    (hBefore : ∀ i : Nat, i < distance →
      (cfg.tape (cfg.head + (i : Int))).hasMarker M .rawCursor = false) :
    VerifierConfiguration.run M (distance + 1) cfg =
      { control := { cfg.control with phase := .readCertificateBlock }
        head := cfg.head + (distance : Int)
        tape := cfg.tape } := by
  induction distance generalizing cfg with
  | zero =>
      have hMarker :
          ((cfg.tape cfg.head).toCell M).hasMarker .rawCursor = true := by
        simpa [VerifierTapeSymbol.hasMarker] using hTarget
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some ({ cfg.control with phase := .readCertificateBlock },
              cfg.tape cfg.head, .stay) := by
        simp [NTM.verifierControlProgram, hPhase, hMarker]
      have hSame :
          (fun position => if position = cfg.head then cfg.tape cfg.head
            else cfg.tape position) = cfg.tape := by
        funext position
        by_cases h : position = cfg.head <;> simp [h]
      have hStep : cfg.step M = some
          { control := { cfg.control with phase := .readCertificateBlock }
            head := cfg.head
            tape := cfg.tape } := by
        unfold VerifierConfiguration.step
        rw [hProgram]
        simp only [moveHead, hSame]
      simpa using VerifierConfiguration.run_one_of_step M hStep
  | succ n ih =>
      have hMarker :
          ((cfg.tape cfg.head).toCell M).hasMarker .rawCursor = false := by
        simpa [VerifierTapeSymbol.hasMarker] using hBefore 0 (by omega)
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (cfg.control, cfg.tape cfg.head, .right) := by
        simp [NTM.verifierControlProgram, hPhase, hMarker]
      have hSame :
          (fun position => if position = cfg.head then cfg.tape cfg.head
            else cfg.tape position) = cfg.tape := by
        funext position
        by_cases h : position = cfg.head <;> simp [h]
      obtain ⟨next, hNext⟩ : ∃ next : VerifierConfiguration q g,
          next =
            { control := cfg.control
              head := cfg.head + 1
              tape := cfg.tape } := ⟨_, rfl⟩
      have hNextControl : next.control = cfg.control := by rw [hNext]
      have hNextHead : next.head = cfg.head + 1 := by rw [hNext]
      have hNextTape : next.tape = cfg.tape := by rw [hNext]
      have hStep : cfg.step M = some next := by
        unfold VerifierConfiguration.step
        rw [hProgram, hNext]
        simp only [moveHead, hSame]
      have hHead : next.head + (n : Int) =
          cfg.head + ((n + 1 : Nat) : Int) := by
        rw [hNextHead]
        omega
      have hRest := ih next
        (by rw [hNextControl]; exact hPhase)
        (by rw [hNextTape, hHead]; exact hTarget)
        (fun i hi => by
          have hShift : next.head + (i : Int) =
              cfg.head + ((i + 1 : Nat) : Int) := by
            rw [hNextHead]
            omega
          rw [hNextTape, hShift]
          exact hBefore (i + 1) (by omega))
      have hChain :=
        VerifierConfiguration.run_chain M
          (VerifierConfiguration.run_one_of_step M hStep) hRest
      rw [Nat.add_comm (n + 1) 1, hChain, hNextControl, hNextTape, hHead]

/--
After applying the first action, the verifier returns to the witness cursor in
one bounded run from the initial tape, ready to read the second action block.
-/
theorem VerifierConfiguration.run_encodedInputWitness_returnsAfterFirstAction
    (M : NTM q g) (input : Input)
    (action : NTMAction q g) (rest : NTMPathCertificate q g)
    (hVerify :
      M.verifyEncodedInputWitness
        (encodeInputWitness input
          (M.flattenBitPathCertificate
            (M.encodePathCertificate (some action :: rest)))) = true) :
    ∃ (distance : Nat) (final : VerifierConfiguration q g),
      distance ≤ input.length + NTMActionBitBlock.width q g + 1 ∧
      VerifierConfiguration.run M
        (2 * (encodeInputWitness input
              (M.flattenBitPathCertificate
                (M.encodePathCertificate (some action :: rest)))).length +
            input.length + 2 +
          1 +
          (input.length + 1) +
          input.length * (2 * (input.length - 1) + 7) +
          1 +
          (input.length + 1) +
          2 * NTMActionBitBlock.width q g +
          (input.length + NTMActionBitBlock.width q g + 2) +
          1 + 1 + (distance + 1))
        (VerifierConfiguration.initial M
          (encodeInputWitness input
            (M.flattenBitPathCertificate
              (M.encodePathCertificate (some action :: rest))))) = final ∧
      final.control.phase = .readCertificateBlock ∧
      final.head =
        ((2 * input.length + 1 + NTMActionBitBlock.width q g : Nat) : Int) ∧
      final.control.simulatedState = action.1 ∧
      final.control.workHeadNegative = decide (action.2.2 = .left) ∧
      final.control.blockOffset.val = 0 ∧
      (∀ bit, final.control.blockBuffer bit = false) ∧
      (final.tape ((input.length : Int) + 1)).workValue M = action.2.1 ∧
      final.uniqueMarkerAt M .workHead
        (moveHead ((input.length : Int) + 1) action.2.2) ∧
      final.uniqueMarkerAt M .origin ((input.length : Int) + 1) ∧
      final.uniqueMarkerAt M .rawCursor final.head := by
  obtain ⟨after, hRun, hPhase, hState, hHead, hWork, hWorkHead, hOrigin,
      hNegative, hOffset, hBuffer, hRaw⟩ :=
    VerifierConfiguration.run_encodedInputWitness_executesFirstAction
      M input action rest hVerify
  have hWidth := NTMActionBitBlock.width_ge_nine M
  have hBounds : (input.length : Int) ≤ after.head ∧
      after.head ≤ (input.length : Int) + 2 := by
    rw [hHead]
    cases action.2.2 <;> simp only [moveHead] <;> omega
  obtain ⟨distance, hDistance⟩ : ∃ distance : Nat,
      after.head + (distance : Int) =
        ((2 * input.length + 1 + NTMActionBitBlock.width q g : Nat) : Int) :=
    ⟨(((2 * input.length + 1 + NTMActionBitBlock.width q g : Nat) : Int) -
      after.head).toNat, by omega⟩
  have hScan :=
    VerifierConfiguration.run_returnToWitnessCursor M distance after hPhase
      (by rw [hDistance]; exact hRaw.1)
      (fun i hi => by
        cases h : (after.tape (after.head + (i : Int))).hasMarker M .rawCursor with
        | false => rfl
        | true =>
            have hPosition := hRaw.2 _ h
            omega)
  have hWorkHead' : after.uniqueMarkerAt M .workHead
      (moveHead ((input.length : Int) + 1) action.2.2) := by
    rw [← hHead]
    exact hWorkHead
  have hRaw' : after.uniqueMarkerAt M .rawCursor
      (after.head + (distance : Int)) := by
    rw [hDistance]
    exact hRaw
  exact ⟨distance, _, by omega,
    VerifierConfiguration.run_chain M hRun hScan,
    rfl, hDistance, hState, hNegative, hOffset, hBuffer, hWork,
    hWorkHead', hOrigin, hRaw'⟩

/--
The work-head scan moves right one cell at a time until the first cell carrying
`workHead`, then enters `.checkCertificateAction` without changing the tape.
-/
theorem VerifierConfiguration.run_seekWorkHead_right
    (M : NTM q g) (distance : Nat) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .seekWorkHead)
    (hSide : cfg.control.workHeadNegative = false)
    (hTarget :
      (cfg.tape (cfg.head + (distance : Int))).hasMarker M .workHead = true)
    (hBefore : ∀ i : Nat, i < distance →
      (cfg.tape (cfg.head + (i : Int))).hasMarker M .workHead = false) :
    VerifierConfiguration.run M (distance + 1) cfg =
      { control := { cfg.control with phase := .checkCertificateAction }
        head := cfg.head + (distance : Int)
        tape := cfg.tape } := by
  induction distance generalizing cfg with
  | zero =>
      have hMarker :
          ((cfg.tape cfg.head).toCell M).hasMarker .workHead = true := by
        simpa [VerifierTapeSymbol.hasMarker] using hTarget
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some ({ cfg.control with phase := .checkCertificateAction },
              cfg.tape cfg.head, .stay) := by
        simp [NTM.verifierControlProgram, hPhase, hMarker]
      have hSame :
          (fun position => if position = cfg.head then cfg.tape cfg.head
            else cfg.tape position) = cfg.tape := by
        funext position
        by_cases h : position = cfg.head <;> simp [h]
      have hStep : cfg.step M = some
          { control := { cfg.control with phase := .checkCertificateAction }
            head := cfg.head
            tape := cfg.tape } := by
        unfold VerifierConfiguration.step
        rw [hProgram]
        simp only [moveHead, hSame]
      simpa using VerifierConfiguration.run_one_of_step M hStep
  | succ n ih =>
      have hMarker :
          ((cfg.tape cfg.head).toCell M).hasMarker .workHead = false := by
        simpa [VerifierTapeSymbol.hasMarker] using hBefore 0 (by omega)
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (cfg.control, cfg.tape cfg.head, .right) := by
        simp [NTM.verifierControlProgram, hPhase, hMarker, hSide]
      have hSame :
          (fun position => if position = cfg.head then cfg.tape cfg.head
            else cfg.tape position) = cfg.tape := by
        funext position
        by_cases h : position = cfg.head <;> simp [h]
      obtain ⟨next, hNext⟩ : ∃ next : VerifierConfiguration q g,
          next =
            { control := cfg.control
              head := cfg.head + 1
              tape := cfg.tape } := ⟨_, rfl⟩
      have hNextControl : next.control = cfg.control := by rw [hNext]
      have hNextHead : next.head = cfg.head + 1 := by rw [hNext]
      have hNextTape : next.tape = cfg.tape := by rw [hNext]
      have hStep : cfg.step M = some next := by
        unfold VerifierConfiguration.step
        rw [hProgram, hNext]
        simp only [moveHead, hSame]
      have hHead : next.head + (n : Int) =
          cfg.head + ((n + 1 : Nat) : Int) := by
        rw [hNextHead]
        omega
      have hRest := ih next
        (by rw [hNextControl]; exact hPhase)
        (by rw [hNextControl]; exact hSide)
        (by rw [hNextTape, hHead]; exact hTarget)
        (fun i hi => by
          have hShift : next.head + (i : Int) =
              cfg.head + ((i + 1 : Nat) : Int) := by
            rw [hNextHead]
            omega
          rw [hNextTape, hShift]
          exact hBefore (i + 1) (by omega))
      have hChain :=
        VerifierConfiguration.run_chain M
          (VerifierConfiguration.run_one_of_step M hStep) hRest
      rw [Nat.add_comm (n + 1) 1, hChain, hNextControl, hNextTape, hHead]

/--
The work-head scan moves left one cell at a time until the first cell carrying
`workHead`, then enters `.checkCertificateAction` without changing the tape.
-/
theorem VerifierConfiguration.run_seekWorkHead_left
    (M : NTM q g) (distance : Nat) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .seekWorkHead)
    (hSide : cfg.control.workHeadNegative = true)
    (hTarget :
      (cfg.tape (cfg.head - (distance : Int))).hasMarker M .workHead = true)
    (hBefore : ∀ i : Nat, i < distance →
      (cfg.tape (cfg.head - (i : Int))).hasMarker M .workHead = false) :
    VerifierConfiguration.run M (distance + 1) cfg =
      { control := { cfg.control with phase := .checkCertificateAction }
        head := cfg.head - (distance : Int)
        tape := cfg.tape } := by
  induction distance generalizing cfg with
  | zero =>
      have hMarker :
          ((cfg.tape cfg.head).toCell M).hasMarker .workHead = true := by
        simpa [VerifierTapeSymbol.hasMarker] using hTarget
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some ({ cfg.control with phase := .checkCertificateAction },
              cfg.tape cfg.head, .stay) := by
        simp [NTM.verifierControlProgram, hPhase, hMarker]
      have hSame :
          (fun position => if position = cfg.head then cfg.tape cfg.head
            else cfg.tape position) = cfg.tape := by
        funext position
        by_cases h : position = cfg.head <;> simp [h]
      have hStep : cfg.step M = some
          { control := { cfg.control with phase := .checkCertificateAction }
            head := cfg.head
            tape := cfg.tape } := by
        unfold VerifierConfiguration.step
        rw [hProgram]
        simp only [moveHead, hSame]
      simpa using VerifierConfiguration.run_one_of_step M hStep
  | succ n ih =>
      have hMarker :
          ((cfg.tape cfg.head).toCell M).hasMarker .workHead = false := by
        simpa [VerifierTapeSymbol.hasMarker] using hBefore 0 (by omega)
      have hProgram :
          M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
            some (cfg.control, cfg.tape cfg.head, .left) := by
        simp [NTM.verifierControlProgram, hPhase, hMarker, hSide]
      have hSame :
          (fun position => if position = cfg.head then cfg.tape cfg.head
            else cfg.tape position) = cfg.tape := by
        funext position
        by_cases h : position = cfg.head <;> simp [h]
      obtain ⟨next, hNext⟩ : ∃ next : VerifierConfiguration q g,
          next =
            { control := cfg.control
              head := cfg.head - 1
              tape := cfg.tape } := ⟨_, rfl⟩
      have hNextControl : next.control = cfg.control := by rw [hNext]
      have hNextHead : next.head = cfg.head - 1 := by rw [hNext]
      have hNextTape : next.tape = cfg.tape := by rw [hNext]
      have hStep : cfg.step M = some next := by
        unfold VerifierConfiguration.step
        rw [hProgram, hNext]
        simp only [moveHead, hSame]
      have hHead : next.head - (n : Int) =
          cfg.head - ((n + 1 : Nat) : Int) := by
        rw [hNextHead]
        omega
      have hRest := ih next
        (by rw [hNextControl]; exact hPhase)
        (by rw [hNextControl]; exact hSide)
        (by rw [hNextTape, hHead]; exact hTarget)
        (fun i hi => by
          have hShift : next.head - (i : Int) =
              cfg.head - ((i + 1 : Nat) : Int) := by
            rw [hNextHead]
            omega
          rw [hNextTape, hShift]
          exact hBefore (i + 1) (by omega))
      have hChain :=
        VerifierConfiguration.run_chain M
          (VerifierConfiguration.run_one_of_step M hStep) hRest
      rw [Nat.add_comm (n + 1) 1, hChain, hNextControl, hNextTape, hHead]

/--
From the origin scan, the work-head scan reaches an arbitrary position on
either side of the origin. The side bit selects the direction, and the
uniqueness of the `workHead` marker supplies the absence of the marker on
every skipped cell. The tape is unchanged throughout.
-/
theorem VerifierConfiguration.run_seekOriginAndWorkHead_reaches_checkCertificateAction
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (distance workDistance : Nat) (workPosition : Int)
    (hPhase : cfg.control.phase = .seekOrigin)
    (hHead : cfg.head = start)
    (hOrigin : cfg.uniqueMarkerAt M .origin (start - (distance : Int)))
    (hWorkHead : cfg.uniqueMarkerAt M .workHead workPosition)
    (hSide :
      (cfg.control.workHeadNegative = true ∧
        workPosition = start - (distance : Int) - (workDistance : Int)) ∨
      (cfg.control.workHeadNegative = false ∧
        workPosition = start - (distance : Int) + (workDistance : Int))) :
    ∃ final,
      VerifierConfiguration.run M
        ((distance + 1) + (workDistance + 1)) cfg = final ∧
      final.control.phase = .checkCertificateAction ∧
      final.head = workPosition ∧
      final.uniqueMarkerAt M .origin (start - (distance : Int)) ∧
      final.uniqueMarkerAt M .workHead workPosition ∧
      final.control.simulatedState = cfg.control.simulatedState ∧
      final.control.blockBuffer = cfg.control.blockBuffer ∧
      final.control.workHeadNegative = cfg.control.workHeadNegative ∧
      (∀ position, final.tape position = cfg.tape position) := by
  obtain ⟨atOrigin, hOriginRun, hWorkPhase, hOriginHead, _,
      hSimulatedState, hBuffer, hNegative, hOriginTape, _⟩ :=
    VerifierConfiguration.run_seekOrigin_reaches_seekWorkHead
      M cfg start distance hPhase hHead hOrigin
  have hWorkHeadAtOrigin :
      atOrigin.uniqueMarkerAt M .workHead workPosition :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := cfg) (after := atOrigin)
      .workHead workPosition hOriginTape hWorkHead
  have hAtMarker :
      (atOrigin.tape workPosition).hasMarker M .workHead = true :=
    hWorkHeadAtOrigin.1
  have hUnique : ∀ position,
      (atOrigin.tape position).hasMarker M .workHead = true →
        position = workPosition :=
    fun position h => hWorkHeadAtOrigin.2 position h
  have hScan : ∃ S : VerifierConfiguration q g,
      VerifierConfiguration.run M (workDistance + 1) atOrigin = S ∧
      S.control = { atOrigin.control with phase := .checkCertificateAction } ∧
      S.head = workPosition ∧ S.tape = atOrigin.tape := by
    rcases hSide with ⟨hNeg, hPos⟩ | ⟨hNeg, hPos⟩
    · have hNegAt : atOrigin.control.workHeadNegative = true :=
        hNegative.trans hNeg
      have hTarget :
          (atOrigin.tape (atOrigin.head - (workDistance : Int))).hasMarker M
            .workHead = true := by
        have hEq : atOrigin.head - (workDistance : Int) = workPosition := by
          omega
        rw [hEq]
        exact hAtMarker
      have hBefore : ∀ i : Nat, i < workDistance →
          (atOrigin.tape (atOrigin.head - (i : Int))).hasMarker M
            .workHead = false := by
        intro i hi
        cases h : (atOrigin.tape (atOrigin.head - (i : Int))).hasMarker M
            .workHead with
        | false => rfl
        | true =>
            have hPosition := hUnique _ h
            omega
      exact ⟨_,
        VerifierConfiguration.run_seekWorkHead_left M workDistance atOrigin
          hWorkPhase hNegAt hTarget hBefore,
        rfl, by show atOrigin.head - (workDistance : Int) = workPosition; omega,
        rfl⟩
    · have hNegAt : atOrigin.control.workHeadNegative = false :=
        hNegative.trans hNeg
      have hTarget :
          (atOrigin.tape (atOrigin.head + (workDistance : Int))).hasMarker M
            .workHead = true := by
        have hEq : atOrigin.head + (workDistance : Int) = workPosition := by
          omega
        rw [hEq]
        exact hAtMarker
      have hBefore : ∀ i : Nat, i < workDistance →
          (atOrigin.tape (atOrigin.head + (i : Int))).hasMarker M
            .workHead = false := by
        intro i hi
        cases h : (atOrigin.tape (atOrigin.head + (i : Int))).hasMarker M
            .workHead with
        | false => rfl
        | true =>
            have hPosition := hUnique _ h
            omega
      exact ⟨_,
        VerifierConfiguration.run_seekWorkHead_right M workDistance atOrigin
          hWorkPhase hNegAt hTarget hBefore,
        rfl, by show atOrigin.head + (workDistance : Int) = workPosition; omega,
        rfl⟩
  obtain ⟨S, hSRun, hSControl, hSHead, hSTape⟩ := hScan
  have hFinalTape : ∀ position, S.tape position = cfg.tape position := by
    intro position
    rw [hSTape, hOriginTape]
  refine ⟨S, VerifierConfiguration.run_chain M hOriginRun hSRun, ?_, hSHead,
    ?_, ?_, ?_, ?_, ?_, hFinalTape⟩
  · rw [hSControl]
  · exact VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := cfg) (after := S)
      .origin (start - (distance : Int)) hFinalTape hOrigin
  · exact VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := cfg) (after := S)
      .workHead workPosition hFinalTape hWorkHead
  · rw [hSControl]
    exact hSimulatedState
  · rw [hSControl]
    exact hBuffer
  · rw [hSControl]
    exact hNegative

/--
A scanned symbol whose raw value is blank is never written back with a
non-blank raw value by the control program.
-/
theorem NTM.verifierControlProgram_rawNone
    (M : NTM q g) (control : VerifierControlState q g)
    (symbol : VerifierTapeSymbol g) (hRaw : symbol.rawValue = none)
    (nextControl : VerifierControlState q g) (written : VerifierTapeSymbol g)
    (movement : Move)
    (h : M.verifierControlProgram control symbol =
      some (nextControl, written, movement)) :
    written.rawValue = none := by
  have hCellRaw : decodeRawBit (symbol.toCell M).raw = none := by
    cases symbol with
    | blank =>
        simp [VerifierTapeSymbol.toCell, VerifierTapeCell.defaultCell,
          decodeRawBit_encode]
    | inputZero => simp [VerifierTapeSymbol.rawValue] at hRaw
    | inputOne => simp [VerifierTapeSymbol.rawValue] at hRaw
    | data cell =>
        simpa [VerifierTapeSymbol.rawValue, VerifierTapeSymbol.toCell] using
          hRaw
  unfold NTM.verifierControlProgram at h
  try dsimp only at h
  split at h <;> (repeat' split at h) <;>
    first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨-, rfl, -⟩ := h
       first
       | exact hRaw
       | (simp [VerifierTapeSymbol.rawValue, VerifierTapeSymbol.updateCell,
           VerifierTapeCell.markPrefixCursor, VerifierTapeCell.markPrefixEnd,
           VerifierTapeCell.markDataCursor, VerifierTapeCell.markRawCursor,
           VerifierTapeCell.markOrigin, VerifierTapeCell.markWorkHead,
           VerifierTapeCell.setMarker, VerifierTapeCell.defaultCell,
           hCellRaw]
          done))
    | (simp at h; done)
    | (simp_all [VerifierTapeSymbol.rawValue]; done)

/-- A successful step keeps every blank raw cell blank. -/
theorem VerifierConfiguration.step_preserves_rawNone
    (M : NTM q g) (cfg next : VerifierConfiguration q g)
    (hStep : cfg.step M = some next)
    (position : Int) (hRaw : (cfg.tape position).rawValue = none) :
    (next.tape position).rawValue = none := by
  unfold VerifierConfiguration.step at hStep
  cases hProgram : M.verifierControlProgram cfg.control (cfg.tape cfg.head) with
  | none => simp [hProgram] at hStep
  | some result =>
      obtain ⟨nextControl, written, movement⟩ := result
      simp only [hProgram] at hStep
      have hNext := Option.some.inj hStep
      subst hNext
      by_cases hPosition : position = cfg.head
      · have hW :=
          NTM.verifierControlProgram_rawNone M cfg.control (cfg.tape cfg.head)
            (by rw [← hPosition]; exact hRaw) nextControl written movement
            hProgram
        simp [hPosition, hW]
      · simpa [hPosition] using hRaw

/-- A bounded run keeps every blank raw cell blank. -/
theorem VerifierConfiguration.rawNone_of_run_eq
    (M : NTM q g) (steps : Nat) (cfg final : VerifierConfiguration q g)
    (hRun : VerifierConfiguration.run M steps cfg = final)
    (position : Int) (hRaw : (cfg.tape position).rawValue = none) :
    (final.tape position).rawValue = none := by
  subst hRun
  induction steps generalizing cfg with
  | zero => simpa [VerifierConfiguration.run] using hRaw
  | succ n ih =>
      cases hStep : cfg.step M with
      | none => simpa [VerifierConfiguration.run, hStep] using hRaw
      | some next =>
          simp only [VerifierConfiguration.run, hStep]
          exact ih next
            (VerifierConfiguration.step_preserves_rawNone M cfg next hStep
              position hRaw)

/-- The initial tape is blank beyond the end of its input. -/
theorem VerifierConfiguration.initial_rawValue_none_of_ge
    (M : NTM q g) (input : Input) (position : Int)
    (hPosition : (input.length : Int) ≤ position) :
    ((VerifierConfiguration.initial M input).tape position).rawValue =
      none := by
  have h0 : 0 ≤ position := by omega
  have hNone : input[position.toNat]? = none :=
    List.getElem?_eq_none (by omega)
  simp [VerifierConfiguration.initial, h0, hNone,
    VerifierTapeSymbol.rawValue]

/--
A decoded stop symbol at a terminal simulated state sends the verifier back to
the witness cursor with a cleared block accumulator, leaving the tape alone.
-/
theorem VerifierConfiguration.step_checkCertificateAction_stop
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .checkCertificateAction)
    (hDecoded :
      decodeNTMActionBitBlock q g cfg.control.bufferedBlock = some none)
    (hTerminal :
      cfg.control.simulatedState = M.acceptingState ∨
        cfg.control.simulatedState = M.rejectingState ∨
        M.transition cfg.control.simulatedState
          ((cfg.tape cfg.head).workValue M) = []) :
    ∃ next,
      cfg.step M = some next ∧
      next.control =
        { cfg.control.resetBlock with phase := .returnToWitnessCursor } ∧
      next.head = cfg.head ∧
      (∀ position, next.tape position = cfg.tape position) := by
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some ({ cfg.control.resetBlock with phase := .returnToWitnessCursor },
          cfg.tape cfg.head, .stay) := by
    rcases hTerminal with h | h | h <;>
      simp [NTM.verifierControlProgram, hPhase, hDecoded, h]
  have hSame :
      (fun position => if position = cfg.head then cfg.tape cfg.head
        else cfg.tape position) = cfg.tape := by
    funext position
    by_cases h : position = cfg.head <;> simp [h]
  refine ⟨{ control :=
              { cfg.control.resetBlock with phase := .returnToWitnessCursor },
            head := cfg.head,
            tape := cfg.tape }, ?_, rfl, rfl, fun _ => rfl⟩
  unfold VerifierConfiguration.step
  rw [hProgram]
  simp only [moveHead, hSame]

/--
At the end of the witness, with an empty block accumulator and an accepting
simulated state, the verifier enters its accepting control state.
-/
theorem VerifierConfiguration.step_readCertificateBlock_accept
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hRaw : (cfg.tape cfg.head).rawValue = none)
    (hOffset : cfg.control.blockOffset.val = 0)
    (hState : cfg.control.simulatedState = M.acceptingState) :
    ∃ next,
      cfg.step M = some next ∧
      next.control = VerifierControlState.accepting M := by
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (VerifierControlState.accepting M, cfg.tape cfg.head, .stay) := by
    simp [NTM.verifierControlProgram, hPhase, hRaw, hOffset, hState]
  have hSame :
      (fun position => if position = cfg.head then cfg.tape cfg.head
        else cfg.tape position) = cfg.tape := by
    funext position
    by_cases h : position = cfg.head <;> simp [h]
  refine ⟨{ control := VerifierControlState.accepting M,
            head := cfg.head,
            tape := cfg.tape }, ?_, rfl⟩
  unfold VerifierConfiguration.step
  rw [hProgram]
  simp only [moveHead, hSame]

/--
For the empty path certificate, whose only block is the stop symbol, the
structured verifier accepts the canonical encoded input whenever the initial
simulated state is accepting.
-/
theorem VerifierConfiguration.run_encodedInputWitness_acceptsStopOnly
    (M : NTM q g) (input : Input)
    (hAccepting : (M.initialConfig input).state = M.acceptingState) :
    ∃ (steps : Nat) (final : VerifierConfiguration q g),
      VerifierConfiguration.run M steps
        (VerifierConfiguration.initial M
          (encodeInputWitness input
            (M.flattenBitPathCertificate
              (M.encodePathCertificate
                [(none : Option (NTMAction q g))])))) = final ∧
      final.control = VerifierControlState.accepting M := by
  obtain ⟨_, _, _, _, _, _, readEnd, checked,
      hInitialRun, hSetStep, _, hReturnRun, _, _, hCopyRun, _, _, hEndStep,
      _, hScanRun, _, _, _, _, _, _,
      hReadRun, _, _, hReadHead, hRawEnd, _, _, _, _, _,
      _, _, hDecoded, hCheckRun, hPhase, hHead, hState, _, _, _,
      _, hBuffer, _, hCheckTape⟩ :=
    VerifierConfiguration.run_encodedInputWitness_decodesFirstPathCertificateStep
      M input none []
  have hHead' : checked.head = (input.length : Int) + 1 := by omega
  have hBlock :
      checked.control.bufferedBlock = readEnd.control.bufferedBlock := by
    unfold VerifierControlState.bufferedBlock
    rw [hBuffer]
  have hRunChecked :=
      (VerifierConfiguration.run_chain M
        (VerifierConfiguration.run_chain M
          (VerifierConfiguration.run_chain M
            (VerifierConfiguration.run_chain M
              (VerifierConfiguration.run_chain M
                (VerifierConfiguration.run_chain M
                  (VerifierConfiguration.run_chain M hInitialRun
                    (VerifierConfiguration.run_one_of_step M hSetStep))
                  hReturnRun)
                hCopyRun)
              (VerifierConfiguration.run_one_of_step M hEndStep))
            hScanRun)
          hReadRun)
        hCheckRun)
  obtain ⟨pending, hStep, hPendingControl, hPendingHead, hPendingTape⟩ :=
    VerifierConfiguration.step_checkCertificateAction_stop M checked hPhase
      (by rw [hBlock]; exact hDecoded)
      (Or.inl (hState.trans hAccepting))
  have hRawAtPending : ∀ position,
      (pending.tape position).hasMarker M .rawCursor =
        (readEnd.tape position).hasMarker M .rawCursor := by
    intro position
    rw [hPendingTape, hCheckTape]
  obtain ⟨distance, hDistance⟩ : ∃ distance : Nat,
      pending.head + (distance : Int) = readEnd.head :=
    ⟨(readEnd.head - pending.head).toNat, by omega⟩
  have hScan :=
    VerifierConfiguration.run_returnToWitnessCursor M distance pending
      (by rw [hPendingControl])
      (by rw [hDistance, hRawAtPending]; exact hRawEnd.1)
      (fun i hi => by
        cases h : (pending.tape (pending.head + (i : Int))).hasMarker M
            .rawCursor with
        | false => rfl
        | true =>
            rw [hRawAtPending] at h
            have hPosition := hRawEnd.2 _ h
            omega)
  obtain ⟨fin1, hFin1Run, hFin1Control, hFin1Head, hFin1Tape⟩ :
      ∃ fin1 : VerifierConfiguration q g,
        VerifierConfiguration.run M (distance + 1) pending = fin1 ∧
        fin1.control =
          { pending.control with phase := .readCertificateBlock } ∧
        fin1.head = pending.head + (distance : Int) ∧
        fin1.tape = pending.tape :=
    ⟨_, hScan, rfl, rfl, rfl⟩
  have hWitnessLength :
      (M.flattenBitPathCertificate
        (M.encodePathCertificate
          [(none : Option (NTMAction q g))])).length =
        NTMActionBitBlock.width q g := by
    rw [NTM.flattenBitPathCertificate_length,
      NTM.encodePathCertificate_length]
    simp
  have hInitialBlank :=
    VerifierConfiguration.initial_rawValue_none_of_ge M
      (encodeInputWitness input
        (M.flattenBitPathCertificate
          (M.encodePathCertificate [(none : Option (NTMAction q g))])))
      readEnd.head
      (by
        rw [encodeInputWitness_length, hWitnessLength, hReadHead])
  have hCheckedBlank :=
    VerifierConfiguration.rawNone_of_run_eq M _ _ checked hRunChecked
      readEnd.head hInitialBlank
  have hBlankAtEnd : (fin1.tape fin1.head).rawValue = none := by
    rw [hFin1Tape, hFin1Head, hDistance, hPendingTape]
    exact hCheckedBlank
  obtain ⟨final, hAcceptStep, hFinalControl⟩ :=
    VerifierConfiguration.step_readCertificateBlock_accept M fin1
      (by rw [hFin1Control])
      hBlankAtEnd
      (by rw [hFin1Control, hPendingControl]; simp)
      (by
        rw [hFin1Control, hPendingControl]
        exact hState.trans hAccepting)
  exact ⟨_, final,
    VerifierConfiguration.run_chain M
      (VerifierConfiguration.run_chain M
        (VerifierConfiguration.run_chain M hRunChecked
          (VerifierConfiguration.run_one_of_step M hStep))
        hFin1Run)
      (VerifierConfiguration.run_one_of_step M hAcceptStep),
    hFinalControl⟩

/-- A structured step rewrites only the cell under the head. -/
theorem VerifierConfiguration.step_tape_of_ne_head
    (M : NTM q g) (cfg next : VerifierConfiguration q g)
    (hStep : cfg.step M = some next)
    (position : Int) (hPosition : position ≠ cfg.head) :
    next.tape position = cfg.tape position := by
  unfold VerifierConfiguration.step at hStep
  cases hProgram : M.verifierControlProgram cfg.control (cfg.tape cfg.head) with
  | none => simp [hProgram] at hStep
  | some result =>
      obtain ⟨nextControl, written, movement⟩ := result
      simp only [hProgram] at hStep
      have hNext := Option.some.inj hStep
      subst hNext
      simp [hPosition]

/--
Reading one canonical action block at an arbitrary witness position. From a
`readCertificateBlock` configuration with an empty accumulator and the raw
cursor on the first bit of the flattened block, the bounded run of
`2 * width` steps stores exactly that block in the finite control and enters
`seekOrigin` with the raw cursor on the cell just after the block. Simulated
state, side bit, every non-raw marker, every raw value and every work value are
preserved.
-/
theorem VerifierConfiguration.run_readActionBlock
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (block : NTMActionBitBlock q g)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hHead : cfg.head = start)
    (hRawCursor : cfg.uniqueMarkerAt M .rawCursor start)
    (hOffset : cfg.control.blockOffset.val = 0)
    (hRawBits : ∀ i, i < NTMActionBitBlock.width q g →
      (cfg.tape (start + (i : Int))).rawValue =
        (flattenNTMActionBitBlock q g block)[i]?) :
    ∃ final,
      VerifierConfiguration.run M (2 * NTMActionBitBlock.width q g) cfg =
        final ∧
      final.control.phase = .seekOrigin ∧
      final.control.bufferedBlock = block ∧
      final.head = start + ((NTMActionBitBlock.width q g : Nat) : Int) ∧
      final.uniqueMarkerAt M .rawCursor
        (start + ((NTMActionBitBlock.width q g : Nat) : Int)) ∧
      final.control.simulatedState = cfg.control.simulatedState ∧
      final.control.workHeadNegative = cfg.control.workHeadNegative ∧
      (∀ marker, marker ≠ .rawCursor → ∀ position,
        (final.tape position).hasMarker M marker =
          (cfg.tape position).hasMarker M marker) ∧
      (∀ position,
        (final.tape position).rawValue = (cfg.tape position).rawValue) ∧
      (∀ position,
        (final.tape position).workValue M =
          (cfg.tape position).workValue M) ∧
      (∀ i, i < 2 * NTMActionBitBlock.width q g →
        ∃ next,
          (VerifierConfiguration.run M i cfg).step M = some next) := by
  have hWidth := NTMActionBitBlock.width_ge_nine M
  have hBitsLength :
      (flattenNTMActionBitBlock q g block).length =
        NTMActionBitBlock.width q g :=
    flattenNTMActionBitBlock_length q g block
  obtain ⟨consumedControl, hConsume⟩ :=
    VerifierControlState.consumeBlockBits_succeeds cfg.control
      (flattenNTMActionBitBlock q g block) (by omega)
  obtain ⟨final, hRun, hOffsetEnd, hBufferEnd, hSimEnd, hNegEnd, hHeadEnd,
      hCursorEnd, hPhaseEnd, hMarkers, hRawTrack, hWorkTrack, hSteps⟩ :=
    VerifierConfiguration.run_readCertificateBlock_bits M cfg start
      (flattenNTMActionBitBlock q g block) hPhase hHead hRawCursor
      (fun i hi => hRawBits i (by omega)) consumedControl hConsume
  have hConsumedOffset :
      consumedControl.blockOffset.val = NTMActionBitBlock.width q g := by
    have h := VerifierControlState.consumeBlockBits_offset
      cfg.control consumedControl _ hConsume
    omega
  have hNonempty :
      (flattenNTMActionBitBlock q g block).isEmpty = false := by
    have hPos : 0 < (flattenNTMActionBitBlock q g block).length := by omega
    cases hBits : flattenNTMActionBitBlock q g block with
    | nil => simp [hBits] at hPos
    | cons b t => rfl
  have hPhaseSeek : final.control.phase = .seekOrigin := by
    rw [hPhaseEnd]
    simp [hNonempty, hConsumedOffset]
  have hBuffer :
      ∀ i, ∀ hIndex : i < NTMActionBitBlock.width q g,
        (flattenNTMActionBitBlock q g block)[i]? =
          some (final.control.blockBuffer ⟨i, hIndex⟩) := by
    intro i hIndex
    have hStored := VerifierControlState.consumeBlockBits_stores
      cfg.control consumedControl (flattenNTMActionBitBlock q g block)
      hConsume i (by omega)
    have hAt :
        consumedControl.blockBuffer ⟨i, hIndex⟩ =
          (flattenNTMActionBitBlock q g block)[i]? := by
      simpa [hOffset] using hStored
    rw [hBufferEnd]
    simpa using hAt.symm
  have hBlock : final.control.bufferedBlock = block :=
    VerifierControlState.bufferedBlock_eq_of_flatten
      final.control block hBuffer
  have hPosition :
      start + ((NTMActionBitBlock.width q g : Nat) : Int) =
        start + ((flattenNTMActionBitBlock q g block).length : Int) := by
    rw [hBitsLength]
  have hFields :=
    VerifierControlState.consumeBlockBits_preserves_control_fields
      cfg.control consumedControl (flattenNTMActionBitBlock q g block) hConsume
  refine ⟨final, ?_, hPhaseSeek, hBlock, ?_, ?_, ?_, ?_, hMarkers,
    hRawTrack, hWorkTrack, ?_⟩
  · have h := hRun
    rw [hBitsLength] at h
    exact h
  · rw [hHeadEnd, hBitsLength]
  · rw [hPosition]
    exact hCursorEnd
  · exact hSimEnd.trans hFields.2.1
  · exact hNegEnd.trans hFields.2.2
  · intro i hi
    exact hSteps i (by omega)

/-- Moving a shifted head position is the shift of the moved head. -/
theorem moveHead_add (a b : Int) (mv : Move) :
    moveHead (a + b) mv = a + moveHead b mv := by
  cases mv <;> simp only [moveHead] <;> omega

/--
Arithmetic of the work-head side bit. The bit is reset at the origin, set by a
left move away from the origin, and otherwise keeps the sign of the head.
-/
theorem replay_signBit (h : Int) (mv : Move) (isOriginC isOriginP : Bool)
    (hC : isOriginC = true ↔ h = 0)
    (hP : isOriginP = true ↔ moveHead h mv = 0) :
    (if isOriginP = true then false
      else if isOriginC = true then decide (mv = .left)
      else decide (h < 0)) = decide (moveHead h mv < 0) := by
  by_cases hPo : isOriginP = true
  · have h0 := hP.mp hPo
    rw [if_pos hPo]
    have hNot : ¬ moveHead h mv < 0 := by omega
    exact (decide_eq_false hNot).symm
  · have hP0 : ¬ moveHead h mv = 0 := fun e => hPo (hP.mpr e)
    rw [if_neg hPo]
    by_cases hCo : isOriginC = true
    · have hh := hC.mp hCo
      rw [if_pos hCo]
      by_cases hl : mv = .left
      · subst hl
        have hNeg : moveHead h .left < 0 := by
          simp only [moveHead]
          omega
        rw [decide_eq_true (rfl : Move.left = Move.left), decide_eq_true hNeg]
      · have hNot : ¬ moveHead h mv < 0 := by
          cases mv with
          | left => exact absurd rfl hl
          | stay =>
              simp only [moveHead]
              omega
          | right =>
              simp only [moveHead]
              omega
        rw [decide_eq_false hl, decide_eq_false hNot]
    · have hh0 : ¬ h = 0 := fun e => hCo (hC.mpr e)
      rw [if_neg hCo]
      have key : h < 0 ↔ moveHead h mv < 0 := by
        cases mv <;> simp only [moveHead] at hP0 ⊢ <;> omega
      by_cases hneg : h < 0
      · rw [decide_eq_true hneg, decide_eq_true (key.mp hneg)]
      · rw [decide_eq_false hneg,
          decide_eq_false (fun e => hneg (key.mpr e))]

/-- A unique marker is carried by a cell exactly at its position. -/
theorem VerifierConfiguration.hasMarker_iff_of_unique
    (M : NTM q g) {cfg : VerifierConfiguration q g}
    {marker : VerifierMarker} {p : Int}
    (h : cfg.uniqueMarkerAt M marker p) (position : Int) :
    ((cfg.tape position).toCell M).hasMarker marker = true ↔
      position = p := by
  constructor
  · intro hMarker
    exact h.2 position hMarker
  · intro hEq
    rw [hEq]
    exact h.1

/--
One valid action block of the certificate, replayed at an arbitrary stage of
the simulation. The structured configuration is at `readCertificateBlock` with
the raw cursor on the first bit of the block; the origin is at `o`, the
work-head marker simulates the NTM head `c.head` at `o + c.head`, and the work
track agrees with `c.tape`. The bounded run reads the block, applies the
action to the work track and moves the work head, restores the marker, and
returns to `readCertificateBlock` with the raw cursor on the next block. The
invariant is re-established for `applyAction c action.1 action.2.1 action.2.2`.
-/
theorem VerifierConfiguration.run_replayActionBlock
    (M : NTM q g) (c : Configuration q g) (cfg : VerifierConfiguration q g)
    (o start : Int) (action : NTMAction q g)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hSim : cfg.control.simulatedState = c.state)
    (hOffset : cfg.control.blockOffset.val = 0)
    (hNeg : cfg.control.workHeadNegative = decide (c.head < 0))
    (hHead : cfg.head = start)
    (hRawCursor : cfg.uniqueMarkerAt M .rawCursor start)
    (hOrigin : cfg.uniqueMarkerAt M .origin o)
    (hWorkHead : cfg.uniqueMarkerAt M .workHead (o + c.head))
    (hTrack : ∀ k : Int, (cfg.tape (o + k)).workValue M = c.tape k)
    (hOStart : o ≤ start)
    (hHeadLe : o + c.head ≤ start)
    (hNotAccepting : c.state ≠ M.acceptingState)
    (hNotRejecting : c.state ≠ M.rejectingState)
    (hMember : action ∈ M.transition c.state (c.tape c.head))
    (hRawBits : ∀ i, i < NTMActionBitBlock.width q g →
      (cfg.tape (start + (i : Int))).rawValue =
        (flattenNTMActionBitBlock q g
          (encodeNTMActionBitBlock q g (some action)))[i]?) :
    ∃ (D W Rd : Nat) (final : VerifierConfiguration q g),
      (D : Int) = start + ((NTMActionBitBlock.width q g : Nat) : Int) - o ∧
      W = c.head.natAbs ∧
      (Rd : Int) = start + ((NTMActionBitBlock.width q g : Nat) : Int) -
        (o + moveHead c.head action.2.2) ∧
      VerifierConfiguration.run M
        (2 * NTMActionBitBlock.width q g + ((D + 1) + (W + 1)) + 1 + 1 +
          (Rd + 1)) cfg = final ∧
      final.control.phase = .readCertificateBlock ∧
      final.control.simulatedState = action.1 ∧
      final.control.blockOffset.val = 0 ∧
      final.control.workHeadNegative =
        decide (moveHead c.head action.2.2 < 0) ∧
      final.head = start + ((NTMActionBitBlock.width q g : Nat) : Int) ∧
      final.uniqueMarkerAt M .rawCursor
        (start + ((NTMActionBitBlock.width q g : Nat) : Int)) ∧
      final.uniqueMarkerAt M .origin o ∧
      final.uniqueMarkerAt M .workHead (o + moveHead c.head action.2.2) ∧
      (∀ k : Int, (final.tape (o + k)).workValue M =
        (applyAction c action.1 action.2.1 action.2.2).tape k) ∧
      o ≤ start + ((NTMActionBitBlock.width q g : Nat) : Int) ∧
      o + moveHead c.head action.2.2 ≤
        start + ((NTMActionBitBlock.width q g : Nat) : Int) ∧
      (∀ position, start + ((NTMActionBitBlock.width q g : Nat) : Int) ≤
          position →
        (final.tape position).rawValue = (cfg.tape position).rawValue) := by
  have hWidth := NTMActionBitBlock.width_ge_nine M
  have hMoveLe : moveHead c.head action.2.2 ≤ c.head + 1 := by
    cases action.2.2 <;> simp only [moveHead] <;> omega
  -- Read the action block into the finite control.
  obtain ⟨R, hRun1, hRPhase, hRBlock, hRHead, hRCursor, hRSim, hRNeg,
      hRMarkers, hRRaw, hRWork, _⟩ :=
    VerifierConfiguration.run_readActionBlock M cfg start
      (encodeNTMActionBitBlock q g (some action))
      hPhase hHead hRawCursor hOffset hRawBits
  have hROrigin : R.uniqueMarkerAt M .origin o :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := cfg) (after := R) .origin o
      (fun position => hRMarkers .origin (by decide) position) hOrigin
  have hRWorkHead : R.uniqueMarkerAt M .workHead (o + c.head) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := cfg) (after := R) .workHead (o + c.head)
      (fun position => hRMarkers .workHead (by decide) position) hWorkHead
  -- Scan back to the origin and out to the simulated work head.
  obtain ⟨D, hD⟩ : ∃ D : Nat,
      (D : Int) = start + ((NTMActionBitBlock.width q g : Nat) : Int) - o :=
    ⟨(start + ((NTMActionBitBlock.width q g : Nat) : Int) - o).toNat,
      by omega⟩
  obtain ⟨W, hW⟩ : ∃ W : Nat, W = c.head.natAbs := ⟨_, rfl⟩
  have hOriginPos :
      start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int) = o := by
    omega
  have hROriginAt :
      R.uniqueMarkerAt M .origin
        (start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int)) := by
    rw [hOriginPos]
    exact hROrigin
  have hSide :
      (R.control.workHeadNegative = true ∧
        o + c.head =
          start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int) -
            (W : Int)) ∨
      (R.control.workHeadNegative = false ∧
        o + c.head =
          start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int) +
            (W : Int)) := by
    rw [hRNeg, hNeg]
    by_cases hlt : c.head < 0
    · left
      refine ⟨by simp [hlt], ?_⟩
      omega
    · right
      refine ⟨by simp [hlt], ?_⟩
      omega
  obtain ⟨C, hRun2, hCPhase, hCHead, hCOriginRaw, hCWorkHead, hCSim,
      hCBuffer, hCNeg, hCTape⟩ :=
    VerifierConfiguration.run_seekOriginAndWorkHead_reaches_checkCertificateAction
      M R (start + ((NTMActionBitBlock.width q g : Nat) : Int)) D W
      (o + c.head) hRPhase hRHead hROriginAt hRWorkHead hSide
  have hCOrigin : C.uniqueMarkerAt M .origin o := by
    rw [hOriginPos] at hCOriginRaw
    exact hCOriginRaw
  -- Apply the decoded action at the simulated work head.
  have hCBlockEq : C.control.bufferedBlock = R.control.bufferedBlock := by
    unfold VerifierControlState.bufferedBlock
    rw [hCBuffer]
  have hDecoded :
      decodeNTMActionBitBlock q g C.control.bufferedBlock =
        some (some action) := by
    rw [hCBlockEq, hRBlock]
    exact decodeNTMActionBitBlock_encode q g (some action)
  have hWorkAtC : (C.tape C.head).workValue M = c.tape c.head := by
    rw [hCHead, hCTape, hRWork, hTrack]
  obtain ⟨P, hStep1, hP1Phase, hP1State, hP1Offset, hP1Buffer, hP1Head,
      hP1Neg, hPAbsent, hPKeep, hPWritten⟩ :=
    VerifierConfiguration.step_checkCertificateAction_clearWorkHead
      M C action hCPhase hDecoded
      (by rw [hCSim, hRSim, hSim]; exact hNotAccepting)
      (by rw [hCSim, hRSim, hSim]; exact hNotRejecting)
      (by rw [hCSim, hRSim, hSim, hWorkAtC]; exact hMember)
      (by rw [hCHead]; exact hCWorkHead.1)
      (fun position hMarker => by
        rw [hCHead]; exact hCWorkHead.2 position hMarker)
  obtain ⟨A, hStep2, hAHead, hAPhase, hANeg, hAUnique, hAKeep, hASim,
      hAWork, hAOffset, hABuffer⟩ :=
    VerifierConfiguration.step_advanceWorkHead_restoreWorkHead
      M P hP1Phase hPAbsent
  have hPHeadEq : P.head = o + moveHead c.head action.2.2 := by
    rw [hP1Head, hCHead, moveHead_add]
  have hMove : A.head = o + moveHead c.head action.2.2 := by
    rw [hAHead, hPHeadEq]
  -- Marker bookkeeping through the two steps.
  have hPOrigin : P.uniqueMarkerAt M .origin o :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := C) (after := P) .origin o
      (fun position => hPKeep .origin (by decide) position) hCOrigin
  have hAOrigin : A.uniqueMarkerAt M .origin o :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := P) (after := A) .origin o
      (fun position => hAKeep .origin (by decide) position) hPOrigin
  have hCRaw :
      C.uniqueMarkerAt M .rawCursor
        (start + ((NTMActionBitBlock.width q g : Nat) : Int)) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := R) (after := C) .rawCursor
      (start + ((NTMActionBitBlock.width q g : Nat) : Int)) hCTape hRCursor
  have hPRaw :
      P.uniqueMarkerAt M .rawCursor
        (start + ((NTMActionBitBlock.width q g : Nat) : Int)) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := C) (after := P) .rawCursor
      (start + ((NTMActionBitBlock.width q g : Nat) : Int))
      (fun position => hPKeep .rawCursor (by decide) position) hCRaw
  have hARaw :
      A.uniqueMarkerAt M .rawCursor
        (start + ((NTMActionBitBlock.width q g : Nat) : Int)) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := P) (after := A) .rawCursor
      (start + ((NTMActionBitBlock.width q g : Nat) : Int))
      (fun position => hAKeep .rawCursor (by decide) position) hPRaw
  have hAWorkHead :
      A.uniqueMarkerAt M .workHead (o + moveHead c.head action.2.2) := by
    rw [← hPHeadEq]
    exact hAUnique
  -- Return to the witness cursor.
  obtain ⟨Rd, hRd⟩ : ∃ Rd : Nat,
      (Rd : Int) = start + ((NTMActionBitBlock.width q g : Nat) : Int) -
        (o + moveHead c.head action.2.2) :=
    ⟨(start + ((NTMActionBitBlock.width q g : Nat) : Int) -
        (o + moveHead c.head action.2.2)).toNat, by omega⟩
  have hAt :
      A.head + (Rd : Int) =
        start + ((NTMActionBitBlock.width q g : Nat) : Int) := by
    omega
  have hScan :=
    VerifierConfiguration.run_returnToWitnessCursor M Rd A hAPhase
      (by rw [hAt]; exact hARaw.1)
      (fun i hi => by
        cases h : (A.tape (A.head + (i : Int))).hasMarker M .rawCursor with
        | false => rfl
        | true =>
            have hPosition := hARaw.2 _ h
            omega)
  obtain ⟨F, hFRun, hFControl, hFHead, hFTape⟩ :
      ∃ F : VerifierConfiguration q g,
        VerifierConfiguration.run M (Rd + 1) A = F ∧
        F.control = { A.control with phase := .readCertificateBlock } ∧
        F.head = A.head + (Rd : Int) ∧
        F.tape = A.tape :=
    ⟨_, hScan, rfl, rfl, rfl⟩
  have hTapeEqF : ∀ cell, F.tape cell = A.tape cell := fun cell => by
    rw [hFTape]
  -- The side bit.
  have hC :
      ((C.tape C.head).toCell M).hasMarker .origin = true ↔ c.head = 0 := by
    rw [VerifierConfiguration.hasMarker_iff_of_unique M hCOrigin C.head,
      hCHead]
    omega
  have hP :
      ((P.tape P.head).toCell M).hasMarker .origin = true ↔
        moveHead c.head action.2.2 = 0 := by
    rw [VerifierConfiguration.hasMarker_iff_of_unique M hPOrigin P.head,
      hPHeadEq]
    omega
  have hNegFinal :
      F.control.workHeadNegative =
        decide (moveHead c.head action.2.2 < 0) := by
    rw [hFControl]
    show A.control.workHeadNegative = _
    rw [hANeg, hP1Neg, hCNeg, hRNeg, hNeg]
    exact replay_signBit c.head action.2.2 _ _ hC hP
  -- The work track.
  have hFWork :
      ∀ k : Int, (F.tape (o + k)).workValue M =
        (applyAction c action.1 action.2.1 action.2.2).tape k := by
    intro k
    rw [hFTape, hAWork]
    by_cases hk : k = c.head
    · subst hk
      have hWritten := hPWritten
      rw [hCHead] at hWritten
      rw [applyAction_writes_head]
      exact hWritten
    · have hne : o + k ≠ C.head := by
        rw [hCHead]
        omega
      rw [VerifierConfiguration.step_tape_of_ne_head M C P hStep1 (o + k) hne,
        hCTape, hRWork, hTrack k,
        applyAction_preserves_other_cells c action.1 action.2.1 action.2.2 k hk]
  -- Raw bits at and beyond the new cursor are untouched.
  have hFRaw :
      ∀ position,
        start + ((NTMActionBitBlock.width q g : Nat) : Int) ≤ position →
          (F.tape position).rawValue = (cfg.tape position).rawValue := by
    intro position hp
    have hne2 : position ≠ P.head := by
      rw [hPHeadEq]
      omega
    have hne1 : position ≠ C.head := by
      rw [hCHead]
      omega
    rw [hFTape,
      VerifierConfiguration.step_tape_of_ne_head M P A hStep2 position hne2,
      VerifierConfiguration.step_tape_of_ne_head M C P hStep1 position hne1,
      hCTape, hRRaw]
  refine ⟨D, W, Rd, F, hD, hW, hRd, ?_, ?_, ?_, ?_, hNegFinal, ?_, ?_, ?_,
    ?_, hFWork, ?_, ?_, hFRaw⟩
  · exact VerifierConfiguration.run_chain M
      (VerifierConfiguration.run_chain M
        (VerifierConfiguration.run_chain M
          (VerifierConfiguration.run_chain M hRun1 hRun2)
          (VerifierConfiguration.run_one_of_step M hStep1))
        (VerifierConfiguration.run_one_of_step M hStep2))
      hFRun
  · simp [hFControl]
  · rw [hFControl]
    exact hASim.trans hP1State
  · rw [hFControl]
    exact (congrArg Fin.val hAOffset).trans hP1Offset
  · rw [hFHead]
    exact hAt
  · exact VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := A) (after := F) .rawCursor
      (start + ((NTMActionBitBlock.width q g : Nat) : Int)) hTapeEqF hARaw
  · exact VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := A) (after := F) .origin o hTapeEqF hAOrigin
  · exact VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := A) (after := F) .workHead
      (o + moveHead c.head action.2.2) hTapeEqF hAWorkHead
  · omega
  · omega

/-- A valid transition symbol applies exactly that action. -/
theorem NTM.certificateStep_some_action_eq (M : NTM q g)
    (cfg : Configuration q g) (action : NTMAction q g)
    (next : Configuration q g)
    (hStep : M.certificateStep cfg (some action) = some next) :
    next = applyAction cfg action.1 action.2.1 action.2.2 := by
  obtain ⟨hMember, hNotAccepting, hNotRejecting⟩ :=
    M.certificateStep_some_action_valid cfg action next hStep
  have hTerminal :
      ¬ (cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState) := by
    intro h
    rcases h with h | h
    · exact hNotAccepting h
    · exact hNotRejecting h
  have hEq : applyAction cfg action.1 action.2.1 action.2.2 = next := by
    simpa [NTM.certificateStep, hTerminal, hMember] using hStep
  exact hEq.symm

/-- A valid stop symbol keeps the configuration, which is terminal or stuck. -/
theorem NTM.certificateStep_none_eq (M : NTM q g)
    (cfg next : Configuration q g)
    (hStep : M.certificateStep cfg none = some next) :
    next = cfg ∧
      (cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState ∨
        M.transition cfg.state (cfg.tape cfg.head) = []) := by
  by_cases hTerminal :
      cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState
  · have hEq : cfg = next := by
      simpa [NTM.certificateStep, hTerminal] using hStep
    subst next
    rcases hTerminal with h | h
    · exact ⟨rfl, Or.inl h⟩
    · exact ⟨rfl, Or.inr (Or.inl h)⟩
  · cases hChoices : M.transition cfg.state (cfg.tape cfg.head) with
    | nil =>
        have hEq : cfg = next := by
          simpa [NTM.certificateStep, hTerminal, hChoices] using hStep
        subst next
        exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    | cons first rest =>
        simp [NTM.certificateStep, hTerminal, hChoices] at hStep

/--
One stop block of the certificate, replayed at an arbitrary stage of the
simulation. The same invariant as for an action block is assumed, together
with the fact that the NTM configuration is terminal or stuck. The bounded run
reads the block, confirms the stop at the simulated work head, and returns to
`readCertificateBlock` with the raw cursor on the next block, leaving the
simulated configuration and the work track unchanged.
-/
theorem VerifierConfiguration.run_replayStopBlock
    (M : NTM q g) (c : Configuration q g) (cfg : VerifierConfiguration q g)
    (o start : Int)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hSim : cfg.control.simulatedState = c.state)
    (hOffset : cfg.control.blockOffset.val = 0)
    (hNeg : cfg.control.workHeadNegative = decide (c.head < 0))
    (hHead : cfg.head = start)
    (hRawCursor : cfg.uniqueMarkerAt M .rawCursor start)
    (hOrigin : cfg.uniqueMarkerAt M .origin o)
    (hWorkHead : cfg.uniqueMarkerAt M .workHead (o + c.head))
    (hTrack : ∀ k : Int, (cfg.tape (o + k)).workValue M = c.tape k)
    (hOStart : o ≤ start)
    (hHeadLe : o + c.head ≤ start)
    (hTerminal :
      c.state = M.acceptingState ∨ c.state = M.rejectingState ∨
        M.transition c.state (c.tape c.head) = [])
    (hRawBits : ∀ i, i < NTMActionBitBlock.width q g →
      (cfg.tape (start + (i : Int))).rawValue =
        (flattenNTMActionBitBlock q g
          (encodeNTMActionBitBlock q g none))[i]?) :
    ∃ (D W Rd : Nat) (final : VerifierConfiguration q g),
      (D : Int) = start + ((NTMActionBitBlock.width q g : Nat) : Int) - o ∧
      W = c.head.natAbs ∧
      (Rd : Int) = start + ((NTMActionBitBlock.width q g : Nat) : Int) -
        (o + c.head) ∧
      VerifierConfiguration.run M
        (2 * NTMActionBitBlock.width q g + ((D + 1) + (W + 1)) + 1 +
          (Rd + 1)) cfg = final ∧
      final.control.phase = .readCertificateBlock ∧
      final.control.simulatedState = c.state ∧
      final.control.blockOffset.val = 0 ∧
      final.control.workHeadNegative = decide (c.head < 0) ∧
      final.head = start + ((NTMActionBitBlock.width q g : Nat) : Int) ∧
      final.uniqueMarkerAt M .rawCursor
        (start + ((NTMActionBitBlock.width q g : Nat) : Int)) ∧
      final.uniqueMarkerAt M .origin o ∧
      final.uniqueMarkerAt M .workHead (o + c.head) ∧
      (∀ k : Int, (final.tape (o + k)).workValue M = c.tape k) ∧
      o ≤ start + ((NTMActionBitBlock.width q g : Nat) : Int) ∧
      o + c.head ≤ start + ((NTMActionBitBlock.width q g : Nat) : Int) ∧
      (∀ position, start + ((NTMActionBitBlock.width q g : Nat) : Int) ≤
          position →
        (final.tape position).rawValue = (cfg.tape position).rawValue) := by
  have hWidth := NTMActionBitBlock.width_ge_nine M
  -- Read the stop block into the finite control.
  obtain ⟨R, hRun1, hRPhase, hRBlock, hRHead, hRCursor, hRSim, hRNeg,
      hRMarkers, hRRaw, hRWork, _⟩ :=
    VerifierConfiguration.run_readActionBlock M cfg start
      (encodeNTMActionBitBlock q g none)
      hPhase hHead hRawCursor hOffset hRawBits
  have hROrigin : R.uniqueMarkerAt M .origin o :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := cfg) (after := R) .origin o
      (fun position => hRMarkers .origin (by decide) position) hOrigin
  have hRWorkHead : R.uniqueMarkerAt M .workHead (o + c.head) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := cfg) (after := R) .workHead (o + c.head)
      (fun position => hRMarkers .workHead (by decide) position) hWorkHead
  -- Scan back to the origin and out to the simulated work head.
  obtain ⟨D, hD⟩ : ∃ D : Nat,
      (D : Int) = start + ((NTMActionBitBlock.width q g : Nat) : Int) - o :=
    ⟨(start + ((NTMActionBitBlock.width q g : Nat) : Int) - o).toNat,
      by omega⟩
  obtain ⟨W, hW⟩ : ∃ W : Nat, W = c.head.natAbs := ⟨_, rfl⟩
  have hOriginPos :
      start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int) = o := by
    omega
  have hROriginAt :
      R.uniqueMarkerAt M .origin
        (start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int)) := by
    rw [hOriginPos]
    exact hROrigin
  have hSide :
      (R.control.workHeadNegative = true ∧
        o + c.head =
          start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int) -
            (W : Int)) ∨
      (R.control.workHeadNegative = false ∧
        o + c.head =
          start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int) +
            (W : Int)) := by
    rw [hRNeg, hNeg]
    by_cases hlt : c.head < 0
    · left
      refine ⟨by simp [hlt], ?_⟩
      omega
    · right
      refine ⟨by simp [hlt], ?_⟩
      omega
  obtain ⟨C, hRun2, hCPhase, hCHead, hCOriginRaw, hCWorkHead, hCSim,
      hCBuffer, hCNeg, hCTape⟩ :=
    VerifierConfiguration.run_seekOriginAndWorkHead_reaches_checkCertificateAction
      M R (start + ((NTMActionBitBlock.width q g : Nat) : Int)) D W
      (o + c.head) hRPhase hRHead hROriginAt hRWorkHead hSide
  have hCOrigin : C.uniqueMarkerAt M .origin o := by
    rw [hOriginPos] at hCOriginRaw
    exact hCOriginRaw
  have hCRaw :
      C.uniqueMarkerAt M .rawCursor
        (start + ((NTMActionBitBlock.width q g : Nat) : Int)) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := R) (after := C) .rawCursor
      (start + ((NTMActionBitBlock.width q g : Nat) : Int)) hCTape hRCursor
  -- Confirm the stop symbol at the simulated work head.
  have hCBlockEq : C.control.bufferedBlock = R.control.bufferedBlock := by
    unfold VerifierControlState.bufferedBlock
    rw [hCBuffer]
  have hDecoded :
      decodeNTMActionBitBlock q g C.control.bufferedBlock = some none := by
    rw [hCBlockEq, hRBlock]
    exact decodeNTMActionBitBlock_encode q g none
  have hWorkAtC : (C.tape C.head).workValue M = c.tape c.head := by
    rw [hCHead, hCTape, hRWork, hTrack]
  obtain ⟨S, hStepS, hSControl, hSHead, hSTape⟩ :=
    VerifierConfiguration.step_checkCertificateAction_stop M C hCPhase
      hDecoded
      (by rw [hCSim, hRSim, hSim, hWorkAtC]; exact hTerminal)
  have hSPhase : S.control.phase = .returnToWitnessCursor := by
    simp [hSControl]
  -- Return to the witness cursor.
  obtain ⟨Rd, hRd⟩ : ∃ Rd : Nat,
      (Rd : Int) = start + ((NTMActionBitBlock.width q g : Nat) : Int) -
        (o + c.head) :=
    ⟨(start + ((NTMActionBitBlock.width q g : Nat) : Int) -
        (o + c.head)).toNat, by omega⟩
  have hAt :
      S.head + (Rd : Int) =
        start + ((NTMActionBitBlock.width q g : Nat) : Int) := by
    omega
  have hScan :=
    VerifierConfiguration.run_returnToWitnessCursor M Rd S hSPhase
      (by rw [hAt, hSTape]; exact hCRaw.1)
      (fun i hi => by
        cases h : (S.tape (S.head + (i : Int))).hasMarker M .rawCursor with
        | false => rfl
        | true =>
            rw [hSTape] at h
            have hPosition := hCRaw.2 _ h
            omega)
  obtain ⟨F, hFRun, hFControl, hFHead, hFTape⟩ :
      ∃ F : VerifierConfiguration q g,
        VerifierConfiguration.run M (Rd + 1) S = F ∧
        F.control = { S.control with phase := .readCertificateBlock } ∧
        F.head = S.head + (Rd : Int) ∧
        F.tape = S.tape :=
    ⟨_, hScan, rfl, rfl, rfl⟩
  have hFC : ∀ cell, F.tape cell = C.tape cell := fun cell => by
    rw [hFTape, hSTape]
  refine ⟨D, W, Rd, F, hD, hW, hRd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact VerifierConfiguration.run_chain M
      (VerifierConfiguration.run_chain M
        (VerifierConfiguration.run_chain M hRun1 hRun2)
        (VerifierConfiguration.run_one_of_step M hStepS))
      hFRun
  · simp [hFControl]
  · rw [hFControl, hSControl]
    exact (hCSim.trans hRSim).trans hSim
  · rw [hFControl, hSControl]
    exact VerifierControlState.resetBlock_offset C.control
  · rw [hFControl, hSControl]
    exact (hCNeg.trans hRNeg).trans hNeg
  · rw [hFHead]
    exact hAt
  · exact VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := C) (after := F) .rawCursor
      (start + ((NTMActionBitBlock.width q g : Nat) : Int)) hFC hCRaw
  · exact VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := C) (after := F) .origin o hFC hCOrigin
  · exact VerifierConfiguration.uniqueMarkerAt_preserved_by_tapeEquality
      (M := M) (before := C) (after := F) .workHead (o + c.head) hFC
      hCWorkHead
  · intro k
    rw [hFC, hCTape, hRWork, hTrack k]
  · omega
  · omega
  · intro position hp
    rw [hFC, hCTape, hRRaw]

/--
The raw cells from `start` carry the flattened certificate `choice :: rest`.
Then the first block occupies the first `width` cells and the cells from
`start + width` carry the flattened remainder.
-/
theorem VerifierConfiguration.replay_rawBits_split
    (M : NTM q g) (cfg : VerifierConfiguration q g) (start : Int)
    (choice : Option (NTMAction q g)) (rest : NTMPathCertificate q g)
    (hRaw : ∀ j : Nat, (cfg.tape (start + (j : Int))).rawValue =
      (M.flattenBitPathCertificate
        (M.encodePathCertificate (choice :: rest)))[j]?) :
    (∀ i, i < NTMActionBitBlock.width q g →
      (cfg.tape (start + (i : Int))).rawValue =
        (flattenNTMActionBitBlock q g
          (encodeNTMActionBitBlock q g choice))[i]?) ∧
    (∀ j : Nat,
      (cfg.tape (start + ((NTMActionBitBlock.width q g : Nat) : Int) +
        (j : Int))).rawValue =
          (M.flattenBitPathCertificate (M.encodePathCertificate rest))[j]?) := by
  have hLen := flattenNTMActionBitBlock_length q g
    (encodeNTMActionBitBlock q g choice)
  constructor
  · intro i hi
    have h := hRaw i
    simp only [NTM.encodePathCertificate, NTM.flattenBitPathCertificate] at h
    rw [list_getElem?_append_left_of_lt
      (flattenNTMActionBitBlock q g (encodeNTMActionBitBlock q g choice))
      (M.flattenBitPathCertificate (M.encodePathCertificate rest)) i
      (by omega)] at h
    exact h
  · intro j
    have h := hRaw (NTMActionBitBlock.width q g + j)
    simp only [NTM.encodePathCertificate, NTM.flattenBitPathCertificate] at h
    rw [list_getElem?_append_right_of_ge
      (flattenNTMActionBitBlock q g (encodeNTMActionBitBlock q g choice))
      (M.flattenBitPathCertificate (M.encodePathCertificate rest))
      (NTMActionBitBlock.width q g + j) (by omega)] at h
    have hIndex :
        NTMActionBitBlock.width q g + j -
          (flattenNTMActionBitBlock q g
            (encodeNTMActionBitBlock q g choice)).length = j := by
      omega
    have hPosition :
        start + ((NTMActionBitBlock.width q g + j : Nat) : Int) =
          start + ((NTMActionBitBlock.width q g : Nat) : Int) + (j : Int) := by
      omega
    rw [hIndex, hPosition] at h
    exact h

/--
Completeness of the structured replay. If the deterministic replay of a
certificate from `c` ends in an accepting NTM configuration, and the
structured verifier is at `readCertificateBlock` with the replay invariant for
`c` and the certificate written on the raw track from the raw cursor, then a
bounded run reaches the accepting control state.
-/
theorem VerifierConfiguration.run_replayCertificate_accepts
    (M : NTM q g) (o : Int) (rest : NTMPathCertificate q g) :
    ∀ (c : Configuration q g) (cfg : VerifierConfiguration q g)
      (start : Int) (cfinal : Configuration q g),
      cfg.control.phase = .readCertificateBlock →
      cfg.control.simulatedState = c.state →
      cfg.control.blockOffset.val = 0 →
      cfg.control.workHeadNegative = decide (c.head < 0) →
      cfg.head = start →
      cfg.uniqueMarkerAt M .rawCursor start →
      cfg.uniqueMarkerAt M .origin o →
      cfg.uniqueMarkerAt M .workHead (o + c.head) →
      (∀ k : Int, (cfg.tape (o + k)).workValue M = c.tape k) →
      o ≤ start →
      o + c.head ≤ start →
      (∀ j : Nat, (cfg.tape (start + (j : Int))).rawValue =
        (M.flattenBitPathCertificate (M.encodePathCertificate rest))[j]?) →
      M.replayPathCertificate c rest = some cfinal →
      cfinal.state = M.acceptingState →
      ∃ (steps : Nat) (final : VerifierConfiguration q g),
        VerifierConfiguration.run M steps cfg = final ∧
        final.control = VerifierControlState.accepting M := by
  induction rest with
  | nil =>
      intro c cfg start cfinal hPhase hSim hOffset hNeg hHead hRawCursor
        hOrigin hWorkHead hTrack hOStart hHeadLe hRaw hReplay hAccepting
      have hEq : c = cfinal := by
        simpa [NTM.replayPathCertificate] using hReplay
      have hState : c.state = M.acceptingState := by
        rw [hEq]
        exact hAccepting
      have hRawNone : (cfg.tape cfg.head).rawValue = none := by
        rw [hHead]
        have h := hRaw 0
        simpa [NTM.flattenBitPathCertificate, NTM.encodePathCertificate]
          using h
      obtain ⟨next, hStep, hControl⟩ :=
        VerifierConfiguration.step_readCertificateBlock_accept M cfg hPhase
          hRawNone hOffset (by rw [hSim]; exact hState)
      exact ⟨1, next, VerifierConfiguration.run_one_of_step M hStep,
        hControl⟩
  | cons choice rest ih =>
      intro c cfg start cfinal hPhase hSim hOffset hNeg hHead hRawCursor
        hOrigin hWorkHead hTrack hOStart hHeadLe hRaw hReplay hAccepting
      cases choice with
      | none =>
          change
            (match M.certificateStep c none with
            | none => none
            | some next => M.replayPathCertificate next rest) = some cfinal
            at hReplay
          cases hStep : M.certificateStep c none with
          | none =>
              simp [hStep] at hReplay
          | some next =>
              have hTail : M.replayPathCertificate next rest = some cfinal := by
                simpa [hStep] using hReplay
              obtain ⟨hNextEq, hTerminal⟩ :=
                M.certificateStep_none_eq c next hStep
              rw [hNextEq] at hTail
              obtain ⟨hBlockBits, hRestBits⟩ :=
                VerifierConfiguration.replay_rawBits_split M cfg start none
                  rest hRaw
              obtain ⟨D, W, Rd, F, _, _, _, hRun, hFPhase, hFSim, hFOffset,
                  hFNeg, hFHead, hFCursor, hFOrigin, hFWorkHead, hFTrack,
                  hFOStart, hFHeadLe, hFRawKeep⟩ :=
                VerifierConfiguration.run_replayStopBlock M c cfg o start
                  hPhase hSim hOffset hNeg hHead hRawCursor hOrigin hWorkHead
                  hTrack hOStart hHeadLe hTerminal hBlockBits
              obtain ⟨steps, final, hRunRest, hControl⟩ :=
                ih c F (start + ((NTMActionBitBlock.width q g : Nat) : Int))
                  cfinal hFPhase hFSim hFOffset hFNeg hFHead hFCursor
                  hFOrigin hFWorkHead hFTrack hFOStart hFHeadLe
                  (fun j =>
                    (hFRawKeep
                      (start + ((NTMActionBitBlock.width q g : Nat) : Int) +
                        (j : Int)) (by omega)).trans (hRestBits j))
                  hTail hAccepting
              exact ⟨_, final,
                VerifierConfiguration.run_chain M hRun hRunRest, hControl⟩
      | some action =>
          change
            (match M.certificateStep c (some action) with
            | none => none
            | some next => M.replayPathCertificate next rest) = some cfinal
            at hReplay
          cases hStep : M.certificateStep c (some action) with
          | none =>
              simp [hStep] at hReplay
          | some next =>
              have hTail : M.replayPathCertificate next rest = some cfinal := by
                simpa [hStep] using hReplay
              obtain ⟨hMember, hNotAccepting, hNotRejecting⟩ :=
                M.certificateStep_some_action_valid c action next hStep
              have hNextEq :=
                M.certificateStep_some_action_eq c action next hStep
              rw [hNextEq] at hTail
              obtain ⟨hBlockBits, hRestBits⟩ :=
                VerifierConfiguration.replay_rawBits_split M cfg start
                  (some action) rest hRaw
              obtain ⟨D, W, Rd, F, _, _, _, hRun, hFPhase, hFSim, hFOffset,
                  hFNeg, hFHead, hFCursor, hFOrigin, hFWorkHead, hFTrack,
                  hFOStart, hFHeadLe, hFRawKeep⟩ :=
                VerifierConfiguration.run_replayActionBlock M c cfg o start
                  action hPhase hSim hOffset hNeg hHead hRawCursor hOrigin
                  hWorkHead hTrack hOStart hHeadLe hNotAccepting hNotRejecting
                  hMember hBlockBits
              obtain ⟨steps, final, hRunRest, hControl⟩ :=
                ih (applyAction c action.1 action.2.1 action.2.2) F
                  (start + ((NTMActionBitBlock.width q g : Nat) : Int))
                  cfinal hFPhase hFSim hFOffset hFNeg hFHead hFCursor
                  hFOrigin hFWorkHead hFTrack hFOStart hFHeadLe
                  (fun j =>
                    (hFRawKeep
                      (start + ((NTMActionBitBlock.width q g : Nat) : Int) +
                        (j : Int)) (by omega)).trans (hRestBits j))
                  hTail hAccepting
              exact ⟨_, final,
                VerifierConfiguration.run_chain M hRun hRunRest, hControl⟩

/-- The initial NTM tape is blank left of the input. -/
theorem NTM.initialConfig_tape_of_neg
    (M : NTM q g) (input : Input) (k : Int) (h : k < 0) :
    (M.initialConfig input).tape k = M.blankSymbol := by
  have h0 : ¬ (0 ≤ k) := by omega
  simp [NTM.initialConfig, initialConfigurationFrom, h0, NTM.blankSymbol]

/-- The initial NTM tape is blank at and beyond the end of the input. -/
theorem NTM.initialConfig_tape_of_ge
    (M : NTM q g) (input : Input) (k : Int)
    (h : (input.length : Int) ≤ k) :
    (M.initialConfig input).tape k = M.blankSymbol := by
  have h0 : 0 ≤ k := by omega
  have hNone : input[k.toNat]? = none :=
    List.getElem?_eq_none (by omega)
  simp [NTM.initialConfig, initialConfigurationFrom, h0, hNone,
    NTM.blankSymbol]

/-- Inside the input, the initial NTM tape holds the encoded input bit. -/
theorem NTM.initialConfig_tape_of_lt
    (M : NTM q g) (input : Input) (i : Nat) (bit : Bool)
    (hBit : input[i]? = some bit) :
    (M.initialConfig input).tape (i : Int) = M.encodeBit bit := by
  cases bit <;>
    simp [NTM.initialConfig, initialConfigurationFrom, hBit,
      NTM.encodeBit] <;> rfl

/--
Accept direction on the canonical input. If the deterministic replay of a
certificate from the initial NTM configuration ends in the accepting state,
the structured verifier started on `input ++ flattened certificate` reaches
the accepting control state.
-/
theorem VerifierConfiguration.run_encodedInputWitness_replay_accepts
    (M : NTM q g) (input witness : Input)
    (cert : NTMPathCertificate q g)
    (hWitness :
      witness = M.flattenBitPathCertificate (M.encodePathCertificate cert))
    (cfinal : Configuration q g)
    (hReplay : M.replayPathCertificate (M.initialConfig input) cert =
      some cfinal)
    (hAccepting : cfinal.state = M.acceptingState) :
    ∃ (steps : Nat) (final : VerifierConfiguration q g),
      VerifierConfiguration.run M steps
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = final ∧
      final.control = VerifierControlState.accepting M := by
  obtain ⟨reached, initialized, copied, afterCopy, next, final,
      hInitialRun, hSetStep, hReturnPhase, hReturnRun,
      hCopyPhase, hCopyHead, hPrefixCursorUnique, hPrefixEndUnique,
      hCopiedDataUnique,
      hAfterCopyRun, hAfterCopyPhase, hAfterCopyHead,
      hAfterPrefixCursorUnique, hAfterPrefixEndUnique, hAfterDataUnique,
      hAfterOriginUnique, hAfterWorkHeadUnique,
      hAfterRawCursorAbsent, hEndStep, hSeekPhase, hSeekHead, hNextTape,
      hScanRun, hFinalPhase, hFinalHead, hFinalRawCursorUnique,
      hFinalOriginUnique, hFinalWorkHeadUnique, hFinalDataGone,
      hFinalOriginPreserved, hFinalWorkHeadPreserved,
      hFinalRawPreserved, hFinalWorkPreserved, hFinalInitialWork,
      hFinalCopiedBits, hFinalPrefixBlank, hFinalSuffixBlank,
      hFinalWitnessRaw, hScanSteps, hFinalPristine⟩ :=
    VerifierConfiguration.run_encodedInputWitness_reaches_readCertificateBlock
      M input witness
  obtain ⟨n, hRunFinal⟩ :
      ∃ n, VerifierConfiguration.run M n
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = final :=
    ⟨_, VerifierConfiguration.run_chain M
      (VerifierConfiguration.run_chain M
        (VerifierConfiguration.run_chain M
          (VerifierConfiguration.run_chain M
            (VerifierConfiguration.run_chain M hInitialRun
              (VerifierConfiguration.run_one_of_step M hSetStep))
            hReturnRun)
          hAfterCopyRun)
        (VerifierConfiguration.run_one_of_step M hEndStep))
      hScanRun⟩
  rcases hFinalPristine with ⟨hSim, hOff, _, hNegFalse⟩
  have hc0 : (M.initialConfig input).head = 0 := by
    simp [NTM.initialConfig, initialConfigurationFrom]
  have hcState : (M.initialConfig input).state = M.initialState := by
    simp [NTM.initialConfig, initialConfigurationFrom]
  have hTrack :
      ∀ k : Int,
        (final.tape (((input.length : Int) + 1) + k)).workValue M =
          (M.initialConfig input).tape k := by
    intro k
    by_cases hNeg : k < 0
    · rw [NTM.initialConfig_tape_of_neg M input k hNeg]
      exact hFinalPrefixBlank _ (by omega)
    · by_cases hIn : k < (input.length : Int)
      · obtain ⟨i, rfl⟩ : ∃ i : Nat, k = (i : Int) := ⟨k.toNat, by omega⟩
        have hi : i < input.length := by omega
        obtain ⟨bit, hBit, hWork⟩ := hFinalCopiedBits i hi
        have hPos :
            (input.length : Int) + 1 + (i : Int) =
              ((input.length + 1 + i : Nat) : Int) := by
          omega
        rw [hPos, hWork, NTM.initialConfig_tape_of_lt M input i bit hBit]
      · rw [NTM.initialConfig_tape_of_ge M input k (by omega)]
        exact hFinalSuffixBlank _ (by omega)
  have hRaw :
      ∀ j : Nat,
        (final.tape (((2 * input.length + 1 : Nat) : Int) + (j : Int))).rawValue =
          (M.flattenBitPathCertificate (M.encodePathCertificate cert))[j]? := by
    intro j
    rw [← hWitness]
    by_cases hj : j < witness.length
    · have hPos :
          ((2 * input.length + 1 : Nat) : Int) + (j : Int) =
            ((2 * input.length + 1 + j : Nat) : Int) := by
        omega
      rw [hPos]
      exact hFinalWitnessRaw j hj
    · have hge : witness.length ≤ j := by omega
      rw [List.getElem?_eq_none hge]
      apply VerifierConfiguration.rawNone_of_run_eq M n
        (VerifierConfiguration.initial M (encodeInputWitness input witness))
        final hRunFinal
      apply VerifierConfiguration.initial_rawValue_none_of_ge
      rw [encodeInputWitness_length]
      omega
  obtain ⟨steps, fin, hRun2, hCtl⟩ :=
    VerifierConfiguration.run_replayCertificate_accepts M
      ((input.length : Int) + 1) cert (M.initialConfig input) final
      ((2 * input.length + 1 : Nat) : Int) cfinal
      hFinalPhase
      (hSim.trans hcState.symm)
      (by
        have hValue := congrArg Fin.val hOff
        simpa using hValue)
      (by
        rw [hNegFalse, hc0]
        first | done | decide)
      hFinalHead hFinalRawCursorUnique hFinalOriginUnique
      (by
        rw [hc0, Int.add_zero]
        exact hFinalWorkHeadUnique)
      hTrack
      (by omega)
      (by
        rw [hc0]
        omega)
      hRaw hReplay hAccepting
  exact ⟨n + steps, fin, VerifierConfiguration.run_chain M hRunFinal hRun2,
    hCtl⟩


/-- The accepting and rejecting control records are in the halting phases. -/
theorem VerifierControlState.accepting_phase (M : NTM q g) :
    (VerifierControlState.accepting M).phase = .accept := rfl

theorem VerifierControlState.rejecting_phase (M : NTM q g) :
    (VerifierControlState.rejecting M).phase = .reject := rfl

/-- The halting phases have no structured transition. -/
theorem VerifierConfiguration.step_eq_none_of_halted
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (h : cfg.control.phase = .accept ∨ cfg.control.phase = .reject) :
    cfg.step M = none := by
  rcases h with h | h <;>
    simp [VerifierConfiguration.step, NTM.verifierControlProgram, h]

/-- A halted configuration is a fixed point of every bounded run. -/
theorem VerifierConfiguration.run_eq_self_of_halted
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (h : cfg.control.phase = .accept ∨ cfg.control.phase = .reject)
    (n : Nat) :
    VerifierConfiguration.run M n cfg = cfg := by
  cases n with
  | zero => rfl
  | succ n =>
      simp [VerifierConfiguration.run,
        VerifierConfiguration.step_eq_none_of_halted M cfg h]

/--
If a bounded run reaches a rejecting configuration, no bounded run from the
same configuration ever reaches the accepting phase.
-/
theorem VerifierConfiguration.never_accepts_of_reaches_reject
    (M : NTM q g) (cfg fin : VerifierConfiguration q g) (a : Nat)
    (hRun : VerifierConfiguration.run M a cfg = fin)
    (hFin : fin.control.phase = .reject) :
    ∀ m, (VerifierConfiguration.run M m cfg).control.phase ≠ .accept := by
  intro m hAcc
  by_cases hle : a ≤ m
  · obtain ⟨d, rfl⟩ : ∃ d, m = a + d := ⟨m - a, by omega⟩
    rw [VerifierConfiguration.run_add_eq, hRun,
      VerifierConfiguration.run_eq_self_of_halted M fin (Or.inr hFin) d]
      at hAcc
    rw [hFin] at hAcc
    cases hAcc
  · obtain ⟨d, rfl⟩ : ∃ d, a = m + d := ⟨a - m, by omega⟩
    rw [VerifierConfiguration.run_add_eq,
      VerifierConfiguration.run_eq_self_of_halted M _ (Or.inl hAcc) d]
      at hRun
    rw [hRun] at hAcc
    rw [hFin] at hAcc
    cases hAcc

/--
At a blank raw cell the verifier rejects unless the block accumulator is empty
and the simulated state is accepting.
-/
theorem VerifierConfiguration.step_readCertificateBlock_reject_of_none
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hRaw : (cfg.tape cfg.head).rawValue = none)
    (hNot : ¬ (cfg.control.blockOffset.val = 0 ∧
      cfg.control.simulatedState = M.acceptingState)) :
    ∃ next,
      cfg.step M = some next ∧
      next.control = VerifierControlState.rejecting M := by
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (VerifierControlState.rejecting M, cfg.tape cfg.head, .stay) := by
    by_cases hOff : cfg.control.blockOffset.val = 0
    · have hSt : cfg.control.simulatedState ≠ M.acceptingState :=
        fun h => hNot ⟨hOff, h⟩
      simp [NTM.verifierControlProgram, hPhase, hRaw, hOff, hSt]
    · simp [NTM.verifierControlProgram, hPhase, hRaw, hOff]
  have hSame :
      (fun position => if position = cfg.head then cfg.tape cfg.head
        else cfg.tape position) = cfg.tape := by
    funext position
    by_cases h : position = cfg.head <;> simp [h]
  refine ⟨{ control := VerifierControlState.rejecting M,
            head := cfg.head,
            tape := cfg.tape }, ?_, rfl⟩
  unfold VerifierConfiguration.step
  rw [hProgram]
  simp only [moveHead, hSame]

/--
At `checkCertificateAction`, a malformed block, a stop symbol at a nonterminal
configuration, or an action that is not enabled (or is given at a halting
state) sends the verifier to its rejecting control state.
-/
theorem VerifierConfiguration.step_checkCertificateAction_reject
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .checkCertificateAction)
    (hBad :
      decodeNTMActionBitBlock q g cfg.control.bufferedBlock = none ∨
      (decodeNTMActionBitBlock q g cfg.control.bufferedBlock = some none ∧
        ¬ (cfg.control.simulatedState = M.acceptingState ∨
          cfg.control.simulatedState = M.rejectingState ∨
          M.transition cfg.control.simulatedState
            ((cfg.tape cfg.head).workValue M) = [])) ∨
      (∃ action,
        decodeNTMActionBitBlock q g cfg.control.bufferedBlock =
          some (some action) ∧
        (cfg.control.simulatedState = M.acceptingState ∨
          cfg.control.simulatedState = M.rejectingState ∨
          action ∉ M.transition cfg.control.simulatedState
            ((cfg.tape cfg.head).workValue M)))) :
    ∃ next,
      cfg.step M = some next ∧
      next.control = VerifierControlState.rejecting M := by
  have hProgram :
      M.verifierControlProgram cfg.control (cfg.tape cfg.head) =
        some (VerifierControlState.rejecting M, cfg.tape cfg.head, .stay) := by
    rcases hBad with h | ⟨h, hn⟩ | ⟨action, h, hc⟩
    · simp [NTM.verifierControlProgram, hPhase, h]
    · have hn' := not_or.mp hn
      have hn'' := not_or.mp hn'.2
      simp [NTM.verifierControlProgram, hPhase, h, hn'.1, hn''.1, hn''.2]
    · rcases hc with hA | hB | hM
      · simp [NTM.verifierControlProgram, hPhase, h, hA]
      · simp [NTM.verifierControlProgram, hPhase, h, hB]
      · simp [NTM.verifierControlProgram, hPhase, h, hM]
  have hSame :
      (fun position => if position = cfg.head then cfg.tape cfg.head
        else cfg.tape position) = cfg.tape := by
    funext position
    by_cases h : position = cfg.head <;> simp [h]
  refine ⟨{ control := VerifierControlState.rejecting M,
            head := cfg.head,
            tape := cfg.tape }, ?_, rfl⟩
  unfold VerifierConfiguration.step
  rw [hProgram]
  simp only [moveHead, hSame]

/--
A full block that the verifier cannot act on is read and scanned, and then
rejected at `checkCertificateAction`. The hypotheses are those of the valid
replay of a block, with an arbitrary block in place of a canonical one.
-/
theorem VerifierConfiguration.run_checkBlock_rejects
    (M : NTM q g) (c : Configuration q g) (cfg : VerifierConfiguration q g)
    (o start : Int) (block : NTMActionBitBlock q g)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hSim : cfg.control.simulatedState = c.state)
    (hOffset : cfg.control.blockOffset.val = 0)
    (hNeg : cfg.control.workHeadNegative = decide (c.head < 0))
    (hHead : cfg.head = start)
    (hRawCursor : cfg.uniqueMarkerAt M .rawCursor start)
    (hOrigin : cfg.uniqueMarkerAt M .origin o)
    (hWorkHead : cfg.uniqueMarkerAt M .workHead (o + c.head))
    (hTrack : ∀ k : Int, (cfg.tape (o + k)).workValue M = c.tape k)
    (hOStart : o ≤ start)
    (hHeadLe : o + c.head ≤ start)
    (hRawBits : ∀ i, i < NTMActionBitBlock.width q g →
      (cfg.tape (start + (i : Int))).rawValue =
        (flattenNTMActionBitBlock q g block)[i]?)
    (hBad :
      decodeNTMActionBitBlock q g block = none ∨
      (decodeNTMActionBitBlock q g block = some none ∧
        ¬ (c.state = M.acceptingState ∨ c.state = M.rejectingState ∨
          M.transition c.state (c.tape c.head) = [])) ∨
      (∃ action,
        decodeNTMActionBitBlock q g block = some (some action) ∧
        (c.state = M.acceptingState ∨ c.state = M.rejectingState ∨
          action ∉ M.transition c.state (c.tape c.head)))) :
    ∃ (steps : Nat) (final : VerifierConfiguration q g),
      VerifierConfiguration.run M steps cfg = final ∧
      final.control.phase = .reject := by
  have hWidth := NTMActionBitBlock.width_ge_nine M
  -- Read the action block into the finite control.
  obtain ⟨R, hRun1, hRPhase, hRBlock, hRHead, hRCursor, hRSim, hRNeg,
      hRMarkers, hRRaw, hRWork, _⟩ :=
    VerifierConfiguration.run_readActionBlock M cfg start
      block
      hPhase hHead hRawCursor hOffset hRawBits
  have hROrigin : R.uniqueMarkerAt M .origin o :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := cfg) (after := R) .origin o
      (fun position => hRMarkers .origin (by decide) position) hOrigin
  have hRWorkHead : R.uniqueMarkerAt M .workHead (o + c.head) :=
    VerifierConfiguration.uniqueMarkerAt_preserved_by_markerTrack
      (M := M) (before := cfg) (after := R) .workHead (o + c.head)
      (fun position => hRMarkers .workHead (by decide) position) hWorkHead
  -- Scan back to the origin and out to the simulated work head.
  obtain ⟨D, hD⟩ : ∃ D : Nat,
      (D : Int) = start + ((NTMActionBitBlock.width q g : Nat) : Int) - o :=
    ⟨(start + ((NTMActionBitBlock.width q g : Nat) : Int) - o).toNat,
      by omega⟩
  obtain ⟨W, hW⟩ : ∃ W : Nat, W = c.head.natAbs := ⟨_, rfl⟩
  have hOriginPos :
      start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int) = o := by
    omega
  have hROriginAt :
      R.uniqueMarkerAt M .origin
        (start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int)) := by
    rw [hOriginPos]
    exact hROrigin
  have hSide :
      (R.control.workHeadNegative = true ∧
        o + c.head =
          start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int) -
            (W : Int)) ∨
      (R.control.workHeadNegative = false ∧
        o + c.head =
          start + ((NTMActionBitBlock.width q g : Nat) : Int) - (D : Int) +
            (W : Int)) := by
    rw [hRNeg, hNeg]
    by_cases hlt : c.head < 0
    · left
      refine ⟨by simp [hlt], ?_⟩
      omega
    · right
      refine ⟨by simp [hlt], ?_⟩
      omega
  obtain ⟨C, hRun2, hCPhase, hCHead, hCOriginRaw, hCWorkHead, hCSim,
      hCBuffer, hCNeg, hCTape⟩ :=
    VerifierConfiguration.run_seekOriginAndWorkHead_reaches_checkCertificateAction
      M R (start + ((NTMActionBitBlock.width q g : Nat) : Int)) D W
      (o + c.head) hRPhase hRHead hROriginAt hRWorkHead hSide
  have hCOrigin : C.uniqueMarkerAt M .origin o := by
    rw [hOriginPos] at hCOriginRaw
    exact hCOriginRaw
  have hCBlockEq : C.control.bufferedBlock = R.control.bufferedBlock := by
    unfold VerifierControlState.bufferedBlock
    rw [hCBuffer]
  have hDecEq :
      decodeNTMActionBitBlock q g C.control.bufferedBlock =
        decodeNTMActionBitBlock q g block := by
    rw [hCBlockEq, hRBlock]
  have hSimC : C.control.simulatedState = c.state := by
    rw [hCSim, hRSim, hSim]
  have hWorkAtC : (C.tape C.head).workValue M = c.tape c.head := by
    rw [hCHead, hCTape, hRWork, hTrack]
  obtain ⟨P, hStep, hPControl⟩ :=
    VerifierConfiguration.step_checkCertificateAction_reject M C hCPhase
      (by rw [hDecEq, hSimC, hWorkAtC]; exact hBad)
  refine ⟨_, P,
    VerifierConfiguration.run_chain M
      (VerifierConfiguration.run_chain M hRun1 hRun2)
      (VerifierConfiguration.run_one_of_step M hStep), ?_⟩
  rw [hPControl]
  rfl

/--
A terminal stop symbol is a valid certificate step that leaves the
configuration unchanged.
-/
theorem NTM.certificateStep_none_of_terminal (M : NTM q g)
    (c : Configuration q g)
    (hTerminal :
      c.state = M.acceptingState ∨ c.state = M.rejectingState ∨
        M.transition c.state (c.tape c.head) = []) :
    M.certificateStep c none = some c := by
  by_cases hSt : c.state = M.acceptingState ∨ c.state = M.rejectingState
  · simp [NTM.certificateStep, hSt]
  · have hEmpty : M.transition c.state (c.tape c.head) = [] := by
      rcases hTerminal with h | h | h
      · exact absurd (Or.inl h) hSt
      · exact absurd (Or.inr h) hSt
      · exact h
    simp [NTM.certificateStep, hSt, hEmpty]

/--
An accepting run can be continued from any intermediate configuration that
is not itself accepting.
-/
theorem VerifierConfiguration.accepts_after_run
    (M : NTM q g) (cfg fin : VerifierConfiguration q g) (n : Nat)
    (hRun : VerifierConfiguration.run M n cfg = fin)
    (hFin : fin.control.phase ≠ .accept)
    (hAcc : ∃ m, (VerifierConfiguration.run M m cfg).control.phase = .accept) :
    ∃ m, (VerifierConfiguration.run M m fin).control.phase = .accept := by
  obtain ⟨m, hm⟩ := hAcc
  by_cases hle : n ≤ m
  · obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    rw [VerifierConfiguration.run_add_eq, hRun] at hm
    exact ⟨d, hm⟩
  · obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
    rw [VerifierConfiguration.run_add_eq,
      VerifierConfiguration.run_eq_self_of_halted M _ (Or.inl hm) d]
      at hRun
    rw [← hRun] at hFin
    exact absurd hm hFin

/--
If the raw cell under the cursor is blank with an empty block buffer and the
run accepts, the simulated state is accepting.
-/
theorem VerifierConfiguration.accepting_of_blank_raw
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hRaw : (cfg.tape cfg.head).rawValue = none)
    (hOffset : cfg.control.blockOffset.val = 0)
    (hAcc : ∃ m, (VerifierConfiguration.run M m cfg).control.phase = .accept) :
    cfg.control.simulatedState = M.acceptingState := by
  by_contra hNot
  obtain ⟨next, hStep, hCtl⟩ :=
    VerifierConfiguration.step_readCertificateBlock_reject_of_none M cfg
      hPhase hRaw (fun h => hNot h.2)
  obtain ⟨m, hm⟩ := hAcc
  exact VerifierConfiguration.never_accepts_of_reaches_reject M cfg next 1
    (VerifierConfiguration.run_one_of_step M hStep)
    ((congrArg VerifierControlState.phase hCtl).trans
      (VerifierControlState.rejecting_phase M)) m hm

/--
A block that is cut short by the end of the witness is rejected: the run
reads the partial block, finds a blank raw cell with a nonempty buffer, and
rejects.
-/
theorem VerifierConfiguration.run_truncatedBlock_rejects
    (M : NTM q g) (cfg : VerifierConfiguration q g)
    (start : Int) (bits : List Bool)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hOffset : cfg.control.blockOffset.val = 0)
    (hHead : cfg.head = start)
    (hRawCursor : cfg.uniqueMarkerAt M .rawCursor start)
    (hPos : 0 < bits.length)
    (hShort : bits.length < NTMActionBitBlock.width q g)
    (hRaw : ∀ j : Nat, (cfg.tape (start + (j : Int))).rawValue = bits[j]?) :
    ∃ (steps : Nat) (final : VerifierConfiguration q g),
      VerifierConfiguration.run M steps cfg = final ∧
      final.control.phase = .reject := by
  have hBitsNe : bits.isEmpty = false := by
    cases bits with
    | nil => simp at hPos
    | cons b t => rfl
  obtain ⟨consumed, hConsume⟩ :=
    VerifierControlState.consumeBlockBits_succeeds cfg.control bits
      (by omega)
  have hConsumedOffset :=
    VerifierControlState.consumeBlockBits_offset cfg.control consumed bits
      hConsume
  obtain ⟨final, hRun, hFOffset, _, _, _, hFHead, hFCursor, hFPhase, _,
      hFRaw, _, _⟩ :=
    VerifierConfiguration.run_readCertificateBlock_bits M cfg start bits
      hPhase hHead hRawCursor (fun i _ => hRaw i) consumed hConsume
  have hFinalOffsetVal : final.control.blockOffset.val = bits.length := by
    have h := congrArg Fin.val hFOffset
    omega
  have hFinalPhase : final.control.phase = .readCertificateBlock := by
    have hNe : consumed.blockOffset.val ≠ NTMActionBitBlock.width q g := by
      omega
    simp [hFPhase, hBitsNe, hNe]
  have hRawNone : (final.tape final.head).rawValue = none := by
    rw [hFHead, hFRaw, hRaw bits.length]
    first | exact List.getElem?_eq_none (le_refl _) | simp
  obtain ⟨next, hStep, hCtl⟩ :=
    VerifierConfiguration.step_readCertificateBlock_reject_of_none M final
      hFinalPhase hRawNone (by rintro ⟨h, _⟩; omega)
  exact ⟨2 * bits.length + 1, next,
    VerifierConfiguration.run_chain M hRun
      (VerifierConfiguration.run_one_of_step M hStep),
    (congrArg VerifierControlState.phase hCtl).trans
      (VerifierControlState.rejecting_phase M)⟩

/--
Soundness of the structured replay on an exhausted witness: if the raw track
is blank at the cursor and the run accepts, the empty certificate is the
remainder and the current NTM configuration is accepting.
-/
theorem VerifierConfiguration.run_replayBits_sound_nil
    (M : NTM q g) (c : Configuration q g) (cfg : VerifierConfiguration q g)
    (start : Int)
    (hPhase : cfg.control.phase = .readCertificateBlock)
    (hSim : cfg.control.simulatedState = c.state)
    (hOffset : cfg.control.blockOffset.val = 0)
    (hHead : cfg.head = start)
    (hRaw : ∀ j : Nat, (cfg.tape (start + (j : Int))).rawValue =
      ([] : List Bool)[j]?)
    (hAcc : ∃ m, (VerifierConfiguration.run M m cfg).control.phase = .accept) :
    ∃ (cert : NTMPathCertificate q g) (cfinal : Configuration q g),
      M.flattenBitPathCertificate (M.encodePathCertificate cert) = [] ∧
      M.replayPathCertificate c cert = some cfinal ∧
      cfinal.state = M.acceptingState := by
  have hRawNone : (cfg.tape cfg.head).rawValue = none := by
    rw [hHead]
    simpa using hRaw 0
  have hSimAcc :=
    VerifierConfiguration.accepting_of_blank_raw M cfg hPhase hRawNone
      hOffset hAcc
  refine ⟨[], c, ?_, ?_, hSim.symm.trans hSimAcc⟩
  · first | rfl | simp [NTM.flattenBitPathCertificate,
      NTM.encodePathCertificate]
  · first | rfl | simp [NTM.replayPathCertificate]

/--
Soundness of the structured replay. If the structured verifier is at
`readCertificateBlock` with the replay invariant for `c`, the raw track holds
`bits` followed by blanks, and some bounded run reaches the accepting phase,
then `bits` is the canonical encoding of a certificate whose deterministic
replay from `c` ends in an accepting NTM configuration.
-/
theorem VerifierConfiguration.run_replayBits_sound
    (M : NTM q g) (o : Int) :
    ∀ (n : Nat) (bits : List Bool), bits.length ≤ n →
    ∀ (c : Configuration q g) (cfg : VerifierConfiguration q g)
      (start : Int),
      cfg.control.phase = .readCertificateBlock →
      cfg.control.simulatedState = c.state →
      cfg.control.blockOffset.val = 0 →
      cfg.control.workHeadNegative = decide (c.head < 0) →
      cfg.head = start →
      cfg.uniqueMarkerAt M .rawCursor start →
      cfg.uniqueMarkerAt M .origin o →
      cfg.uniqueMarkerAt M .workHead (o + c.head) →
      (∀ k : Int, (cfg.tape (o + k)).workValue M = c.tape k) →
      o ≤ start →
      o + c.head ≤ start →
      (∀ j : Nat, (cfg.tape (start + (j : Int))).rawValue = bits[j]?) →
      (∃ m, (VerifierConfiguration.run M m cfg).control.phase = .accept) →
      ∃ (cert : NTMPathCertificate q g) (cfinal : Configuration q g),
        M.flattenBitPathCertificate (M.encodePathCertificate cert) = bits ∧
        M.replayPathCertificate c cert = some cfinal ∧
        cfinal.state = M.acceptingState := by
  intro n
  induction n with
  | zero =>
      intro bits hLen c cfg start hPhase hSim hOffset hNeg hHead hRawCursor
        hOrigin hWorkHead hTrack hOStart hHeadLe hRaw hAcc
      have hNil : bits = [] := by
        cases bits with
        | nil => rfl
        | cons b t =>
            exfalso
            simp at hLen
      subst hNil
      exact VerifierConfiguration.run_replayBits_sound_nil M c cfg start
        hPhase hSim hOffset hHead hRaw hAcc
  | succ n ih =>
      intro bits hLen c cfg start hPhase hSim hOffset hNeg hHead hRawCursor
        hOrigin hWorkHead hTrack hOStart hHeadLe hRaw hAcc
      by_cases hNilBits : bits = []
      · subst hNilBits
        exact VerifierConfiguration.run_replayBits_sound_nil M c cfg start
          hPhase hSim hOffset hHead hRaw hAcc
      · by_cases hShort : bits.length < NTMActionBitBlock.width q g
        · exfalso
          have hPos : 0 < bits.length := by
            cases bits with
            | nil => exact absurd rfl hNilBits
            | cons b t => simp
          obtain ⟨steps, fin, hRun, hFin⟩ :=
            VerifierConfiguration.run_truncatedBlock_rejects M cfg start bits
              hPhase hOffset hHead hRawCursor hPos hShort hRaw
          obtain ⟨m, hm⟩ := hAcc
          exact VerifierConfiguration.never_accepts_of_reaches_reject M cfg
            fin steps hRun hFin m hm
        · have hGe : NTMActionBitBlock.width q g ≤ bits.length := by omega
          have hWidth := NTMActionBitBlock.width_ge_nine M
          obtain ⟨block, rest, _, hBitsEq⟩ :=
            decodeFlatNTMActionBitBlockPrefix_of_length_ge q g bits hGe
          have hBlockLen := flattenNTMActionBitBlock_length q g block
          have hRestLen : rest.length ≤ n := by
            have h := congrArg List.length hBitsEq
            simp only [List.length_append] at h
            omega
          subst hBitsEq
          have hBlockBits :
              ∀ i, i < NTMActionBitBlock.width q g →
                (cfg.tape (start + (i : Int))).rawValue =
                  (flattenNTMActionBitBlock q g block)[i]? := by
            intro i hi
            have h := hRaw i
            rw [list_getElem?_append_left_of_lt
              (flattenNTMActionBitBlock q g block) rest i
              (by omega)] at h
            exact h
          have hRestBits :
              ∀ j : Nat,
                (cfg.tape (start + ((NTMActionBitBlock.width q g : Nat) : Int) +
                  (j : Int))).rawValue = rest[j]? := by
            intro j
            have h := hRaw (NTMActionBitBlock.width q g + j)
            rw [list_getElem?_append_right_of_ge
              (flattenNTMActionBitBlock q g block) rest
              (NTMActionBitBlock.width q g + j) (by omega)] at h
            have hIndex :
                NTMActionBitBlock.width q g + j -
                  (flattenNTMActionBitBlock q g block).length = j := by
              omega
            have hPosition :
                start + ((NTMActionBitBlock.width q g + j : Nat) : Int) =
                  start + ((NTMActionBitBlock.width q g : Nat) : Int) +
                    (j : Int) := by
              omega
            rw [hIndex, hPosition] at h
            exact h
          cases hDec : decodeNTMActionBitBlock q g block with
          | none =>
              exfalso
              obtain ⟨steps, fin, hRun, hFin⟩ :=
                VerifierConfiguration.run_checkBlock_rejects M c cfg o start
                  block hPhase hSim hOffset hNeg hHead hRawCursor hOrigin
                  hWorkHead hTrack hOStart hHeadLe hBlockBits (Or.inl hDec)
              obtain ⟨m, hm⟩ := hAcc
              exact VerifierConfiguration.never_accepts_of_reaches_reject M
                cfg fin steps hRun hFin m hm
          | some choice =>
              cases choice with
              | none =>
                  by_cases hTerminal :
                      c.state = M.acceptingState ∨
                        c.state = M.rejectingState ∨
                        M.transition c.state (c.tape c.head) = []
                  · have hBlockEq :=
                      decodeNTMActionBitBlock_sound q g block none hDec
                    subst hBlockEq
                    obtain ⟨D, W, Rd, F, _, _, _, hRun, hFPhase, hFSim,
                        hFOffset, hFNeg, hFHead, hFCursor, hFOrigin,
                        hFWorkHead, hFTrack, hFOStart, hFHeadLe, hFRawKeep⟩ :=
                      VerifierConfiguration.run_replayStopBlock M c cfg o
                        start hPhase hSim hOffset hNeg hHead hRawCursor
                        hOrigin hWorkHead hTrack hOStart hHeadLe hTerminal
                        hBlockBits
                    obtain ⟨m, hAccF⟩ :=
                      VerifierConfiguration.accepts_after_run M cfg F _ hRun
                        (fun h => by rw [hFPhase] at h; cases h) hAcc
                    obtain ⟨cert', cfinal, hEnc, hRep, hAccState⟩ :=
                      ih rest hRestLen c F
                        (start + ((NTMActionBitBlock.width q g : Nat) : Int))
                        hFPhase hFSim hFOffset hFNeg hFHead hFCursor hFOrigin
                        hFWorkHead hFTrack hFOStart hFHeadLe
                        (fun j =>
                          (hFRawKeep
                            (start +
                              ((NTMActionBitBlock.width q g : Nat) : Int) +
                              (j : Int)) (by omega)).trans (hRestBits j))
                        ⟨m, hAccF⟩
                    refine ⟨none :: cert', cfinal, ?_, ?_, hAccState⟩
                    · show flattenNTMActionBitBlock q g
                          (encodeNTMActionBitBlock q g none) ++
                        M.flattenBitPathCertificate
                          (M.encodePathCertificate cert') = _
                      rw [hEnc]
                    · change
                        (match M.certificateStep c none with
                        | none => none
                        | some next => M.replayPathCertificate next cert') =
                          some cfinal
                      rw [M.certificateStep_none_of_terminal c hTerminal]
                      exact hRep
                  · exfalso
                    obtain ⟨steps, fin, hRun, hFin⟩ :=
                      VerifierConfiguration.run_checkBlock_rejects M c cfg o
                        start block hPhase hSim hOffset hNeg hHead hRawCursor
                        hOrigin hWorkHead hTrack hOStart hHeadLe hBlockBits
                        (Or.inr (Or.inl ⟨hDec, hTerminal⟩))
                    obtain ⟨m, hm⟩ := hAcc
                    exact VerifierConfiguration.never_accepts_of_reaches_reject
                      M cfg fin steps hRun hFin m hm
              | some action =>
                  by_cases hBad :
                      c.state = M.acceptingState ∨
                        c.state = M.rejectingState ∨
                        action ∉ M.transition c.state (c.tape c.head)
                  · exfalso
                    obtain ⟨steps, fin, hRun, hFin⟩ :=
                      VerifierConfiguration.run_checkBlock_rejects M c cfg o
                        start block hPhase hSim hOffset hNeg hHead hRawCursor
                        hOrigin hWorkHead hTrack hOStart hHeadLe hBlockBits
                        (Or.inr (Or.inr ⟨action, hDec, hBad⟩))
                    obtain ⟨m, hm⟩ := hAcc
                    exact VerifierConfiguration.never_accepts_of_reaches_reject
                      M cfg fin steps hRun hFin m hm
                  · have hNotAccepting : c.state ≠ M.acceptingState :=
                      fun h => hBad (Or.inl h)
                    have hNotRejecting : c.state ≠ M.rejectingState :=
                      fun h => hBad (Or.inr (Or.inl h))
                    have hMember :
                        action ∈ M.transition c.state (c.tape c.head) := by
                      by_contra h
                      exact hBad (Or.inr (Or.inr h))
                    have hNotTerminal :
                        ¬ (c.state = M.acceptingState ∨
                          c.state = M.rejectingState) := by
                      rintro (h | h)
                      · exact hNotAccepting h
                      · exact hNotRejecting h
                    have hBlockEq :=
                      decodeNTMActionBitBlock_sound q g block (some action) hDec
                    subst hBlockEq
                    obtain ⟨D, W, Rd, F, _, _, _, hRun, hFPhase, hFSim,
                        hFOffset, hFNeg, hFHead, hFCursor, hFOrigin,
                        hFWorkHead, hFTrack, hFOStart, hFHeadLe, hFRawKeep⟩ :=
                      VerifierConfiguration.run_replayActionBlock M c cfg o
                        start action hPhase hSim hOffset hNeg hHead
                        hRawCursor hOrigin hWorkHead hTrack hOStart hHeadLe
                        hNotAccepting hNotRejecting hMember hBlockBits
                    obtain ⟨m, hAccF⟩ :=
                      VerifierConfiguration.accepts_after_run M cfg F _ hRun
                        (fun h => by rw [hFPhase] at h; cases h) hAcc
                    obtain ⟨cert', cfinal, hEnc, hRep, hAccState⟩ :=
                      ih rest hRestLen
                        (applyAction c action.1 action.2.1 action.2.2) F
                        (start + ((NTMActionBitBlock.width q g : Nat) : Int))
                        hFPhase hFSim hFOffset hFNeg hFHead hFCursor hFOrigin
                        hFWorkHead hFTrack hFOStart hFHeadLe
                        (fun j =>
                          (hFRawKeep
                            (start +
                              ((NTMActionBitBlock.width q g : Nat) : Int) +
                              (j : Int)) (by omega)).trans (hRestBits j))
                        ⟨m, hAccF⟩
                    have hStep :
                        M.certificateStep c (some action) =
                          some (applyAction c action.1 action.2.1
                            action.2.2) := by
                      simp [NTM.certificateStep, hNotTerminal, hMember]
                    refine ⟨some action :: cert', cfinal, ?_, ?_, hAccState⟩
                    · show flattenNTMActionBitBlock q g
                          (encodeNTMActionBitBlock q g (some action)) ++
                        M.flattenBitPathCertificate
                          (M.encodePathCertificate cert') = _
                      rw [hEnc]
                    · change
                        (match M.certificateStep c (some action) with
                        | none => none
                        | some next => M.replayPathCertificate next cert') =
                          some cfinal
                      rw [hStep]
                      exact hRep

/--
Soundness on the canonical input. If the structured verifier started on
`input ++ witness` reaches the accepting phase, the functional verifier
accepts the witness.
-/
theorem VerifierConfiguration.run_encodedInputWitness_sound
    (M : NTM q g) (input witness : Input)
    (hAcc : ∃ m, (VerifierConfiguration.run M m
      (VerifierConfiguration.initial M
        (encodeInputWitness input witness))).control.phase = .accept) :
    M.verifyFlatBitPathWitness input witness = true := by
  obtain ⟨reached, initialized, copied, afterCopy, next, final,
      hInitialRun, hSetStep, hReturnPhase, hReturnRun,
      hCopyPhase, hCopyHead, hPrefixCursorUnique, hPrefixEndUnique,
      hCopiedDataUnique,
      hAfterCopyRun, hAfterCopyPhase, hAfterCopyHead,
      hAfterPrefixCursorUnique, hAfterPrefixEndUnique, hAfterDataUnique,
      hAfterOriginUnique, hAfterWorkHeadUnique,
      hAfterRawCursorAbsent, hEndStep, hSeekPhase, hSeekHead, hNextTape,
      hScanRun, hFinalPhase, hFinalHead, hFinalRawCursorUnique,
      hFinalOriginUnique, hFinalWorkHeadUnique, hFinalDataGone,
      hFinalOriginPreserved, hFinalWorkHeadPreserved,
      hFinalRawPreserved, hFinalWorkPreserved, hFinalInitialWork,
      hFinalCopiedBits, hFinalPrefixBlank, hFinalSuffixBlank,
      hFinalWitnessRaw, hScanSteps, hFinalPristine⟩ :=
    VerifierConfiguration.run_encodedInputWitness_reaches_readCertificateBlock
      M input witness
  obtain ⟨n, hRunFinal⟩ :
      ∃ n, VerifierConfiguration.run M n
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = final :=
    ⟨_, VerifierConfiguration.run_chain M
      (VerifierConfiguration.run_chain M
        (VerifierConfiguration.run_chain M
          (VerifierConfiguration.run_chain M
            (VerifierConfiguration.run_chain M hInitialRun
              (VerifierConfiguration.run_one_of_step M hSetStep))
            hReturnRun)
          hAfterCopyRun)
        (VerifierConfiguration.run_one_of_step M hEndStep))
      hScanRun⟩
  rcases hFinalPristine with ⟨hSim, hOff, _, hNegFalse⟩
  have hc0 : (M.initialConfig input).head = 0 := by
    simp [NTM.initialConfig, initialConfigurationFrom]
  have hcState : (M.initialConfig input).state = M.initialState := by
    simp [NTM.initialConfig, initialConfigurationFrom]
  have hTrack :
      ∀ k : Int,
        (final.tape (((input.length : Int) + 1) + k)).workValue M =
          (M.initialConfig input).tape k := by
    intro k
    by_cases hNeg : k < 0
    · rw [NTM.initialConfig_tape_of_neg M input k hNeg]
      exact hFinalPrefixBlank _ (by omega)
    · by_cases hIn : k < (input.length : Int)
      · obtain ⟨i, rfl⟩ : ∃ i : Nat, k = (i : Int) := ⟨k.toNat, by omega⟩
        have hi : i < input.length := by omega
        obtain ⟨bit, hBit, hWork⟩ := hFinalCopiedBits i hi
        have hPos :
            (input.length : Int) + 1 + (i : Int) =
              ((input.length + 1 + i : Nat) : Int) := by
          omega
        rw [hPos, hWork, NTM.initialConfig_tape_of_lt M input i bit hBit]
      · rw [NTM.initialConfig_tape_of_ge M input k (by omega)]
        exact hFinalSuffixBlank _ (by omega)
  have hRaw :
      ∀ j : Nat,
        (final.tape (((2 * input.length + 1 : Nat) : Int) + (j : Int))).rawValue =
          witness[j]? := by
    intro j
    by_cases hj : j < witness.length
    · have hPos :
          ((2 * input.length + 1 : Nat) : Int) + (j : Int) =
            ((2 * input.length + 1 + j : Nat) : Int) := by
        omega
      rw [hPos]
      exact hFinalWitnessRaw j hj
    · have hge : witness.length ≤ j := by omega
      rw [List.getElem?_eq_none hge]
      apply VerifierConfiguration.rawNone_of_run_eq M n
        (VerifierConfiguration.initial M (encodeInputWitness input witness))
        final hRunFinal
      apply VerifierConfiguration.initial_rawValue_none_of_ge
      rw [encodeInputWitness_length]
      omega
  obtain ⟨m, hAccFinal⟩ :=
    VerifierConfiguration.accepts_after_run M _ final n hRunFinal
      (fun h => by rw [hFinalPhase] at h; cases h) hAcc
  obtain ⟨cert, cfinal, hEnc, hRep, hAccState⟩ :=
    VerifierConfiguration.run_replayBits_sound M ((input.length : Int) + 1)
      witness.length witness le_rfl (M.initialConfig input) final
      ((2 * input.length + 1 : Nat) : Int)
      hFinalPhase
      (hSim.trans hcState.symm)
      (by
        have hValue := congrArg Fin.val hOff
        simpa using hValue)
      (by
        rw [hNegFalse, hc0]
        first | done | decide)
      hFinalHead hFinalRawCursorUnique hFinalOriginUnique
      (by
        rw [hc0, Int.add_zero]
        exact hFinalWorkHeadUnique)
      hTrack
      (by omega)
      (by
        rw [hc0]
        omega)
      hRaw ⟨m, hAccFinal⟩
  have hVer :
      M.verifyFlatBitPathWitness input witness =
        M.verifyPathCertificate input cert := by
    rw [← hEnc]
    exact M.verifyFlatBitPathWitness_encodePathCertificate input cert
  rw [hVer]
  simp [NTM.verifyPathCertificate, hRep, hAccState]

/--
Acceptance equivalence on the canonical input. The structured verifier
started on `input ++ witness` reaches the accepting control state exactly when
the functional flat-witness verifier accepts the witness.
-/
theorem VerifierConfiguration.run_encodedInputWitness_accepts_iff
    (M : NTM q g) (input witness : Input) :
    (∃ (steps : Nat) (final : VerifierConfiguration q g),
      VerifierConfiguration.run M steps
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = final ∧
      final.control = VerifierControlState.accepting M) ↔
    M.verifyFlatBitPathWitness input witness = true := by
  constructor
  · rintro ⟨steps, final, hRun, hControl⟩
    apply VerifierConfiguration.run_encodedInputWitness_sound
    refine ⟨steps, ?_⟩
    rw [hRun]
    exact (congrArg VerifierControlState.phase hControl).trans
      (VerifierControlState.accepting_phase M)
  · intro hVer
    obtain ⟨cert, cfinal, hEnc, hRep, hAcc⟩ :=
      M.verifyFlatBitPathWitness_exists_certificate input witness hVer
    exact VerifierConfiguration.run_encodedInputWitness_replay_accepts M input
      witness cert hEnc.symm cfinal hRep hAcc

/--
Acceptance equivalence for the compiled one-tape machine: on the canonical
input/witness string, some bounded run of `NTM.oneTapeVerifier` ends in its
accepting state exactly when the functional flat-witness verifier accepts.
-/
theorem NTM.oneTapeVerifier_accepts_iff
    (M : NTM q g) (input witness : Input) :
    (∃ steps : Nat,
      (run M.oneTapeVerifier steps
        (initialConfiguration M.oneTapeVerifier
          (encodeInputWitness input witness))).state =
        M.oneTapeVerifier.acceptingState) ↔
    M.verifyFlatBitPathWitness input witness = true := by
  rw [← VerifierConfiguration.run_encodedInputWitness_accepts_iff M input
    witness]
  constructor
  · rintro ⟨steps, hState⟩
    refine ⟨steps, _, rfl, ?_⟩
    rw [← NTM.oneTapeVerifier_run_from_input]
    exact (NTM.oneTapeVerifier_state_accepting_iff M _).mp hState
  · rintro ⟨steps, final, hRun, hControl⟩
    refine ⟨steps, ?_⟩
    rw [NTM.oneTapeVerifier_state_accepting_iff,
      NTM.oneTapeVerifier_run_from_input, hRun]
    exact hControl

/--
Quantitative completeness of the structured replay. Under the same hypotheses
as `run_replayCertificate_accepts`, and with the remaining raw cells bounded by
`Tot` and the remaining head displacement bounded by `K`, the accepting run
has at most one block-replay cost per certificate symbol plus the final step.
-/
theorem VerifierConfiguration.run_replayCertificate_accepts_bounded
    (M : NTM q g) (o : Int) (ho : 0 ≤ o) (Tot K : Nat)
    (rest : NTMPathCertificate q g) :
    ∀ (c : Configuration q g) (cfg : VerifierConfiguration q g)
      (start : Int) (cfinal : Configuration q g),
      cfg.control.phase = .readCertificateBlock →
      cfg.control.simulatedState = c.state →
      cfg.control.blockOffset.val = 0 →
      cfg.control.workHeadNegative = decide (c.head < 0) →
      cfg.head = start →
      cfg.uniqueMarkerAt M .rawCursor start →
      cfg.uniqueMarkerAt M .origin o →
      cfg.uniqueMarkerAt M .workHead (o + c.head) →
      (∀ k : Int, (cfg.tape (o + k)).workValue M = c.tape k) →
      o ≤ start →
      o + c.head ≤ start →
      (∀ j : Nat, (cfg.tape (start + (j : Int))).rawValue =
        (M.flattenBitPathCertificate (M.encodePathCertificate rest))[j]?) →
      start + ((M.flattenBitPathCertificate
        (M.encodePathCertificate rest)).length : Int) ≤ (Tot : Int) →
      c.head.natAbs + rest.length ≤ K →
      M.replayPathCertificate c rest = some cfinal →
      cfinal.state = M.acceptingState →
      ∃ (steps : Nat) (final : VerifierConfiguration q g),
        VerifierConfiguration.run M steps cfg = final ∧
        final.control = VerifierControlState.accepting M ∧
        steps ≤ rest.length *
          (2 * Tot + 2 * K + 2 * NTMActionBitBlock.width q g + 6) + 1 := by
  induction rest with
  | nil =>
      intro c cfg start cfinal hPhase hSim hOffset hNeg hHead hRawCursor
        hOrigin hWorkHead hTrack hOStart hHeadLe hRaw hTot hK hReplay
        hAccepting
      have hEq : c = cfinal := by
        simpa [NTM.replayPathCertificate] using hReplay
      have hState : c.state = M.acceptingState := by
        rw [hEq]
        exact hAccepting
      have hRawNone : (cfg.tape cfg.head).rawValue = none := by
        rw [hHead]
        have h := hRaw 0
        simpa [NTM.flattenBitPathCertificate, NTM.encodePathCertificate]
          using h
      obtain ⟨next, hStep, hControl⟩ :=
        VerifierConfiguration.step_readCertificateBlock_accept M cfg hPhase
          hRawNone hOffset (by rw [hSim]; exact hState)
      exact ⟨1, next, VerifierConfiguration.run_one_of_step M hStep,
        hControl, by simp⟩
  | cons choice rest ih =>
      intro c cfg start cfinal hPhase hSim hOffset hNeg hHead hRawCursor
        hOrigin hWorkHead hTrack hOStart hHeadLe hRaw hTot hK hReplay
        hAccepting
      have hWidth := NTMActionBitBlock.width_ge_nine M
      have hLenCons :
          (M.flattenBitPathCertificate
            (M.encodePathCertificate (choice :: rest))).length =
          NTMActionBitBlock.width q g +
            (M.flattenBitPathCertificate
              (M.encodePathCertificate rest)).length := by
        simp only [NTM.encodePathCertificate, NTM.flattenBitPathCertificate,
          List.length_append, flattenNTMActionBitBlock_length]
      simp only [List.length_cons] at hK ⊢
      cases choice with
      | none =>
          change
            (match M.certificateStep c none with
            | none => none
            | some next => M.replayPathCertificate next rest) = some cfinal
            at hReplay
          cases hStep : M.certificateStep c none with
          | none =>
              simp [hStep] at hReplay
          | some next =>
              have hTail : M.replayPathCertificate next rest = some cfinal := by
                simpa [hStep] using hReplay
              obtain ⟨hNextEq, hTerminal⟩ :=
                M.certificateStep_none_eq c next hStep
              rw [hNextEq] at hTail
              obtain ⟨hBlockBits, hRestBits⟩ :=
                VerifierConfiguration.replay_rawBits_split M cfg start none
                  rest hRaw
              obtain ⟨D, W, Rd, F, hD, hW, hRd, hRun, hFPhase, hFSim,
                  hFOffset, hFNeg, hFHead, hFCursor, hFOrigin, hFWorkHead,
                  hFTrack, hFOStart, hFHeadLe, hFRawKeep⟩ :=
                VerifierConfiguration.run_replayStopBlock M c cfg o start
                  hPhase hSim hOffset hNeg hHead hRawCursor hOrigin hWorkHead
                  hTrack hOStart hHeadLe hTerminal hBlockBits
              obtain ⟨steps, final, hRunRest, hControl, hSteps⟩ :=
                ih c F (start + ((NTMActionBitBlock.width q g : Nat) : Int))
                  cfinal hFPhase hFSim hFOffset hFNeg hFHead hFCursor
                  hFOrigin hFWorkHead hFTrack hFOStart hFHeadLe
                  (fun j =>
                    (hFRawKeep
                      (start + ((NTMActionBitBlock.width q g : Nat) : Int) +
                        (j : Int)) (by omega)).trans (hRestBits j))
                  (by omega) (by omega) hTail hAccepting
              refine ⟨_, final,
                VerifierConfiguration.run_chain M hRun hRunRest, hControl, ?_⟩
              have hDle : D ≤ Tot := by omega
              have hRdle : Rd ≤ Tot + K := by omega
              have hWle : W ≤ K := by omega
              have hMul :
                  (rest.length + 1) *
                      (2 * Tot + 2 * K + 2 * NTMActionBitBlock.width q g + 6) =
                    rest.length *
                      (2 * Tot + 2 * K + 2 * NTMActionBitBlock.width q g + 6) +
                    (2 * Tot + 2 * K + 2 * NTMActionBitBlock.width q g + 6) :=
                Nat.succ_mul _ _
              rw [hMul]
              generalize rest.length *
                (2 * Tot + 2 * K + 2 * NTMActionBitBlock.width q g + 6) = T
                at hSteps ⊢
              omega
      | some action =>
          change
            (match M.certificateStep c (some action) with
            | none => none
            | some next => M.replayPathCertificate next rest) = some cfinal
            at hReplay
          cases hStep : M.certificateStep c (some action) with
          | none =>
              simp [hStep] at hReplay
          | some next =>
              have hTail : M.replayPathCertificate next rest = some cfinal := by
                simpa [hStep] using hReplay
              obtain ⟨hMember, hNotAccepting, hNotRejecting⟩ :=
                M.certificateStep_some_action_valid c action next hStep
              have hNextEq :=
                M.certificateStep_some_action_eq c action next hStep
              rw [hNextEq] at hTail
              obtain ⟨hBlockBits, hRestBits⟩ :=
                VerifierConfiguration.replay_rawBits_split M cfg start
                  (some action) rest hRaw
              obtain ⟨D, W, Rd, F, hD, hW, hRd, hRun, hFPhase, hFSim,
                  hFOffset, hFNeg, hFHead, hFCursor, hFOrigin, hFWorkHead,
                  hFTrack, hFOStart, hFHeadLe, hFRawKeep⟩ :=
                VerifierConfiguration.run_replayActionBlock M c cfg o start
                  action hPhase hSim hOffset hNeg hHead hRawCursor hOrigin
                  hWorkHead hTrack hOStart hHeadLe hNotAccepting hNotRejecting
                  hMember hBlockBits
              have hMoveGe : c.head - 1 ≤ moveHead c.head action.2.2 := by
                cases action.2.2 <;> simp only [moveHead] <;> omega
              have hHeadNat :
                  (applyAction c action.1 action.2.1 action.2.2).head.natAbs ≤
                    c.head.natAbs + 1 := by
                have h : (applyAction c action.1 action.2.1 action.2.2).head =
                    moveHead c.head action.2.2 := rfl
                rw [h]
                cases action.2.2 <;> simp only [moveHead] <;> omega
              obtain ⟨steps, final, hRunRest, hControl, hSteps⟩ :=
                ih (applyAction c action.1 action.2.1 action.2.2) F
                  (start + ((NTMActionBitBlock.width q g : Nat) : Int))
                  cfinal hFPhase hFSim hFOffset hFNeg hFHead hFCursor
                  hFOrigin hFWorkHead hFTrack hFOStart hFHeadLe
                  (fun j =>
                    (hFRawKeep
                      (start + ((NTMActionBitBlock.width q g : Nat) : Int) +
                        (j : Int)) (by omega)).trans (hRestBits j))
                  (by omega) (by omega) hTail hAccepting
              refine ⟨_, final,
                VerifierConfiguration.run_chain M hRun hRunRest, hControl, ?_⟩
              have hDle : D ≤ Tot := by omega
              have hRdle : Rd ≤ Tot + K + 1 := by omega
              have hWle : W ≤ K := by omega
              have hMul :
                  (rest.length + 1) *
                      (2 * Tot + 2 * K + 2 * NTMActionBitBlock.width q g + 6) =
                    rest.length *
                      (2 * Tot + 2 * K + 2 * NTMActionBitBlock.width q g + 6) +
                    (2 * Tot + 2 * K + 2 * NTMActionBitBlock.width q g + 6) :=
                Nat.succ_mul _ _
              rw [hMul]
              generalize rest.length *
                (2 * Tot + 2 * K + 2 * NTMActionBitBlock.width q g + 6) = T
                at hSteps ⊢
              omega

/--
Quantitative accept direction on the canonical input: the accepting run of the
structured verifier takes at most `6 L^2 + 20 L + 7` transitions, where `L` is
the length of the encoded input/witness string.
-/
theorem VerifierConfiguration.run_encodedInputWitness_replay_accepts_bounded
    (M : NTM q g) (input witness : Input)
    (cert : NTMPathCertificate q g)
    (hWitness :
      witness = M.flattenBitPathCertificate (M.encodePathCertificate cert))
    (cfinal : Configuration q g)
    (hReplay : M.replayPathCertificate (M.initialConfig input) cert =
      some cfinal)
    (hAccepting : cfinal.state = M.acceptingState) :
    ∃ (steps : Nat) (final : VerifierConfiguration q g),
      VerifierConfiguration.run M steps
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = final ∧
      final.control = VerifierControlState.accepting M ∧
      steps ≤ 6 * ((encodeInputWitness input witness).length *
        (encodeInputWitness input witness).length) +
        20 * (encodeInputWitness input witness).length + 7 := by
  obtain ⟨reached, initialized, copied, afterCopy, next, final,
      hInitialRun, hSetStep, hReturnPhase, hReturnRun,
      hCopyPhase, hCopyHead, hPrefixCursorUnique, hPrefixEndUnique,
      hCopiedDataUnique,
      hAfterCopyRun, hAfterCopyPhase, hAfterCopyHead,
      hAfterPrefixCursorUnique, hAfterPrefixEndUnique, hAfterDataUnique,
      hAfterOriginUnique, hAfterWorkHeadUnique,
      hAfterRawCursorAbsent, hEndStep, hSeekPhase, hSeekHead, hNextTape,
      hScanRun, hFinalPhase, hFinalHead, hFinalRawCursorUnique,
      hFinalOriginUnique, hFinalWorkHeadUnique, hFinalDataGone,
      hFinalOriginPreserved, hFinalWorkHeadPreserved,
      hFinalRawPreserved, hFinalWorkPreserved, hFinalInitialWork,
      hFinalCopiedBits, hFinalPrefixBlank, hFinalSuffixBlank,
      hFinalWitnessRaw, hScanSteps, hFinalPristine⟩ :=
    VerifierConfiguration.run_encodedInputWitness_reaches_readCertificateBlock
      M input witness
  obtain ⟨n, hn, hRunFinal⟩ :
      ∃ n, n = (2 * (encodeInputWitness input witness).length +
          input.length + 2) + 1 + (input.length + 1) +
          input.length * (2 * (input.length - 1) + 7) + 1 +
          (input.length + 1) ∧
        VerifierConfiguration.run M n
        (VerifierConfiguration.initial M
          (encodeInputWitness input witness)) = final :=
    ⟨_, rfl, VerifierConfiguration.run_chain M
      (VerifierConfiguration.run_chain M
        (VerifierConfiguration.run_chain M
          (VerifierConfiguration.run_chain M
            (VerifierConfiguration.run_chain M hInitialRun
              (VerifierConfiguration.run_one_of_step M hSetStep))
            hReturnRun)
          hAfterCopyRun)
        (VerifierConfiguration.run_one_of_step M hEndStep))
      hScanRun⟩
  rcases hFinalPristine with ⟨hSim, hOff, _, hNegFalse⟩
  have hc0 : (M.initialConfig input).head = 0 := by
    simp [NTM.initialConfig, initialConfigurationFrom]
  have hcState : (M.initialConfig input).state = M.initialState := by
    simp [NTM.initialConfig, initialConfigurationFrom]
  have hTrack :
      ∀ k : Int,
        (final.tape (((input.length : Int) + 1) + k)).workValue M =
          (M.initialConfig input).tape k := by
    intro k
    by_cases hNeg : k < 0
    · rw [NTM.initialConfig_tape_of_neg M input k hNeg]
      exact hFinalPrefixBlank _ (by omega)
    · by_cases hIn : k < (input.length : Int)
      · obtain ⟨i, rfl⟩ : ∃ i : Nat, k = (i : Int) := ⟨k.toNat, by omega⟩
        have hi : i < input.length := by omega
        obtain ⟨bit, hBit, hWork⟩ := hFinalCopiedBits i hi
        have hPos :
            (input.length : Int) + 1 + (i : Int) =
              ((input.length + 1 + i : Nat) : Int) := by
          omega
        rw [hPos, hWork, NTM.initialConfig_tape_of_lt M input i bit hBit]
      · rw [NTM.initialConfig_tape_of_ge M input k (by omega)]
        exact hFinalSuffixBlank _ (by omega)
  have hRaw :
      ∀ j : Nat,
        (final.tape (((2 * input.length + 1 : Nat) : Int) + (j : Int))).rawValue =
          (M.flattenBitPathCertificate (M.encodePathCertificate cert))[j]? := by
    intro j
    rw [← hWitness]
    by_cases hj : j < witness.length
    · have hPos :
          ((2 * input.length + 1 : Nat) : Int) + (j : Int) =
            ((2 * input.length + 1 + j : Nat) : Int) := by
        omega
      rw [hPos]
      exact hFinalWitnessRaw j hj
    · have hge : witness.length ≤ j := by omega
      rw [List.getElem?_eq_none hge]
      apply VerifierConfiguration.rawNone_of_run_eq M n
        (VerifierConfiguration.initial M (encodeInputWitness input witness))
        final hRunFinal
      apply VerifierConfiguration.initial_rawValue_none_of_ge
      rw [encodeInputWitness_length]
      omega
  have hEncLen : (encodeInputWitness input witness).length =
      2 * input.length + 1 + witness.length := encodeInputWitness_length _ _
  have hFlatLen :
      (M.flattenBitPathCertificate (M.encodePathCertificate cert)).length =
        witness.length := by
    rw [← hWitness]
  have hWitLen : witness.length =
      NTMActionBitBlock.width q g * cert.length := by
    rw [hWitness, NTM.flattenBitPathCertificate_length,
      NTM.encodePathCertificate_length]
  have hWidth := NTMActionBitBlock.width_ge_nine M
  obtain ⟨steps, fin, hRun2, hCtl, hSteps⟩ :=
    VerifierConfiguration.run_replayCertificate_accepts_bounded M
      ((input.length : Int) + 1) (by omega)
      (encodeInputWitness input witness).length cert.length cert
      (M.initialConfig input) final
      ((2 * input.length + 1 : Nat) : Int) cfinal
      hFinalPhase
      (hSim.trans hcState.symm)
      (by
        have hValue := congrArg Fin.val hOff
        simpa using hValue)
      (by
        rw [hNegFalse, hc0]
        first | done | decide)
      hFinalHead hFinalRawCursorUnique hFinalOriginUnique
      (by
        rw [hc0, Int.add_zero]
        exact hFinalWorkHeadUnique)
      hTrack
      (by omega)
      (by
        rw [hc0]
        omega)
      hRaw
      (by omega)
      (by rw [hc0]; simp)
      hReplay hAccepting
  refine ⟨n + steps, fin,
    VerifierConfiguration.run_chain M hRunFinal hRun2, hCtl, ?_⟩
  -- Arithmetic: write L for the encoded length, k for the certificate length.
  have hkLe : cert.length ≤ (encodeInputWitness input witness).length := by
    by_cases hk : cert.length = 0
    · omega
    · have hPos : 0 < cert.length := Nat.pos_of_ne_zero hk
      have : 1 * cert.length ≤ NTMActionBitBlock.width q g * cert.length :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  have hnLe : input.length ≤ (encodeInputWitness input witness).length := by
    omega
  have hkw : cert.length * NTMActionBitBlock.width q g ≤
      (encodeInputWitness input witness).length := by
    rw [Nat.mul_comm, ← hWitLen]
    omega
  have hX : input.length * (2 * (input.length - 1) + 7) ≤
      2 * ((encodeInputWitness input witness).length *
        (encodeInputWitness input witness).length) +
        7 * (encodeInputWitness input witness).length := by
    have h1 : input.length * (2 * (input.length - 1) + 7) ≤
        input.length * (2 * input.length + 7) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : input.length * (2 * input.length + 7) =
        2 * (input.length * input.length) + 7 * input.length := by ring
    have h3 : input.length * input.length ≤
        (encodeInputWitness input witness).length *
          (encodeInputWitness input witness).length :=
      Nat.mul_le_mul hnLe hnLe
    omega
  have hR : cert.length * (2 * (encodeInputWitness input witness).length +
        2 * cert.length + 2 * NTMActionBitBlock.width q g + 6) ≤
      4 * ((encodeInputWitness input witness).length *
        (encodeInputWitness input witness).length) +
        8 * (encodeInputWitness input witness).length := by
    have h1 : cert.length * (encodeInputWitness input witness).length ≤
        (encodeInputWitness input witness).length *
          (encodeInputWitness input witness).length :=
      Nat.mul_le_mul_right _ hkLe
    have h2 : cert.length * cert.length ≤
        (encodeInputWitness input witness).length *
          (encodeInputWitness input witness).length :=
      Nat.mul_le_mul hkLe hkLe
    have h3 : cert.length * (2 * (encodeInputWitness input witness).length +
          2 * cert.length + 2 * NTMActionBitBlock.width q g + 6) =
        2 * (cert.length * (encodeInputWitness input witness).length) +
          2 * (cert.length * cert.length) +
          2 * (cert.length * NTMActionBitBlock.width q g) +
          6 * cert.length := by ring
    omega
  rw [hn]
  omega

/--
Polynomial acceptance bound for the compiled one-tape machine: if the
certificate replay accepts, then after `6 L^2 + 20 L + 7` transitions, where
`L` is the length of the canonical input/witness string, the machine is in its
accepting state.
-/
theorem NTM.oneTapeVerifier_accepts_within_of_replay
    (M : NTM q g) (input witness : Input)
    (cert : NTMPathCertificate q g)
    (hWitness :
      witness = M.flattenBitPathCertificate (M.encodePathCertificate cert))
    (cfinal : Configuration q g)
    (hReplay : M.replayPathCertificate (M.initialConfig input) cert =
      some cfinal)
    (hAccepting : cfinal.state = M.acceptingState) :
    (run M.oneTapeVerifier
      (6 * ((encodeInputWitness input witness).length *
        (encodeInputWitness input witness).length) +
        20 * (encodeInputWitness input witness).length + 7)
      (initialConfiguration M.oneTapeVerifier
        (encodeInputWitness input witness))).state =
      M.oneTapeVerifier.acceptingState := by
  obtain ⟨steps, final, hRun, hCtl, hLe⟩ :=
    VerifierConfiguration.run_encodedInputWitness_replay_accepts_bounded M
      input witness cert hWitness cfinal hReplay hAccepting
  obtain ⟨d, hd⟩ : ∃ d,
      6 * ((encodeInputWitness input witness).length *
        (encodeInputWitness input witness).length) +
        20 * (encodeInputWitness input witness).length + 7 = steps + d :=
    ⟨6 * ((encodeInputWitness input witness).length *
        (encodeInputWitness input witness).length) +
        20 * (encodeInputWitness input witness).length + 7 - steps,
      by omega⟩
  rw [NTM.oneTapeVerifier_state_accepting_iff,
    NTM.oneTapeVerifier_run_from_input, hd,
    VerifierConfiguration.run_add_eq, hRun,
    VerifierConfiguration.run_eq_self_of_halted M final
      (Or.inl ((congrArg VerifierControlState.phase hCtl).trans
        (VerifierControlState.accepting_phase M))) d]
  exact hCtl

end RFTPvsNP
