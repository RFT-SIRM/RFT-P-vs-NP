import Mathlib
import RFTPvsNP.Basic

namespace RFTPvsNP

/-- Head movement in the one-tape machine model. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/--
A deterministic one-tape Turing machine.
The state space is Fin q and the tape alphabet is Fin g.
Three alphabet symbols are reserved for blank, input zero, and input one.
The transition function is partial and deterministic.
-/
structure DTM (q g : Nat) where
  alphabetLowerBound : 3 ≤ g
  initialState : Fin q
  acceptingState : Fin q
  rejectingState : Fin q
  terminalStatesDistinct : acceptingState ≠ rejectingState
  transition :
    Fin q → Fin g → Option (Fin q × Fin g × Move)

/-- Symbol zero is reserved for the blank tape cell. -/
def blankSymbol (M : DTM q g) : Fin g :=
  ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) M.alphabetLowerBound⟩

/-- Symbol one encodes an input bit equal to false. -/
def zeroSymbol (M : DTM q g) : Fin g :=
  ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) M.alphabetLowerBound⟩

/-- Symbol two encodes an input bit equal to true. -/
def oneSymbol (M : DTM q g) : Fin g :=
  ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) M.alphabetLowerBound⟩

@[simp]
theorem blankSymbol_val (M : DTM q g) : (blankSymbol M).val = 0 := rfl

@[simp]
theorem zeroSymbol_val (M : DTM q g) : (zeroSymbol M).val = 1 := rfl

@[simp]
theorem oneSymbol_val (M : DTM q g) : (oneSymbol M).val = 2 := rfl

/-- The fixed binary-input encoding into the machine alphabet. -/
def encodeBit (M : DTM q g) : Bool → Fin g
  | false => zeroSymbol M
  | true => oneSymbol M

/-- A tape is indexed by all integer positions, in both directions. -/
abbrev Tape (g : Nat) := Int → Fin g

/-- A machine configuration consists of a state, head position, and tape. -/
structure Configuration (q g : Nat) where
  state : Fin q
  head : Int
  tape : Tape g

/-- The initial tape contains the input from position zero onward. -/
def initialConfiguration (M : DTM q g) (input : Input) :
    Configuration q g :=
  { state := M.initialState
    head := 0
    tape := fun position =>
      if 0 ≤ position then
        match input[position.toNat]? with
        | some bit => encodeBit M bit
        | none => blankSymbol M
      else
        blankSymbol M }

@[simp]
theorem initialConfiguration_state (M : DTM q g) (input : Input) :
    (initialConfiguration M input).state = M.initialState := rfl

@[simp]
theorem initialConfiguration_head (M : DTM q g) (input : Input) :
    (initialConfiguration M input).head = 0 := rfl

/-- Move the tape head by one cell, or leave it in place. -/
def moveHead (position : Int) : Move → Int
  | .left => position - 1
  | .stay => position
  | .right => position + 1

/-- Apply one transition action to a configuration. -/
def applyAction (cfg : Configuration q g) (nextState : Fin q)
    (writtenSymbol : Fin g) (movement : Move) :
    Configuration q g :=
  { state := nextState
    head := moveHead cfg.head movement
    tape := fun position =>
      if position = cfg.head then writtenSymbol else cfg.tape position }

@[simp]
theorem applyAction_writes_head (cfg : Configuration q g)
    (nextState : Fin q) (writtenSymbol : Fin g) (movement : Move) :
    (applyAction cfg nextState writtenSymbol movement).tape cfg.head =
      writtenSymbol := by
  simp [applyAction]

theorem applyAction_preserves_other_cells (cfg : Configuration q g)
    (nextState : Fin q) (writtenSymbol : Fin g) (movement : Move)
    (position : Int) (h : position ≠ cfg.head) :
    (applyAction cfg nextState writtenSymbol movement).tape position =
      cfg.tape position := by
  simp [applyAction, h]

@[simp]
theorem applyAction_moves_head (cfg : Configuration q g)
    (nextState : Fin q) (writtenSymbol : Fin g) (movement : Move) :
    (applyAction cfg nextState writtenSymbol movement).head =
      moveHead cfg.head movement := rfl

/-- Accepting and rejecting states are the two terminal states. -/
def IsTerminalState (M : DTM q g) (state : Fin q) : Prop :=
  state = M.acceptingState ∨ state = M.rejectingState

/-- One deterministic transition, with terminal states frozen. -/
def step (M : DTM q g) (cfg : Configuration q g) :
    Option (Configuration q g) :=
  if cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState then
    none
  else
    match M.transition cfg.state (cfg.tape cfg.head) with
    | none => none
    | some (nextState, writtenSymbol, movement) =>
        some (applyAction cfg nextState writtenSymbol movement)

theorem step_eq_none_of_terminal (M : DTM q g)
    (cfg : Configuration q g)
    (h : IsTerminalState M cfg.state) :
    step M cfg = none := by
  change cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState at h
  rcases h with hAccept | hReject
  · simp [step, hAccept]
  · simp [step, hReject]

/--
Run for at most the requested number of transitions. Once a terminal
state or a state with no transition is reached, the configuration stays
fixed for the remaining bounded steps.
-/
def run (M : DTM q g) : Nat → Configuration q g → Configuration q g
  | 0, cfg => cfg
  | Nat.succ steps, cfg =>
      match step M cfg with
      | none => cfg
      | some next => run M steps next

theorem run_stays_terminal (M : DTM q g)
    (cfg : Configuration q g)
    (h : IsTerminalState M cfg.state) (steps : Nat) :
    run M steps cfg = cfg := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simp [run, step_eq_none_of_terminal M cfg h]

/-- Run a machine on an input for a specified transition budget. -/
def runFromInput (M : DTM q g) (input : Input) (steps : Nat) :
    Configuration q g :=
  run M steps (initialConfiguration M input)

/-- A time bound is polynomially dominated by c(n+1)^k, with c positive. -/
def IsPolynomialTimeBound (time : Nat → Nat) : Prop :=
  ∃ c k : Nat, 0 < c ∧ ∀ n, time n ≤ c * (n + 1) ^ k

/--
A machine decides a language within a time function when every input
reaches an accept or reject state by the end of the budget, with correct
acceptance semantics.
-/
def DecidesWithin (M : DTM q g) (L : Language)
    (time : Nat → Nat) : Prop :=
  ∀ input,
    let finalConfig := runFromInput M input (time input.length)
    IsTerminalState M finalConfig.state ∧
      (finalConfig.state = M.acceptingState ↔ L input)

/-- The deterministic polynomial-time languages for this fixed model. -/
def InP (L : Language) : Prop :=
  ∃ (q g : Nat) (M : DTM q g) (time : Nat → Nat),
    IsPolynomialTimeBound time ∧ DecidesWithin M L time

/-- The class P as a set of decision languages over finite binary strings. -/
def P : Set Language := { L | InP L }

@[simp]
theorem mem_P_iff (L : Language) : L ∈ P ↔ InP L := Iff.rfl

end RFTPvsNP
