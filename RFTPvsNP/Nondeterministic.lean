import Mathlib
import RFTPvsNP.Machine

namespace RFTPvsNP

/--
A finitely branching nondeterministic one-tape Turing machine.
Its tape, state space, alphabet, input convention, and terminal states
match the deterministic model. Each state/symbol pair has a finite list
of possible transition actions.
-/
structure NTM (q g : Nat) where
  alphabetLowerBound : 3 ≤ g
  initialState : Fin q
  acceptingState : Fin q
  rejectingState : Fin q
  terminalStatesDistinct : acceptingState ≠ rejectingState
  transition : Fin q → Fin g → List (Fin q × Fin g × Move)

/-- The deterministic shell supplies the shared binary input encoding. -/
def NTM.asDTM (M : NTM q g) : DTM q g where
  alphabetLowerBound := M.alphabetLowerBound
  initialState := M.initialState
  acceptingState := M.acceptingState
  rejectingState := M.rejectingState
  terminalStatesDistinct := M.terminalStatesDistinct
  transition := fun state symbol => (M.transition state symbol).head?

/-- Initial configuration for a nondeterministic machine. -/
def NTM.initialConfig (M : NTM q g) (input : Input) :
    Configuration q g :=
  initialConfigurationFrom M.alphabetLowerBound M.initialState input

/--
Possible one-step successors. Terminal and stuck configurations have a
self-loop: this pads shorter halting paths to an exact common time bound.
A stuck nonterminal path remains nonterminal and is therefore rejected
by the all-paths-halting condition in NTMDecidesWithin.
-/
def NTM.nextConfigurations (M : NTM q g)
    (cfg : Configuration q g) : List (Configuration q g) :=
  if cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState then
    [cfg]
  else
    match M.transition cfg.state (cfg.tape cfg.head) with
    | [] => [cfg]
    | choices =>
        choices.map fun (nextState, writtenSymbol, movement) =>
          applyAction cfg nextState writtenSymbol movement

/-- Every configuration has at least one successor, so finite paths can be padded. -/
theorem NTM.nextConfigurations_nonempty (M : NTM q g)
    (cfg : Configuration q g) :
    ∃ next, next ∈ M.nextConfigurations cfg := by
  by_cases hTerminal :
      cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState
  · exact ⟨cfg, by simp [NTM.nextConfigurations, hTerminal]⟩
  · cases hChoices :
      M.transition cfg.state (cfg.tape cfg.head) with
    | nil =>
        exact ⟨cfg, by simp [NTM.nextConfigurations, hTerminal, hChoices]⟩
    | cons choice rest =>
        refine ⟨applyAction cfg choice.1 choice.2.1 choice.2.2, ?_⟩
        simp [NTM.nextConfigurations, hTerminal, hChoices]

/--
One NTM transition changes the head position by at most one tape cell.
Terminal and stuck configurations use a self-loop and therefore satisfy
the same bound.
-/
theorem NTM.nextConfigurations_head_bounds (M : NTM q g)
    (cfg next : Configuration q g)
    (hNext : next ∈ M.nextConfigurations cfg) :
    cfg.head - 1 ≤ next.head ∧ next.head ≤ cfg.head + 1 := by
  by_cases hTerminal :
      cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState
  · have hEq : next = cfg := by
      simpa [NTM.nextConfigurations, hTerminal] using hNext
    subst next
    constructor <;> omega
  · cases hChoices : M.transition cfg.state (cfg.tape cfg.head) with
    | nil =>
        have hEq : next = cfg := by
          simpa [NTM.nextConfigurations, hTerminal, hChoices] using hNext
        subst next
        constructor <;> omega
    | cons first rest =>
        have hMapped :
            next ∈ (first :: rest).map
              (fun action => applyAction cfg action.1 action.2.1 action.2.2) := by
          simpa [NTM.nextConfigurations, hTerminal, hChoices] using hNext
        obtain ⟨action, hMember, hAction⟩ := List.mem_map.mp hMapped
        subst next
        rcases action with ⟨nextState, writtenSymbol, movement⟩
        cases movement <;> simp [applyAction, moveHead] <;> omega

/--
An exact-length computation path. A path step chooses one member of the
finite successor list. Self-loops at terminal/stuck configurations allow
shorter computations to be represented at a common bounded length.
-/
inductive NTMPath (M : NTM q g) :
    Nat → Configuration q g → Configuration q g → Prop where
  | zero (cfg : Configuration q g) :
      NTMPath M 0 cfg cfg
  | succ {steps : Nat} {cfg next final : Configuration q g}
      (hNext : next ∈ M.nextConfigurations cfg)
      (hRest : NTMPath M steps next final) :
      NTMPath M (Nat.succ steps) cfg final

/--
Along a path of t NTM transitions, the head is at most t cells from its
starting position in either direction.
-/
theorem NTMPath.head_bounds (M : NTM q g)
    {steps : Nat} {cfg final : Configuration q g}
    (hPath : NTMPath M steps cfg final) :
    cfg.head - steps ≤ final.head ∧ final.head ≤ cfg.head + steps := by
  induction hPath with
  | zero cfg =>
      simp
  | @succ steps cfg next final hNext hRest ih =>
      obtain ⟨hStepLower, hStepUpper⟩ :=
        M.nextConfigurations_head_bounds cfg next hNext
      obtain ⟨hRestLower, hRestUpper⟩ := ih
      constructor <;> omega

/-- For every finite budget, at least one path of exactly that length exists. -/
theorem NTM.exists_path (M : NTM q g) :
    ∀ (steps : Nat) (cfg : Configuration q g),
      ∃ final, NTMPath M steps cfg final := by
  intro steps
  induction steps with
  | zero =>
      intro cfg
      exact ⟨cfg, NTMPath.zero cfg⟩
  | succ steps ih =>
      intro cfg
      rcases M.nextConfigurations_nonempty cfg with ⟨next, hNext⟩
      rcases ih next with ⟨final, hRest⟩
      exact ⟨final, NTMPath.succ hNext hRest⟩

/--
A configuration is halting for an NTM if it is in an explicit terminal
state or has no available transition. A dead-end nonterminal configuration
is an implicit rejecting halt, as in the standard NTM convention.
-/
def NTM.IsHaltingConfiguration (M : NTM q g)
    (cfg : Configuration q g) : Prop :=
  IsTerminalState M.asDTM cfg.state ∨
    M.transition cfg.state (cfg.tape cfg.head) = []

theorem NTM.stuck_is_halting (M : NTM q g)
    (cfg : Configuration q g)
    (h : M.transition cfg.state (cfg.tape cfg.head) = []) :
    M.IsHaltingConfiguration cfg :=
  Or.inr h

/--
A nondeterministic machine decides a language within a time function when:
(1) every computation path of the given length ends in an explicit
    accept/reject state or at a dead end (an implicit rejecting halt);
(2) an input belongs to the language exactly when at least one path ends
    in the accepting state.
Terminal and dead-end self-loops pad shorter paths to the common bound.
-/
def NTMDecidesWithin (M : NTM q g) (L : Language)
    (time : Nat → Nat) : Prop :=
  ∀ input,
    (∀ final,
      NTMPath M (time input.length) (M.initialConfig input) final →
        M.IsHaltingConfiguration final) ∧
    (L input ↔
      ∃ final,
        NTMPath M (time input.length) (M.initialConfig input) final ∧
          final.state = M.acceptingState)

/-- Nondeterministic polynomial-time languages in the selected machine model. -/
def InNP (L : Language) : Prop :=
  ∃ (q g : Nat) (M : NTM q g) (time : Nat → Nat),
    IsPolynomialTimeBound time ∧ NTMDecidesWithin M L time

/-- The nondeterministic polynomial-time class as a set of languages. -/
def NP : Set Language := { L | InNP L }

@[simp]
theorem mem_NP_iff (L : Language) : L ∈ NP ↔ InNP L := Iff.rfl

end RFTPvsNP
