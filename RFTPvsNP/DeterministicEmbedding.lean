import Mathlib
import RFTPvsNP.Nondeterministic

namespace RFTPvsNP

/-- Interpret a deterministic transition table as a singleton-branch NTM. -/
def DTM.asNTM (M : DTM q g) : NTM q g where
  alphabetLowerBound := M.alphabetLowerBound
  initialState := M.initialState
  acceptingState := M.acceptingState
  rejectingState := M.rejectingState
  terminalStatesDistinct := M.terminalStatesDistinct
  transition := fun state symbol =>
    match M.transition state symbol with
    | none => []
    | some action => [action]

/-- Totalize a deterministic step by stuttering when it has no successor. -/
def DTM.totalStep (M : DTM q g) (cfg : Configuration q g) :
    Configuration q g :=
  match step M cfg with
  | none => cfg
  | some next => next

/-- The NTM embedding has exactly one successor, including terminal stutters. -/
theorem DTM.asNTM_nextConfigurations (M : DTM q g)
    (cfg : Configuration q g) :
    (M.asNTM).nextConfigurations cfg = [M.totalStep cfg] := by
  by_cases hTerminal :
      cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState
  · simp [NTM.nextConfigurations, DTM.asNTM, DTM.totalStep, step, hTerminal]
  · cases hTransition : M.transition cfg.state (cfg.tape cfg.head) with
    | none =>
        simp [NTM.nextConfigurations, DTM.asNTM, DTM.totalStep,
          step, hTerminal, hTransition]
    | some action =>
        rcases action with ⟨nextState, writtenSymbol, movement⟩
        simp [NTM.nextConfigurations, DTM.asNTM, DTM.totalStep,
          step, hTerminal, hTransition, applyAction]

/-- A configuration with no DTM successor remains fixed for every budget. -/
theorem DTM.run_stays_stuck (M : DTM q g)
    (cfg : Configuration q g) (hStep : step M cfg = none) :
    ∀ steps, run M steps cfg = cfg := by
  intro steps
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simp [run, hStep, ih]

/-- One bounded DTM step is the same as its totalized successor step. -/
theorem DTM.run_succ_eq_totalStep (M : DTM q g)
    (steps : Nat) (cfg : Configuration q g) :
    run M (Nat.succ steps) cfg = run M steps (M.totalStep cfg) := by
  cases hStep : step M cfg with
  | none =>
      simp [run, DTM.totalStep, hStep,
        DTM.run_stays_stuck M cfg hStep steps]
  | some next =>
      simp [run, DTM.totalStep, hStep]

/-- The NTM paths of a deterministic embedding have exactly the DTM endpoint. -/
theorem NTMPath.final_eq_dtmRun (M : DTM q g)
    {steps : Nat} {cfg final : Configuration q g}
    (hPath : NTMPath M.asNTM steps cfg final) :
    final = run M steps cfg := by
  induction hPath with
  | zero cfg =>
      rfl
  | @succ steps cfg next final hNext hRest ih =>
      have hNextEq : next = M.totalStep cfg := by
        simpa [DTM.asNTM_nextConfigurations] using hNext
      subst next
      rw [DTM.run_succ_eq_totalStep]
      exact ih

/-- The initial tape encoding is unchanged by embedding a DTM as an NTM. -/
theorem DTM.asNTM_initialConfig (M : DTM q g) (input : Input) :
    M.asNTM.initialConfig input = RFTPvsNP.initialConfiguration M input := by
  rfl

/--
A deterministic polynomial-time decider is also an NP decider:
its nondeterministic embedding has exactly one computation path.
-/
theorem DTM.decidesWithin_asNTM (M : DTM q g) (L : Language)
    (time : Nat → Nat) (hDecides : DecidesWithin M L time) :
    NTMDecidesWithin M.asNTM L time := by
  intro input
  let finalConfig := runFromInput M input (time input.length)
  have hDeterministic :
      IsTerminalState M finalConfig.state ∧
        (finalConfig.state = M.acceptingState ↔ L input) := by
    simpa [finalConfig, DecidesWithin] using hDecides input
  have hPathRun :
      ∀ final,
        NTMPath M.asNTM (time input.length)
          (M.asNTM.initialConfig input) final →
        final = finalConfig := by
    intro final hPath
    have hRun := NTMPath.final_eq_dtmRun M hPath
    rw [DTM.asNTM_initialConfig] at hRun
    simpa [finalConfig, runFromInput] using hRun
  refine ⟨?_, ?_⟩
  · intro final hPath
    have hEq := hPathRun final hPath
    change M.asNTM.IsHaltingConfiguration final
    rw [hEq]
    exact Or.inl hDeterministic.1
  · constructor
    · intro hLanguage
      rcases NTM.exists_path M.asNTM (time input.length)
          (M.asNTM.initialConfig input) with ⟨final, hPath⟩
      refine ⟨final, hPath, ?_⟩
      have hEq := hPathRun final hPath
      change final.state = M.acceptingState
      rw [hEq]
      exact hDeterministic.2.mpr hLanguage
    · rintro ⟨final, hPath, hAccept⟩
      have hEq := hPathRun final hPath
      change final.state = M.acceptingState at hAccept
      rw [hEq] at hAccept
      exact hDeterministic.2.mp hAccept

/-- Every deterministic polynomial-time language belongs to NP. -/
theorem P_subset_NP : P ⊆ NP := by
  intro L hL
  change InP L at hL
  rcases hL with ⟨q, g, M, time, hPolynomial, hDecides⟩
  change InNP L
  exact ⟨q, g, M.asNTM, time, hPolynomial,
    DTM.decidesWithin_asNTM M L time hDecides⟩

end RFTPvsNP
