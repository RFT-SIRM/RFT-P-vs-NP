import Mathlib
import RFTPvsNP.Nondeterministic

namespace RFTPvsNP

/-- One local nondeterministic transition action. -/
abbrev NTMAction (q g : Nat) := Fin q × Fin g × Move

/--
A finite-alphabet path certificate: one symbol per time step.
The none symbol means that the branch has halted or is stuck and takes
the padding self-loop; some action selects a transition action.
-/
abbrev NTMPathCertificate (q g : Nat) :=
  List (Option (NTMAction q g))

/-- The certificate alphabet is finite for every fixed machine. -/
instance NTM.certificateSymbol_finite (q g : Nat) :
    Fintype (Option (NTMAction q g)) := inferInstance

/--
Validate one certificate symbol at one configuration.
A stop symbol is valid exactly for a terminal or stuck configuration.
A transition symbol is valid exactly when it occurs in the machine's
finite transition list at the current state and scanned tape symbol.
-/
def NTM.certificateStep (M : NTM q g)
    (cfg : Configuration q g) :
    Option (NTMAction q g) → Option (Configuration q g)
  | none =>
      if cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState then
        some cfg
      else
        match M.transition cfg.state (cfg.tape cfg.head) with
        | [] => some cfg
        | _ :: _ => none
  | some action =>
      if cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState then
        none
      else if action ∈ M.transition cfg.state (cfg.tape cfg.head) then
        some (applyAction cfg action.1 action.2.1 action.2.2)
      else
        none

/-- A valid certificate symbol always describes a genuine NTM successor. -/
theorem NTM.certificateStep_sound (M : NTM q g)
    (cfg : Configuration q g) (choice : Option (NTMAction q g))
    (next : Configuration q g)
    (hStep : M.certificateStep cfg choice = some next) :
    next ∈ M.nextConfigurations cfg := by
  cases choice with
  | none =>
      by_cases hTerminal :
          cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState
      · have hEq : cfg = next := by
          simpa [NTM.certificateStep, hTerminal] using hStep
        subst next
        simp [NTM.nextConfigurations, hTerminal]
      · cases hChoices : M.transition cfg.state (cfg.tape cfg.head) with
        | nil =>
            have hEq : cfg = next := by
              simpa [NTM.certificateStep, hTerminal, hChoices] using hStep
            subst next
            simp [NTM.nextConfigurations, hTerminal, hChoices]
        | cons action rest =>
            simp [NTM.certificateStep, hTerminal, hChoices] at hStep
  | some action =>
      by_cases hTerminal :
          cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState
      · simp [NTM.certificateStep, hTerminal] at hStep
      · cases hChoices : M.transition cfg.state (cfg.tape cfg.head) with
        | nil =>
            simp [NTM.certificateStep, hTerminal, hChoices] at hStep
        | cons first rest =>
            by_cases hMember : action ∈ first :: rest
            · have hEq :
                  applyAction cfg action.1 action.2.1 action.2.2 = next := by
                simpa [NTM.certificateStep, hTerminal, hChoices, hMember]
                  using hStep
              rw [← hEq]
              simp only [NTM.nextConfigurations, if_neg hTerminal, hChoices]
              exact List.mem_map.mpr ⟨action, hMember, rfl⟩
            · simp [NTM.certificateStep, hTerminal, hChoices, hMember] at hStep

/--
If a transition symbol successfully passes one certificate step, it is
nonterminal and belongs to the machine's transition list at the current
state and scanned tape symbol.
-/
theorem NTM.certificateStep_some_action_valid (M : NTM q g)
    (cfg : Configuration q g) (action : NTMAction q g)
    (next : Configuration q g)
    (hStep : M.certificateStep cfg (some action) = some next) :
    action ∈ M.transition cfg.state (cfg.tape cfg.head) ∧
      cfg.state ≠ M.acceptingState ∧
      cfg.state ≠ M.rejectingState := by
  by_cases hTerminal :
      cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState
  · simp [NTM.certificateStep, hTerminal] at hStep
  · have hNotAccepting : cfg.state ≠ M.acceptingState := by
      intro hAccepting
      exact hTerminal (Or.inl hAccepting)
    have hNotRejecting : cfg.state ≠ M.rejectingState := by
      intro hRejecting
      exact hTerminal (Or.inr hRejecting)
    cases hChoices : M.transition cfg.state (cfg.tape cfg.head) with
    | nil =>
        simp [NTM.certificateStep, hTerminal, hChoices] at hStep
    | cons first rest =>
        have hMember : action ∈ first :: rest := by
          by_contra hNotMember
          simp [NTM.certificateStep, hTerminal, hChoices, hNotMember] at hStep
        exact ⟨hMember, hNotAccepting, hNotRejecting⟩

/-- Every NTM successor can be represented by one path-certificate symbol. -/
theorem NTM.exists_certificateStep (M : NTM q g)
    (cfg next : Configuration q g)
    (hNext : next ∈ M.nextConfigurations cfg) :
    ∃ choice, M.certificateStep cfg choice = some next := by
  by_cases hTerminal :
      cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState
  · have hEq : next = cfg := by
      simpa [NTM.nextConfigurations, hTerminal] using hNext
    subst next
    exact ⟨none, by simp [NTM.certificateStep, hTerminal]⟩
  · cases hChoices : M.transition cfg.state (cfg.tape cfg.head) with
    | nil =>
        have hEq : next = cfg := by
          simpa [NTM.nextConfigurations, hTerminal, hChoices] using hNext
        subst next
        exact ⟨none, by simp [NTM.certificateStep, hTerminal, hChoices]⟩
    | cons first rest =>
        have hMapped :
            next ∈ (first :: rest).map
              (fun action => applyAction cfg action.1 action.2.1 action.2.2) := by
          simpa [NTM.nextConfigurations, hTerminal, hChoices] using hNext
        obtain ⟨action, hMember, hAction⟩ := List.mem_map.mp hMapped
        refine ⟨some action, ?_⟩
        rw [← hAction]
        simp [NTM.certificateStep, hTerminal, hChoices, hMember]

/-- Replay a finite path certificate deterministically. -/
def NTM.replayPathCertificate (M : NTM q g)
    (cfg : Configuration q g) :
    NTMPathCertificate q g → Option (Configuration q g)
  | [] => some cfg
  | choice :: rest =>
      match M.certificateStep cfg choice with
      | none => none
      | some next => M.replayPathCertificate next rest

/--
A successfully replayed nonempty path certificate whose first symbol is a
transition action proves that this exact action is enabled at the initial
configuration of the replay. Later certificate symbols cannot compensate
for an invalid first action.
-/
theorem NTM.replayPathCertificate_cons_some_action_valid (M : NTM q g)
    (cfg : Configuration q g) (action : NTMAction q g)
    (rest : NTMPathCertificate q g) (final : Configuration q g)
    (hReplay :
      M.replayPathCertificate cfg (some action :: rest) = some final) :
    action ∈ M.transition cfg.state (cfg.tape cfg.head) ∧
      cfg.state ≠ M.acceptingState ∧
      cfg.state ≠ M.rejectingState := by
  change
    (match M.certificateStep cfg (some action) with
    | none => none
    | some next => M.replayPathCertificate next rest) = some final
    at hReplay
  cases hStep : M.certificateStep cfg (some action) with
  | none =>
      simp [hStep] at hReplay
  | some next =>
      have hActionValid :=
        M.certificateStep_some_action_valid cfg action next hStep
      exact hActionValid

/--
A stop symbol is successful only at a terminal state or at a nonterminal
configuration with no outgoing transition. In every successful case it
leaves the NTM configuration unchanged.
-/
theorem NTM.certificateStep_none_valid (M : NTM q g)
    (cfg next : Configuration q g)
    (hStep : M.certificateStep cfg none = some next) :
    next = cfg ∧
      (cfg.state = M.acceptingState ∨
        cfg.state = M.rejectingState ∨
        M.transition cfg.state (cfg.tape cfg.head) = []) := by
  by_cases hTerminal :
      cfg.state = M.acceptingState ∨ cfg.state = M.rejectingState
  · have hEq : cfg = next := by
      simpa [NTM.certificateStep, hTerminal] using hStep
    rcases hTerminal with hAccept | hReject
    · exact ⟨hEq.symm, Or.inl hAccept⟩
    · exact ⟨hEq.symm, Or.inr (Or.inl hReject)⟩
  · cases hChoices : M.transition cfg.state (cfg.tape cfg.head) with
    | nil =>
        have hEq : cfg = next := by
          simpa [NTM.certificateStep, hTerminal, hChoices] using hStep
        exact ⟨hEq.symm, Or.inr (Or.inr hChoices)⟩
    | cons first rest =>
        simp [NTM.certificateStep, hTerminal, hChoices] at hStep

/--
A successfully replayed certificate whose first symbol is a stop symbol
must start at a terminal or transitionless NTM configuration.
-/
theorem NTM.replayPathCertificate_cons_none_valid (M : NTM q g)
    (cfg : Configuration q g) (rest : NTMPathCertificate q g)
    (final : Configuration q g)
    (hReplay :
      M.replayPathCertificate cfg (none :: rest) = some final) :
    cfg.state = M.acceptingState ∨
      cfg.state = M.rejectingState ∨
      M.transition cfg.state (cfg.tape cfg.head) = [] := by
  change
    (match M.certificateStep cfg none with
    | none => none
    | some next => M.replayPathCertificate next rest) = some final
    at hReplay
  cases hStep : M.certificateStep cfg none with
  | none =>
      simp [hStep] at hReplay
  | some next =>
      exact (M.certificateStep_none_valid cfg next hStep).2

/--
A typed path certificate beginning with a stop symbol can replay only when
the initial NTM configuration is accepting, rejecting, or transitionless.
-/
theorem NTM.verifyPathCertificate_firstStop_valid
    (M : NTM q g) (input : Input)
    (rest : NTMPathCertificate q g)
    (hVerify :
      M.verifyPathCertificate input (none :: rest) = true) :
    (M.initialConfig input).state = M.acceptingState ∨
      (M.initialConfig input).state = M.rejectingState ∨
      M.transition (M.initialConfig input).state
        ((M.initialConfig input).tape (M.initialConfig input).head) = [] := by
  unfold NTM.verifyPathCertificate at hVerify
  cases hReplay :
      M.replayPathCertificate (M.initialConfig input) (none :: rest) with
  | none =>
      simp [hReplay] at hVerify
  | some final =>
      exact M.replayPathCertificate_cons_none_valid
        (M.initialConfig input) rest final hReplay

/--
A successfully replayed certificate yields a genuine NTM path.
The number of certificate symbols is exactly the number of transitions.
-/
theorem NTM.replayPathCertificate_sound (M : NTM q g)
    (cfg : Configuration q g)
    (certificate : NTMPathCertificate q g)
    (final : Configuration q g)
    (hReplay : M.replayPathCertificate cfg certificate = some final) :
    ∃ steps, NTMPath M steps cfg final ∧ certificate.length = steps := by
  induction certificate generalizing cfg with
  | nil =>
      simp [NTM.replayPathCertificate] at hReplay
      subst final
      exact ⟨0, NTMPath.zero cfg, rfl⟩
  | cons choice rest ih =>
      change
        (match M.certificateStep cfg choice with
        | none => none
        | some next => M.replayPathCertificate next rest) = some final
        at hReplay
      cases hStep : M.certificateStep cfg choice with
      | none =>
          simp [hStep] at hReplay
      | some next =>
          have hTail : M.replayPathCertificate next rest = some final := by
            simpa [hStep] using hReplay
          obtain ⟨steps, hPath, hLength⟩ := ih next hTail
          have hNext := M.certificateStep_sound cfg choice next hStep
          refine ⟨steps + 1, NTMPath.succ hNext hPath, ?_⟩
          simp [hLength]

/--
Every finite NTM path has a certificate with exactly one finite-alphabet
symbol per transition, and deterministic replay reaches its endpoint.
-/
theorem NTMPath.exists_pathCertificate (M : NTM q g)
    {steps : Nat} {cfg final : Configuration q g}
    (hPath : NTMPath M steps cfg final) :
    ∃ certificate : NTMPathCertificate q g,
      certificate.length = steps ∧
        M.replayPathCertificate cfg certificate = some final := by
  induction hPath with
  | zero cfg =>
      exact ⟨[], rfl, rfl⟩
  | @succ steps cfg next final hNext hRest ih =>
      obtain ⟨restCertificate, hLength, hReplay⟩ := ih
      obtain ⟨choice, hStep⟩ := M.exists_certificateStep cfg next hNext
      refine ⟨choice :: restCertificate, ?_, ?_⟩
      · simp [hLength]
      · simp [NTM.replayPathCertificate, hStep, hReplay]

/-- A deterministic replay procedure for a finite path certificate. -/
def NTM.verifyPathCertificate (M : NTM q g)
    (input : Input) (certificate : NTMPathCertificate q g) : Bool :=
  match M.replayPathCertificate (M.initialConfig input) certificate with
  | none => false
  | some final => decide (final.state = M.acceptingState)

/--
An input has an accepting NTM path of exactly the given length iff it has
a finite-alphabet path certificate of that length accepted by deterministic
replay.
-/
theorem NTM.acceptingPath_iff_verifyPathCertificate (M : NTM q g)
    (input : Input) (steps : Nat) :
    (∃ final,
      NTMPath M steps (M.initialConfig input) final ∧
        final.state = M.acceptingState) ↔
    ∃ certificate : NTMPathCertificate q g,
      certificate.length = steps ∧
        M.verifyPathCertificate input certificate = true := by
  constructor
  · rintro ⟨final, hPath, hAccept⟩
    obtain ⟨certificate, hLength, hReplay⟩ :=
      NTMPath.exists_pathCertificate M hPath
    refine ⟨certificate, hLength, ?_⟩
    simp [NTM.verifyPathCertificate, hReplay, hAccept]
  · rintro ⟨certificate, hLength, hVerify⟩
    cases hReplay :
        M.replayPathCertificate (M.initialConfig input) certificate with
    | none =>
        simp [NTM.verifyPathCertificate, hReplay] at hVerify
    | some final =>
        have hAccept : final.state = M.acceptingState := by
          have hDecide :
              decide (final.state = M.acceptingState) = true := by
            simpa [NTM.verifyPathCertificate, hReplay] using hVerify
          exact of_decide_eq_true hDecide
        obtain ⟨pathSteps, hPath, hCertLength⟩ :=
          NTM.replayPathCertificate_sound M
            (M.initialConfig input) certificate final hReplay
        have hSteps : pathSteps = steps :=
          hCertLength.symm.trans hLength
        rw [hSteps] at hPath
        exact ⟨final, hPath, hAccept⟩

/--
For an NTM decider, language membership is equivalent to existence of an
accepted path certificate of the exact polynomial time-bound length.
-/
theorem NTMDecidesWithin.acceptingCertificate_iff
    (M : NTM q g) (L : Language) (time : Nat → Nat)
    (hDecides : NTMDecidesWithin M L time) (input : Input) :
    L input ↔
      ∃ certificate : NTMPathCertificate q g,
        certificate.length = time input.length ∧
          M.verifyPathCertificate input certificate = true := by
  exact (hDecides input).2.trans
    (NTM.acceptingPath_iff_verifyPathCertificate M input (time input.length))

/--
For a polynomial-time NTM decider, every accepted input has a path
certificate whose number of finite-alphabet symbols is polynomially bounded.
This is a symbol-count bound, not yet a bit-level Turing-verifier runtime theorem.
-/
theorem NTMDecidesWithin.exists_polynomial_certificate
    (M : NTM q g) (L : Language) (time : Nat → Nat)
    (hPolynomial : IsPolynomialTimeBound time)
    (hDecides : NTMDecidesWithin M L time)
    (input : Input) (hMem : L input) :
    ∃ certificate : NTMPathCertificate q g,
      ∃ c k : Nat,
        certificate.length ≤ c * (input.length + 1) ^ k ∧
          M.verifyPathCertificate input certificate = true := by
  obtain ⟨c, k, hPositive, hBound⟩ := hPolynomial
  obtain ⟨certificate, hLength, hVerify⟩ :=
    (NTMDecidesWithin.acceptingCertificate_iff M L time hDecides input).mp hMem
  refine ⟨certificate, c, k, ?_, hVerify⟩
  calc
    certificate.length = time input.length := hLength
    _ ≤ c * (input.length + 1) ^ k := hBound input.length

end RFTPvsNP
