import ComposeCheckZeroCore

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.ComposeWidths35P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor38P PTOP.ComposeStop45P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open PTOP.PrivacyGame
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Transfer a universal native-attempt theorem to the binding independent
role execution. This does not need a collision-free assumption. -/
theorem ia_no_checked_of_attempts {Z D : Type} (s : CallInputs21 Z D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (attempts_added : ∀ (H : Hash) (k : Nat) (st : Store) (tag : Terminal21), arithmeticClass31 tag →
      (eval H (attemptCode21 s k st)).2.outcome ≠ .terminal tag)
    (rho : PTOP.ComposeFactor33P.Occurrence33 → State) (k : Nat) (st : Store)
    (tag : Terminal21) (checked : arithmeticClass31 tag) :
    (iaOut38 s store sigma rho k st).outcome ≠ .terminal tag := by
  unfold iaOut38
  cases h : iaRun38 s store sigma rho k st with
  | none => simp
  | some res =>
    dsimp only
    have he := (attempt_out38 s store sigma (fun _ ra => rho ra) 28423216 0 k st
      (fun _ => none) res (by intro a ha v hv; cases hv) h).1
    rw [he]
    exact attempts_added _ k st tag checked

 theorem checked_cut_mass_zero_of_attempts {Z D : Type} (s : CallInputs21 Z D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (attempts_added : ∀ (H : Hash) (k : Nat) (st : Store) (tag : Terminal21), arithmeticClass31 tag →
      (eval H (attemptCode21 s k st)).2.outcome ≠ .terminal tag)
    (j : Nat) : mass (uniform : Slice38 s store → ℚ) (CheckedCut45 s store sigma j) = 0 := by
  apply (mass_uniform_zero_iff _).2
  intro x hx
  obtain ⟨tag,checked,he⟩ := hx
  exact ia_no_checked_of_attempts s store sigma attempts_added _ j _ tag checked he

#print axioms ia_no_checked_of_attempts
#print axioms checked_cut_mass_zero_of_attempts
end PTOP.ComposeCheckZero
end
