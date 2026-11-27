import ComposeCheckZeroAttempt
import ComposeCheckZeroMassBridge

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot SpecAttemptPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open ComposeWidths35P ComposeFactor38P ComposeStop45P ComposeTerminal31P PrivacyGame
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

section Instance
variable {F E A B I : Type} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    {m nq : Nat} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E (SemanticChallenges22 F) 10 m nq)
    (cov : Prop) (clear : I → Prop) (W : I → Columns F 10)

set_option hygiene false in
local notation "S" => instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
  domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation

variable (valid_added : validSpend_added pivot base aSource bSource terminal bTyped issued cov clear W S rep
    (boundaryValue23 g rep) (fun z _ alpha => oracle23 g rep terminal z (alpha.map rep)))
    (total_added : allocation_total_added allocateWeights allocateEvaluation)
include valid_added total_added

/-- Actual instance23: no arithmetic check tag fires on ANY evaluator oracle.
The two allocations are explicitly total, independent of the witness. -/
theorem attempt_no_checked23 (H : Hash) (k : Nat) (store : Store)
    (tag : Terminal21) (checked : arithmeticClass31 tag) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal tag := by
  apply attempt_no_checked_of_arithmetic S rfl
  · exact helper_public_impossible23 pivot g layout rep pre index variant
  · intro ready lambda chi raw hh
    obtain ⟨hs,hp,hl⟩ := valid_added.padding_length ready lambda chi raw hh
    exact ⟨hs,hp,hl,valid_added.helper_total _ _ _ _ _ hh hp⟩
  · exact spend_boundary_pass valid_added (fun _ _ => rfl)
  · exact spend_terminal_pass valid_added (fun _ _ _ _ => rfl)
  · intro mat kappa
    simp only [instance23,arithmetic523,total_added.1 mat kappa,ite_true,ne_eq,reduceCtorEq,not_false_eq_true]
  · intro q
    simp only [instance23,arithmetic523,total_added.2 q,ite_true,ne_eq,reduceCtorEq,not_false_eq_true]
  · exact checked

/-- The binding self-check slot is ZERO under the explicitly ADDED spend
arithmetic premise and allocation_total_added. Pole mass is unchanged. -/
theorem checked_cut_mass_zero (store : Store) (sigma : ↥(sourceShared35 S store) → State) (j : Nat) :
    mass (uniform : Slice38 S store → ℚ) (CheckedCut45 S store sigma j) = 0 := by
  apply checked_cut_mass_zero_of_attempts S store sigma
  exact attempt_no_checked23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
    domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation aSource bSource bTyped
    issued cov clear W valid_added total_added

#print axioms attempt_no_checked23
#print axioms checked_cut_mass_zero
end Instance
end PTOP.ComposeCheckZero
end
