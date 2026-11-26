import ComposeCheckZeroValid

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

theorem helperPublic_terminal_impossible23 (H : Hash) (k : Nat) (store : Store) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal .helperPublic := by
  exact attempt_no_checked23 (valid_added := valid_added) (total_added := total_added)
    (H := H) (k := k) (store := store) (tag := .helperPublic) (checked := by trivial)

#print axioms helperPublic_terminal_impossible23

theorem padding_terminal_impossible23 (H : Hash) (k : Nat) (store : Store) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal .padding := by
  exact attempt_no_checked23 (valid_added := valid_added) (total_added := total_added)
    (H := H) (k := k) (store := store) (tag := .padding) (checked := by trivial)

#print axioms padding_terminal_impossible23

theorem helperLength_terminal_impossible23 (H : Hash) (k : Nat) (store : Store) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal .helperLength := by
  exact attempt_no_checked23 (valid_added := valid_added) (total_added := total_added)
    (H := H) (k := k) (store := store) (tag := .helperLength) (checked := by trivial)

#print axioms helperLength_terminal_impossible23

theorem helperSum_terminal_impossible23 (H : Hash) (k : Nat) (store : Store) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal .helperSum := by
  exact attempt_no_checked23 (valid_added := valid_added) (total_added := total_added)
    (H := H) (k := k) (store := store) (tag := .helperSum) (checked := by trivial)

#print axioms helperSum_terminal_impossible23

theorem terminal_terminal_impossible23 (H : Hash) (k : Nat) (store : Store) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal .terminal := by
  exact attempt_no_checked23 (valid_added := valid_added) (total_added := total_added)
    (H := H) (k := k) (store := store) (tag := .terminal) (checked := by trivial)

#print axioms terminal_terminal_impossible23

theorem weightsAllocation_terminal_impossible23 (H : Hash) (k : Nat) (store : Store) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal .weightsAllocation := by
  exact attempt_no_checked23 (valid_added := valid_added) (total_added := total_added)
    (H := H) (k := k) (store := store) (tag := .weightsAllocation) (checked := by trivial)

#print axioms weightsAllocation_terminal_impossible23

theorem evaluationAllocation_terminal_impossible23 (H : Hash) (k : Nat) (store : Store) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal .evaluationAllocation := by
  exact attempt_no_checked23 (valid_added := valid_added) (total_added := total_added)
    (H := H) (k := k) (store := store) (tag := .evaluationAllocation) (checked := by trivial)

#print axioms evaluationAllocation_terminal_impossible23

theorem boundary_terminal_impossible23 (r : Fin 10) (H : Hash) (k : Nat) (store : Store) :
    (eval H (attemptCode21 S k store)).2.outcome ≠ .terminal (.boundary r) := by
  exact attempt_no_checked23 (valid_added := valid_added) (total_added := total_added)
    (H := H) (k := k) (store := store) (tag := .boundary r) (checked := by trivial)

#print axioms boundary_terminal_impossible23
end Instance
end PTOP.ComposeCheckZero
end
