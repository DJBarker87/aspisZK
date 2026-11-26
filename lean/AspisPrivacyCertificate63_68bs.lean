import AspisPrivacyCertificate63_68bo

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open AspisV8R19.OracleProgramOps

open PTOP.ComposeArithmetic24P

/-- A reached accepted scanner receipt in the original opening forces its
success cut. Early variant/allocation exits have no receipt; the exhausted
branch cannot carry an accepted receipt. -/
theorem opening_accepted_cut68 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (variant : Fin 256) (st : State) (attempt : Nat)
    (ctx : Context) (seed : State) (qr : QueryReceipt5) (positions : List Nat) (selected : State)
    (queries_added : (eval H (openingCode a m x variant st attempt ctx seed)).2.queries = some qr)
    (accepted_added : qr.outcome = .accepted positions selected) :
    (eval H (openingCode a m x variant st attempt ctx seed)).2.cut = .success := by
  rw [openingCode_eval] at queries_added ⊢
  unfold closedOpening6 at queries_added ⊢
  split at queries_added
  · simp only [emptyOpening6,reduceCtorEq] at queries_added
  · rename_i supported_added
    rw [if_neg supported_added]
    dsimp only at queries_added ⊢
    split at queries_added
    · simp only [emptyOpening6,reduceCtorEq] at queries_added
    · rename_i w weights_added
      split at queries_added
      · simp only [emptyOpening6,reduceCtorEq] at queries_added
      · rename_i word evaluation_added
        split at queries_added
        · rename_i qs exhausted_added
          simp only [Option.some.injEq] at queries_added
          rw [← queries_added,exhausted_added] at accepted_added
          contradiction
        · rename_i qs final accepted_outcome_added
          rfl

#print axioms opening_accepted_cut68
end PTOP.AspisPrivacyCertificate62
