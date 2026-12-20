import E2EHarvestRichTransfer
import E2EHarvestRichExact
import E2EHarvestRichCampaign
set_option autoImplicit false
noncomputable section

namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2


open AspisE2E.DriverReplay (Tape quotaFinish)
open AspisE2E.HarvestCache (pick offered openedZero)
open AspisE2E.CampaignConservation AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound


namespace Rich
open AspisE2E.PortH.G1 AspisBlitzRustAlloc AspisBlitzRustClean AspisBlitzRustConv
open AspisBlitzRustConvW15 (callerFilter2)
open AspisE2E.AsmGlue.Custody (shadow_reply_eq')
attribute [local instance] Classical.propDecidable
variable {S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (Q B : Nat)

def exposure : Finset Bytes :=
  let a := live flow pad n s (Q+11*B)
  let V := paddedModelF callerFilter2 D d
  support (Labelled.simulate V Labelled.sourceLabel a B Labelled.History.empty) ∪
  support (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
    (Labelled.embed V Labelled.sourceLabel a (callerImage d)) B [] [])

def gapMass (U : Finset Bytes) (g : Bytes → State) : ℚ :=
  let a := live flow pad n s (Q+11*B)
  let V := paddedModelF callerFilter2 D d
  mean fun h : {q // q ∈ U} → State =>
    let H := AspisRefine.Extension.extendWith U h g
    indicator (Labelled.newAcceptance D d B (runs flow pad n s B (Q+11*B) V H) H
      (eval H (Labelled.simulate V Labelled.sourceLabel a B Labelled.History.empty)).2)

theorem gapMass_zero (small : B ≤ 1) (U : Finset Bytes) (g : Bytes → State) :
    gapMass flow pad n s D d Q B U g = 0 := by
  simp [gapMass, Nat.sub_eq_zero_of_le small, Labelled.newAcceptance, indicator, mean_const]


theorem extraction_bound
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (U : Finset Bytes) (sub : exposure flow pad n s D d Q B ⊆ U) (g : Bytes → State) :
    campaignMass U g (fun H => AspisBlitzRustEmb.rustFails D d
      (runs flow pad n s B (Q+11*B) (paddedModelF callerFilter2 D d) H)) ≤
      exactSoundCost (Q+11*B) B + gapMass flow pad n s D d Q B U g := by
  let a := live flow pad n s (Q+11*B)
  by_cases setup : VerifierSevenAllocsOK ∧ ClaimsBoxOK
  · have same : callerFilter3 = callerFilter2 := by
      funext c
      unfold callerFilter3 AllocOK
      simp [setup.1]
    let X := (AspisRows40.Protocol.protocol D).extract
    have budget := fun H => live_budget flow pad n s (Q+11*B) H
      (paddedModelF callerFilter3 D d) Labelled.sourceLabel B
    have result := Labelled.source_general_gap callerFilter3 D d a Q B budget
      (fun H => Labelled.newAcceptance D d B
        (runs flow pad n s B (Q+11*B) (paddedModelF callerFilter3 D d) H) H)
      (Labelled.source_containment_new callerFilter3 callerFilter3_sub
        (fun c h H => callerFilter3_verdict_false reserve c h H) D X d contract reserve
        (converseOffFilter3_circle_clean D X d contract reserve setup.2) a Q B budget) U g
      (by rw [same]; exact fun _ h => sub (Finset.mem_union_left _ h))
      (by rw [same]; exact fun _ h => sub (Finset.mem_union_right _ h))
    rw [same] at result
    unfold campaignMass
    simp only [extendWith_eq_ext]
    exact result
  have reject : ∀ c H, rustVerdict H c = false := by
    by_cases alloc : VerifierSevenAllocsOK
    · exact not_claimsBoxOK_verdict_false (fun h => setup ⟨alloc,h⟩)
    exact not_sevenAllocsOK_verdict_false reserve alloc
  have empty : ∀ H coins, ¬ AspisBlitzRustEmb.rustFails D d
      (runs flow pad n s B (Q+11*B) (paddedModelF callerFilter2 D d) H) coins := by
    intro H coins
    rw [← point_runs flow pad n s D d B (Q+11*B) contract]
    rintro ⟨r,mem,fail⟩
    have ans := shadow_reply_eq' _ _ (atWorld H a) H B [] [] [] r mem
    exact Bool.noConfusion (fail.1.symm.trans (ans.trans (reject _ _)))
  have gapPos : 0 ≤ gapMass flow pad n s D d Q B U g := by
    unfold gapMass
    unfold mean
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro h _
    simp only [indicator]
    split <;> norm_num
  simp only [campaignMass, empty, indicator, ite_false, mean_const]
  exact add_nonneg (by unfold exactSoundCost BinCombinedMerkleCollision.kappa; positivity) gapPos

#print axioms gapMass_zero
#print axioms extraction_bound
end Rich
end AspisE2E.Interactive
