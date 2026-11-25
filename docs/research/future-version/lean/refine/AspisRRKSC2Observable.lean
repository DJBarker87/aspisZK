import AspisRRKSC2Words
import AspisRRKSC2CampaignBudget
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.RoundKS2
attribute [local instance] Classical.propDecidable

def nodeFails (D : LiteralByteProtocol.Decoder) (r : RunView)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  (view r).2.2 = true ∧ AspisRR.RoundKS83.extractWords (view r).2.1.1
    (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view r)) coins = none

/-- One coin vector shared by all nodeC extractions in the campaign. -/
def nodeCampMass (D : LiteralByteProtocol.Decoder) (runs : List RunView) : ℚ :=
  mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
    indicator (∃ r ∈ runs, nodeFails D r coins))

def nodeCampaignWin (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) : ℚ :=
  lazyMean (camp D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A k [] [])
    emptyTable (fun v => nodeCampMass D v.2)

def nodeTerm (D : LiteralByteProtocol.Decoder) (i : Nat) (runs : List RunView) : ℚ :=
  match runs[i]? with
  | some r => nodeFailure D r
  | none => 0

theorem nodeCampMass_le_sum (D : LiteralByteProtocol.Decoder) (runs : List RunView) (k : Nat) (hk : runs.length = k) :
    nodeCampMass D runs ≤ ∑ i ∈ Finset.range k, nodeTerm D i runs := by
  classical
  unfold nodeCampMass
  have hterm : ∀ i, nodeTerm D i runs = mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      match runs[i]? with
      | some r => indicator (nodeFails D r coins)
      | none => 0) := by
    intro i
    unfold nodeTerm
    cases hr : runs[i]? with
    | none =>
        show (0 : ℚ) = mean (fun _ : GSConcreteByteDecoderBank.RawCoins => (0 : ℚ))
        rw [mean_const]
    | some r => rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← mean_sum_range]
  apply mean_mono
  intro coins
  by_cases hex : ∃ r ∈ runs, nodeFails D r coins
  · obtain ⟨r, hr, hp⟩ := hex
    obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hr
    have hik : i < k := hk ▸ hi
    have hget : runs[i]? = some r := by rw [List.getElem?_eq_getElem hi, hri]
    have hnn : ∀ j ∈ Finset.range k, 0 ≤ (match runs[j]? with
        | some r => indicator (nodeFails D r coins)
        | none => (0 : ℚ)) := by
      intro j _
      cases runs[j]? with
      | none => exact le_refl _
      | some r => exact ind_nonneg _
    have hone : indicator (∃ r ∈ runs, nodeFails D r coins) = 1 := by
      unfold indicator; rw [if_pos ⟨r, hr, hp⟩]
    rw [hone]
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_range.mpr hik))
    simp only [hget]
    unfold indicator; rw [if_pos hp]
  · have hz : indicator (∃ r ∈ runs, nodeFails D r coins) = 0 := by
      unfold indicator; rw [if_neg hex]
    rw [hz]
    apply Finset.sum_nonneg
    intro j _
    cases runs[j]? with
    | none => exact le_refl _
    | some r => exact ind_nonneg _

theorem nodeCampMass_le_one (D : LiteralByteProtocol.Decoder) (runs : List RunView) :
    nodeCampMass D runs ≤ 1 := by
  unfold nodeCampMass
  apply le_trans (mean_mono ?_) (by rw [mean_const])
  intro coins
  unfold indicator
  split <;> norm_num

#print axioms nodeCampMass_le_sum
#print axioms nodeCampMass_le_one
end AspisRR.RoundKSC2
end
