import P14.History
import P14.Hits
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


open TrialHash
variable (e : Fin orderF ≃ F) {a : Online.Input} (w : Witness a)
local notation "μ" => uniformOfFintype AllWords
def firstOK (x : AllWords) := success (TrialHash.reference e x) = true
def question (b : Bucket) (x : AllWords) := ∃ j : Inactive, ∃ k, query b k = blank (x (saltSlot 0 j))
include w in
theorem rawRate : 9/10 ≤ chance μ (fun x => firstOK e x ∧ unique ∅ x) := by
  have cmp := privateLoss e w testBit
  have eq : ((poolTrial e).map some).bind testBit = (poolTrial e).bind publishes := by
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext z
    cases z <;> rfl
  rw [eq,PMF.bind_map,yes_bind] at cmp
  have bit (x) : yes (testBit (TrialHash.reference e x)) = if firstOK e x then 1 else 0 := by
    unfold firstOK testBit
    cases success (TrialHash.reference e x) <;> simp [yes]
  simp only [Function.comp_apply,bit] at cmp
  have lower : 91/100 ≤ chance μ (firstOK e) := by
    have up := (Rat.cast_lt (K := ℝ)).mpr Trial.Four.slack
    push_cast at up
    have tiny : Strict.loss < 1/10000000 := by rw [Strict.floorValue]; norm_num
    unfold chance
    linarith only [poolSuccess e,up,tiny,(abs_le.mp cmp).1]
  have sp := subdivide μ (bad := firstOK e) (left := fun x => firstOK e x ∧ unique ∅ x)
    (fun _ p => or_iff_not_imp_right.mpr fun q => ⟨p,not_not.mp q⟩) le_rfl (sparse ∅ (by simp))
  linarith only [lower,sp]

include w in
theorem chooseBucket : ∃ b, 1414108 / 2^160 ≤ chance μ (fun x => firstOK e x ∧ question b x) := by
  let f := fun b x => @ite ℝ (firstOK e x ∧ question b x) (Classical.propDecidable _) 1 0
  let E := fun x => firstOK e x ∧ unique ∅ x
  have point (x) : 1571232 * (@ite ℝ (E x) (Classical.propDecidable _) 1 0) ≤ ∑ b, f b x := by
    have nn (b) : 0 ≤ f b x := by unfold f; split <;> norm_num
    split
    next ok =>
      rw [mul_one]
      have small : (disclosed .failedSeed).card ≤ 1632 := by
        have sub : disclosed .failedSeed ⊆ {[]} := by
          intro k h
          obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
          simp [keyAt,released]
        exact (Finset.card_le_card sub).trans (by simp)
      have h : 785616 ≤ ∑ b, f b x / 2 := by
        refine manyBuckets ∅ x ok.2 0 _ small (fun b => f b x / 2)
          (fun b => div_nonneg (nn b) (by norm_num)) ?_
        intro j _
        let d := x (saltSlot 0 j)
        have hit : question (bucket d) x := by
          refine ⟨j,(layout d).2,?_⟩
          change blank (layout.symm ((layout d).1,(layout d).2)) = blank d
          rw [Prod.mk.eta,Equiv.symm_apply_apply]
        rw [show f (bucket d) x = 1 from if_pos ⟨ok.1,hit⟩]
      rw [← Finset.sum_div] at h
      linarith only [h]
    · rw [mul_zero]; exact Finset.sum_nonneg (fun b _ => nn b)
  have total : (∑ _ : Bucket, (1414108:ℝ) / 2^160) ≤ ∑ b, avg μ (f b) := by
    rw [sumMean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    refine le_trans ?_ (meanMono μ point)
    rw [scaled μ E 1571232]
    have t : 9/10 ≤ chance μ E := rawRate e w
    linarith only [t]
  obtain ⟨b,_,hb⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty total
  exact ⟨b,hb⟩

theorem privateLeaf (j : Inactive) (s : Sound.Sample) : ¬disclose 0 s (bottom 0 j) := by
  rintro ⟨_,u,_,d,h⟩
  have sm : location 2 u < 524288 := u.1.isLt
  have le := (Nat.div_le_self (N+location 2 u) (2^d.val))
  rw [h] at le
  change N-1+(524288+j.val)+1 ≤ N+location 2 u at le
  unfold N at le
  omega

theorem caseOfSuccess (z : Coins) (l : Log) (a : success (liveSignal e z l) = true) :
    needed e z l 0 200 := by
  obtain ⟨live0,h⟩ := (succeeds e z l).mp a
  have good : circles e (challenges (replies l 0)).1.1 ≠ none :=
    ((StrictRank.publishes e Trial.Domain.node _ _).mp h).1.1
  have ok := enabledAll e _ good 200
  exact ⟨live0,ok.1,ok.2,by omega,by omega⟩

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
