import R2LAttemptCCoveragePermutation
import R2LAttemptCWeightExtra

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def coverageExtraTerm (alpha : Array K 10#usize) (row j : Nat) :=
  if rowPerm j=row then absQM31 alpha.val[8+j/28]!^(j%28) else 0

/-- Every extra-functional step returns; a nonmatching coefficient contributes
zero, while a matching one evaluates its actual native power and addition. -/
theorem coverage_extra_action_value (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (row j : Usize) (hj : j.val<56) (v : K) (cv : ValueCanonical v) :
    ∃ out, coverageExtraAction alpha row v j=ok out ∧ ValueCanonical out ∧
      absQM31 out=absQM31 v+coverageExtraTerm alpha row.val j.val := by
  obtain ⟨target,ht,et⟩ := coverage_tau_row platform j
  have same : target=row ↔ rowPerm j.val=row.val := by
    constructor
    · intro h;rw [←et,h]
    · intro h;apply UScalar.eq_of_val_eq;exact et.trans h
  by_cases hit : target=row
  · let address := Usize.wrapping_add 8#usize (coverageExtraQuotient j)
    have addressval : address.val=8+j.val/28 := by
      rw [I2.wrap_add_small platform 8#usize (coverageExtraQuotient j) (by
        rw [(coverage_extra_div j).2];change 8+j.val/28<65536;omega)]
      rw [(coverage_extra_div j).2]
      rfl
    have bound : address.val<10 := by rw [addressval];omega
    obtain ⟨power,hp,cp,ep⟩ := weight_power alpha.val[address.val]!
      (UScalar.cast .U64 (coverageExtraRemainder j)) (ca _ bound)
    obtain ⟨out,ho,co,eo⟩ := qm31_add_refines v power cv cp
    refine ⟨out,?_,co,?_⟩
    · simp only [coverageExtraAction,ht,bind_ok,hit,ite_true,Array.getElem!_Nat_eq]
      change (do
        let p ← aspis_core.field.QM31.pow alpha.val[address.val]!
          (UScalar.cast .U64 (coverageExtraRemainder j))
        aspis_core.field.QM31.add v p)=ok out
      rw [hp,bind_ok,ho]
    · rw [eo,ep,weight_extra_exponent,addressval,coverageExtraTerm,if_pos (same.mp hit)]
  · refine ⟨v,?_,cv,?_⟩
    · simp only [coverageExtraAction,ht,bind_ok,hit,ite_false]
    · rw [coverageExtraTerm,if_neg (fun h => hit (same.mpr h)),add_zero]

/-- Exact finite sum produced by coverage_extra, including return and
canonicality. This is symbolic in alpha and in every physical row. -/
theorem coverage_extra_sum (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha) (row : Usize) :
    ∃ out, prover.guard3.coverage_extra alpha row=ok out ∧ ValueCanonical out ∧
      absQM31 out=∑ j ∈ Finset.range 56, coverageExtraTerm alpha row.val j := by
  let Inv : K × Usize → Prop := fun s => ValueCanonical s.1 ∧ s.2.val≤56 ∧
    absQM31 s.1=∑ j ∈ Finset.range s.2.val, coverageExtraTerm alpha row.val j
  let Post := fun out => ValueCanonical out ∧
    absQM31 out=∑ j ∈ Finset.range 56, coverageExtraTerm alpha row.val j
  have step : ∀ s, Inv s → ∃ cf,
      prover.guard3.coverage_extra_loop.body alpha row s.1 s.2=ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 56-t.2.val<56-s.2.val
      | .done out => Post out := by
    rintro ⟨v,j⟩ ⟨cv,hj,hval⟩
    dsimp only at hj hval
    by_cases hit : j.val<56
    · obtain ⟨out,ho,co,eo⟩ := coverage_extra_action_value platform alpha ca row j hit v cv
      have hn := indexed_usize_progress platform 56 (by decide) j hit
      refine ⟨.cont (out,Usize.wrapping_add j 1#usize),?_,?_,?_⟩
      · simp only [guard3_coverage_extra_body_spec platform,indexedStep,hit,ite_true,ho,bind_ok]
      · refine ⟨co,?_,?_⟩
        · change (Usize.wrapping_add j 1#usize).val≤56;omega
        · change absQM31 out=∑ i ∈ Finset.range (Usize.wrapping_add j 1#usize).val, coverageExtraTerm alpha row.val i
          rw [hn,Finset.sum_range_succ,eo,hval]
      · change 56-(Usize.wrapping_add j 1#usize).val<56-j.val;omega
    · refine ⟨.done v,?_,cv,?_⟩
      · simp only [guard3_coverage_extra_body_spec platform,indexedStep,hit,ite_false]
      · have he : j.val=56 := by omega
        simpa only [he] using hval
  obtain ⟨out,ho,co,eo⟩ := loop_total
    (fun s : K × Usize => prover.guard3.coverage_extra_loop.body alpha row s.1 s.2)
    Inv (fun s => 56-s.2.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv)
    (aspis_core.field.QM31.ZERO,0#usize) (by
      refine ⟨value_zero_canonical,by decide,?_⟩
      simp [absQM31_zero])
  exact ⟨out,ho,co,eo⟩

#print axioms coverage_extra_action_value
#print axioms coverage_extra_sum
end PTOP.R2L.C
end
