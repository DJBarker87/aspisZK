import R2LAttemptCCoverageClaimsModel

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def SemanticCanonical (raw : SemanticCells) : Prop := ∀ k,k<271 → ValueCanonical raw[k]!

theorem semantic_set_readback (raw : SemanticCells) (i : Usize) (v : K)
    (k : Nat) (hk : k<271) : (raw.set i v)[k]! =if k=i.val then v else raw[k]! := by
  by_cases same : k=i.val
  · rw [if_pos same]
    exact Array.getElem!_Nat_set_eq raw i k v ⟨same.symm,by
      simpa only [Array.length,Array.property,show (271#usize).val=271 from rfl] using hk⟩
  · rw [if_neg same]
    exact Array.getElem!_Nat_set_ne raw i k v (Ne.symm same)

theorem semantic_set_canonical (raw : SemanticCells) (i : Usize) (v : K)
    (cr : SemanticCanonical raw) (cv : ValueCanonical v) : SemanticCanonical (raw.set i v) := by
  intro k hk
  rw [semantic_set_readback raw i v k hk]
  split
  · exact cv
  · exact cr k hk

/-- Ordered native subtraction on all 271 cells, including returningness.
The dependent input is read from its original immutable array on every step. -/
theorem coverage_balance_loop_model (platform : PlatformWord64)
    (dependent : SemanticCells) (cd : SemanticCanonical dependent)
    (fuel : Nat) (i : Usize) (raw : SemanticCells) (cr : SemanticCanonical raw)
    (bound : i.val≤271) (budget : 271≤ i.val+fuel) :
    ∃ out, indexedModel 271 (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (coverageBalanceAction dependent) fuel raw i=ok out ∧ SemanticCanonical out ∧
      (∀ k,k<271 → absQM31 out[k]! =if i.val≤k then absQM31 raw[k]!-absQM31 dependent[k]! else absQM31 raw[k]!) := by
  induction fuel generalizing i raw with
  | zero =>
    refine ⟨raw,rfl,cr,?_⟩
    intro k hk
    rw [if_neg (by omega)]
  | succ fuel ih =>
    by_cases entered : i.val<271
    · obtain ⟨value,hv,cv,ev⟩ := qm31_sub_refines raw[i.val]! dependent[i.val]! (cr _ entered) (cd _ entered)
      have next := indexed_usize_progress platform 271 (by decide) i entered
      have canon := semantic_set_canonical raw i value cr cv
      obtain ⟨out,ret,co,post⟩ := ih (Usize.wrapping_add i 1#usize) (raw.set i value) canon
        (by rw [next];omega) (by rw [next];omega)
      refine ⟨out,?_,co,?_⟩
      · simp only [indexedModel,entered,ite_true,coverageBalanceAction,hv,bind_ok,ret]
      · intro k hk
        rw [post k hk,next,semantic_set_readback raw i value k hk]
        by_cases later : i.val+1≤k
        · have ne : k≠i.val := by omega
          rw [if_pos later,if_neg ne,if_pos (by omega : i.val≤k)]
        · rw [if_neg later]
          by_cases same : k=i.val
          · rw [if_pos same,if_pos (by omega : i.val≤k),ev,same]
          · rw [if_neg same,if_neg (by omega : ¬i.val≤k)]
    · refine ⟨raw,?_,cr,?_⟩
      · simp only [indexedModel,entered,ite_false]
      · intro k hk
        rw [if_neg (by omega)]

/-- Actual source wrapper, with no reached-loop or subtraction-return premise. -/
theorem coverage_balance_model (platform : PlatformWord64)
    (raw dependent : SemanticCells) (cr : SemanticCanonical raw) (cd : SemanticCanonical dependent) :
    ∃ out, prover.guard3.coverage_balance raw dependent=ok out ∧ SemanticCanonical out ∧
      (∀ k,k<271 → iota (absQM31 out[k]!)=iota (absQM31 raw[k]!)-iota (absQM31 dependent[k]!)) := by
  obtain ⟨out,ret,co,post⟩ := coverage_balance_loop_model platform dependent cd 271 0#usize raw cr (by decide) (by decide)
  refine ⟨out,?_,co,?_⟩
  · rw [guard3_coverage_balance_spec platform]
    exact ret
  · intro k hk
    rw [post k hk,if_pos (by change 0≤k;omega),map_sub]

#print axioms semantic_set_readback
#print axioms semantic_set_canonical
#print axioms coverage_balance_loop_model
#print axioms coverage_balance_model
end PTOP.R2L.C
end
