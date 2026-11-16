import AspisFirstBaseQuery
import AspisFirstBaseQueryView
import AspisFirstBaseFoldLoop

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem first_usize_rem_three (i : Usize) :
    ∃ r, i % 3#usize = Result.ok r ∧ r.val = i.val % 3 := by
  let r : Usize := ⟨BitVec.umod i.bv (3#usize).bv⟩
  have hr : i % 3#usize = Result.ok r := by
    change UScalar.rem i 3#usize = _
    simp [UScalar.rem,r]
  refine ⟨r,hr,?_⟩
  have h := Usize.rem_spec i (y := 3#usize) (by decide)
  simpa only [hr,WP.spec_ok,UScalar.ofNatCore_val_eq] using h

/-- One actual query and its conditional every-third-query fold. The scalar
bound uses the real iterator modulo three; the fold preserves each residue. -/
theorem first_base_accumulate_step (openings : Slice U8)
    (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (acc : Array U64 416#usize) (i e : Usize)
    (hi : i.val < e.val) (he : e.val ≤ 22)
    (hlen : i.val*832+480 ≤ openings.val.length) (hcircle : i.val < circle.val.length)
    (scan : FirstBaseScan (firstQuery480 openings ⟨i.val,by omega⟩ hlen))
    (cc : ∀ k : Fin 4, CanonQM31 ((circle.val[i.val]'hcircle).val[k.val]'(by simp)))
    (ha : ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt acc a b c).val ≤
      10737418238+(i.val%3)*4611686018427387900) :
    ∃ next out, next.val = i.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate_loop.body
        openings circle ⟨i,e⟩ acc = Result.ok (.cont (⟨next,e⟩,out)) ∧
      (∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val ≤
        10737418238+(next.val%3)*4611686018427387900) ∧
      ∀ a : Fin 26, ∀ b c : Fin 4, ((firstBaseAt out a b c).val : M31Exact) =
        ((firstBaseAt acc a b c).val : M31Exact)+
          (firstBaseQueryContribution (firstQuery480 openings ⟨i.val,by omega⟩ hlen)
            (circle.val[i.val]'hcircle) a b c : M31Exact) := by
  let q := firstQuery480 openings ⟨i.val,by omega⟩ hlen
  let row := circle.val[i.val]'hcircle
  obtain ⟨mid,hquery,changed,bounded⟩ := first_base_query_refines acc q row (i.val%3)
    (Nat.mod_lt _ (by decide)) scan cc ha
  obtain ⟨next,en,ht⟩ := usize_range_next_lt i e hi
  obtain ⟨r,hr,er⟩ := first_usize_rem_three i
  have hrow : Slice.index_usize circle i = Result.ok row := by simp [Slice.index_usize,hcircle,row]
  have body : aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate_loop.body
      openings circle ⟨i,e⟩ acc =
      (do if r = 2#usize then
            let out ← aspis_r1_cost_probe.verifier.candidate.one_tx.base_fold mid
            Result.ok (.cont (⟨next,e⟩,out))
          else Result.ok (.cont (⟨next,e⟩,mid))) := by
    dsimp only [q] at hquery
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate_loop.body
    simp! only [ht,bind_ok,Parser.opening_bytes,bind_lift]
    rw [first_query480_range openings i (by omega) hlen]
    simp! only [bind_ok,first_query480_array openings ⟨i.val,by omega⟩ hlen,
      core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,hrow,hquery,hr]
  by_cases h : r = 2#usize
  · obtain ⟨out,hfold,folded⟩ := first_base_fold_refines mid
    have em : i.val%3 = 2 := by simpa only [h,UScalar.ofNatCore_val_eq] using er.symm
    have nm : next.val%3 = 0 := by omega
    refine ⟨next,out,en,?_,?_,?_⟩
    · simp only [body,h,ite_true,hfold,bind_ok]
    · intro a b c
      simpa only [firstBaseAt,nm,Nat.zero_mul,Nat.add_zero] using
        (folded (firstBaseIndex a b c) (first_base_index_bound a b c)).2.1
    · intro a b c
      have hf := (folded (firstBaseIndex a b c) (first_base_index_bound a b c)).2.2
      change ((firstBaseAt out a b c).val : M31Exact) = ((firstBaseAt mid a b c).val : M31Exact) at hf
      rw [hf,changed a b c,Nat.cast_add]
  · have em : i.val%3 ≠ 2 := by
      intro hm
      apply h
      apply UScalar.val_eq_imp
      simpa only [UScalar.ofNatCore_val_eq,er] using hm
    have nm : next.val%3 = i.val%3+1 := by omega
    refine ⟨next,mid,en,?_,?_,?_⟩
    · simp only [body,h,ite_false]
    · intro a b c
      simpa only [nm] using bounded a b c
    · intro a b c
      rw [changed a b c,Nat.cast_add]

#print axioms first_usize_rem_three
#print axioms first_base_accumulate_step
end AspisRefine
