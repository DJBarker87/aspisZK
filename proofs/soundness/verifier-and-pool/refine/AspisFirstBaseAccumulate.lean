import AspisFirstBaseAccumulateStep

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem first_base_window_bound (openings : Slice U8)
    (hlen : 17952 ≤ openings.val.length) (j : Fin 22) :
    j.val*832+480 ≤ openings.val.length := by
  have hj := j.isLt
  omega

/-- A physical byte contribution, with zero outside the actual query range.
This definition does not alter the protocol model. -/
noncomputable def firstBaseTerm (openings : Slice U8)
    (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (j : Nat) (a : Fin 26) (b c : Fin 4) : M31Exact :=
  if hj : j < 22 then
    (firstBaseQueryContribution
      (firstQuery480 openings ⟨j,hj⟩ (first_base_window_bound openings hlen ⟨j,hj⟩))
      (circle.val[j]'(Nat.lt_of_lt_of_le hj hcircle)) a b c : M31Exact)
  else 0

/-- Internal invariant for the real query loop. The bound follows the actual
modulo-three fold schedule. The outer theorem derives the empty prefix. -/
theorem first_base_accumulate_loop (orig acc : Array U64 416#usize) (openings : Slice U8)
    (circle : Slice (Array aspis_core.field.QM31 4#usize)) (i : Usize)
    (hi : i.val ≤ 22) (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp)))
    (bounded : ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt acc a b c).val ≤
      10737418238+(i.val%3)*4611686018427387900)
    (inv : ∀ a : Fin 26, ∀ b c : Fin 4, ((firstBaseAt acc a b c).val : M31Exact) =
      ((firstBaseAt orig a b c).val : M31Exact)+
        ∑ j ∈ Finset.range i.val, firstBaseTerm openings circle hlen hcircle j a b c) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate_loop
      ⟨i,22#usize⟩ acc openings circle = Result.ok (.Ok (),out) ∧
      (∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val ≤
        10737418238+(22%3)*4611686018427387900) ∧
      ∀ a : Fin 26, ∀ b c : Fin 4, ((firstBaseAt out a b c).val : M31Exact) =
        ((firstBaseAt orig a b c).val : M31Exact)+
          ∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b c := by
  generalize he : 22-i.val = n
  induction n generalizing i acc with
  | zero =>
    have ei : i.val = 22 := by omega
    refine ⟨acc,?_,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate_loop
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate_loop.body,
        usize_range_next_ge i 22#usize (by change 22 ≤ i.val; omega),bind_ok]
    · simpa only [ei] using bounded
    · simpa only [ei] using inv
  | succ n ih =>
    have hil : i.val < 22 := by omega
    obtain ⟨next,out,en,hstep,hbound,values⟩ := first_base_accumulate_step openings circle acc i 22#usize
      hil (by decide) (first_base_window_bound openings hlen ⟨i.val,hil⟩) (by omega)
      (scan ⟨i.val,hil⟩) (cc ⟨i.val,hil⟩) bounded
    have inv1 : ∀ a : Fin 26, ∀ b c : Fin 4, ((firstBaseAt out a b c).val : M31Exact) =
        ((firstBaseAt orig a b c).val : M31Exact)+
          ∑ j ∈ Finset.range next.val, firstBaseTerm openings circle hlen hcircle j a b c := by
      intro a b c
      rw [values a b c,inv a b c,en,Finset.sum_range_succ,add_assoc]
      congr 2
      simp only [firstBaseTerm,hil,_root_.dite_true]
    obtain ⟨result,ho,hb,hv⟩ := ih out next (by omega) hbound inv1 (by omega)
    refine ⟨result,?_,hb,hv⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate_loop at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- Complete actual 22-query base accumulation. All 416 initial cells may be
arbitrary bounded residues; no initialization or loop invariant is assumed. -/
theorem first_base_accumulate_refines (orig : Array U64 416#usize) (openings : Slice U8)
    (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp)))
    (bounded : ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt orig a b c).val ≤ 10737418238) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate orig openings circle =
      Result.ok (.Ok (),out) ∧
      (∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val ≤
        10737418238+4611686018427387900) ∧
      ∀ a : Fin 26, ∀ b c : Fin 4, ((firstBaseAt out a b c).val : M31Exact) =
        ((firstBaseAt orig a b c).val : M31Exact)+
          ∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b c := by
  obtain ⟨out,ho,hb,hv⟩ := first_base_accumulate_loop orig orig openings circle 0#usize (by decide)
    hlen hcircle scan cc (by simpa using bounded) (by intro a b c; simp)
  refine ⟨out,?_,?_,hv⟩
  · simpa only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate,
      aspis_r1_cost_probe.compact.QUERIES] using ho
  · simpa using hb

#print axioms first_base_window_bound
#print axioms first_base_accumulate_loop
#print axioms first_base_accumulate_refines
end AspisRefine
