import AspisFirstContraction

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

noncomputable def firstBaseContractionTerm
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (h : Slice (Array aspis_core.field.QM31 4#usize)) (hlen : 26 ≤ h.val.length) (j : Nat) (k : Fin 4) : AspisWideTower.WideExact :=
  if hj : j < 26 then
    absE (g.val[j]'(by simp; omega))*
      algebraMap QM31Exact AspisWideTower.WideExact (absQM31 ((h.val[j]'(Nat.lt_of_lt_of_le hj hlen)).val[k.val]'(by simp)))
  else 0

/-- Internal contraction prefix, discharged from the caller's initial states. -/
theorem first_base_contraction_loop
    (orig dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (h : Slice (Array aspis_core.field.QM31 4#usize)) (hlen : 26 ≤ h.val.length) (i : Usize) (n0 : Nat)
    (hi : i.val ≤ 26) (hn0 : n0+26 ≤ 4096)
    (cg : ∀ j : Fin 26, CanonE (g.val[j.val]'(by simpa only [Array.length_eq,UScalar.ofNatCore_val_eq] using Nat.lt_trans j.isLt (by decide : 26 < 29))))
    (cc : ∀ j : Fin 26, ∀ k : Fin 4, CanonQM31 ((h.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hlen)).val[k.val]'(by simp)))
    (inv : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val = n0+i.val ∧
      FirstEBound (dots.val[k.val]'(by simp)) ∧
      firstEValue (dots.val[k.val]'(by simp)) = firstEValue (orig.val[k.val]'(by simp))+
        ∑ j ∈ Finset.range i.val, firstBaseContractionTerm g h hlen j k) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop
      ⟨i,26#usize⟩ dots g h = Result.ok (.Ok (),out) ∧
      ∀ k : Fin 4, (out.val[k.val]'(by simp)).count.val = n0+26 ∧
        FirstEBound (out.val[k.val]'(by simp)) ∧
        firstEValue (out.val[k.val]'(by simp)) = firstEValue (orig.val[k.val]'(by simp))+
          ∑ j ∈ Finset.range 26, firstBaseContractionTerm g h hlen j k := by
  generalize heq : 26-i.val = n
  induction n generalizing i dots with
  | zero =>
    have ei : i.val = 26 := by omega
    refine ⟨dots,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop.body,
        usize_range_next_ge i 26#usize (by change 26 ≤ i.val; omega),bind_ok]
    · simpa only [ei] using inv
  | succ n ih =>
    have hil : i.val < 26 := by omega
    obtain ⟨next,out,en,hstep,hout⟩ := first_contraction_base_step dots g h i 26#usize hil (by decide) (by omega) (cg ⟨i.val,hil⟩) (cc ⟨i.val,hil⟩)
      (by intro k; rw [(inv k).1]; omega) (by intro k; exact (inv k).2.1)
    have inv1 : ∀ k : Fin 4, (out.val[k.val]'(by simp)).count.val = n0+next.val ∧
        FirstEBound (out.val[k.val]'(by simp)) ∧
        firstEValue (out.val[k.val]'(by simp)) = firstEValue (orig.val[k.val]'(by simp))+
          ∑ j ∈ Finset.range next.val, firstBaseContractionTerm g h hlen j k := by
      intro k
      obtain ⟨nc,bc,vc⟩ := hout k
      refine ⟨by rw [nc,(inv k).1,en]; omega,bc,?_⟩
      rw [vc,(inv k).2.2,en,Finset.sum_range_succ,add_assoc]
      congr 2
      simp only [firstBaseContractionTerm,hil,_root_.dite_true]
    obtain ⟨result,ho,hresult⟩ := ih out next (by omega) inv1 (by omega)
    refine ⟨result,?_,hresult⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base_loop at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- The complete actual 26-lane contraction; no prefix invariant is assumed. -/
theorem first_base_contraction_refines
    (dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (h : Slice (Array aspis_core.field.QM31 4#usize)) (hlen : 26 ≤ h.val.length) (n0 : Nat) (hn0 : n0+26 ≤ 4096)
    (cg : ∀ j : Fin 26, CanonE (g.val[j.val]'(by simpa only [Array.length_eq,UScalar.ofNatCore_val_eq] using Nat.lt_trans j.isLt (by decide : 26 < 29))))
    (cc : ∀ j : Fin 26, ∀ k : Fin 4, CanonQM31 ((h.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hlen)).val[k.val]'(by simp)))
    (hn : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val = n0)
    (hb : ∀ k : Fin 4, FirstEBound (dots.val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_base dots g h =
      Result.ok (.Ok (),out) ∧
      ∀ k : Fin 4, (out.val[k.val]'(by simp)).count.val = n0+26 ∧
        FirstEBound (out.val[k.val]'(by simp)) ∧
        firstEValue (out.val[k.val]'(by simp)) = firstEValue (dots.val[k.val]'(by simp))+
          ∑ j ∈ Finset.range 26, firstBaseContractionTerm g h hlen j k := by
  exact first_base_contraction_loop dots dots g h hlen 0#usize n0 (by decide) hn0 cg cc (by
    intro k
    refine ⟨by simpa using hn k,hb k,?_⟩
    simp)

#print axioms first_base_contraction_loop
#print axioms first_base_contraction_refines
end AspisRefine
