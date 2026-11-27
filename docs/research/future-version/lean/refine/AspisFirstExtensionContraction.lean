import AspisFirstContraction

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

noncomputable def firstExtensionContractionTerm
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (extension : Array (Array aspis_core.field.QM31 4#usize) 3#usize)  (j : Nat) (k : Fin 4) : AspisWideTower.WideExact :=
  if hj : j < 3 then
    absE (g.val[26+j]'(by simp; omega))*
      algebraMap QM31Exact AspisWideTower.WideExact (absQM31 ((extension.val[j]'(by simp; omega)).val[k.val]'(by simp)))
  else 0

/-- Internal contraction prefix, discharged from the caller's initial states. -/
theorem first_extension_contraction_loop
    (orig dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (extension : Array (Array aspis_core.field.QM31 4#usize) 3#usize)  (i : Usize) (n0 : Nat)
    (hi : i.val ≤ 3) (hn0 : n0+3 ≤ 4096)
    (cg : ∀ j : Fin 3, CanonE (g.val[26+j.val]'(by simpa only [Array.length_eq,UScalar.ofNatCore_val_eq] using Nat.add_lt_add_left j.isLt 26)))
    (cc : ∀ j : Fin 3, ∀ k : Fin 4, CanonQM31 ((extension.val[j.val]'(by simpa only [Array.length_eq,UScalar.ofNatCore_val_eq] using j.isLt)).val[k.val]'(by simp)))
    (inv : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val = n0+i.val ∧
      FirstEBound (dots.val[k.val]'(by simp)) ∧
      firstEValue (dots.val[k.val]'(by simp)) = firstEValue (orig.val[k.val]'(by simp))+
        ∑ j ∈ Finset.range i.val, firstExtensionContractionTerm g extension j k) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop
      ⟨i,3#usize⟩ dots g extension = Result.ok (.Ok (),out) ∧
      ∀ k : Fin 4, (out.val[k.val]'(by simp)).count.val = n0+3 ∧
        FirstEBound (out.val[k.val]'(by simp)) ∧
        firstEValue (out.val[k.val]'(by simp)) = firstEValue (orig.val[k.val]'(by simp))+
          ∑ j ∈ Finset.range 3, firstExtensionContractionTerm g extension j k := by
  generalize heq : 3-i.val = n
  induction n generalizing i dots with
  | zero =>
    have ei : i.val = 3 := by omega
    refine ⟨dots,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop.body,
        usize_range_next_ge i 3#usize (by change 3 ≤ i.val; omega),bind_ok]
    · simpa only [ei] using inv
  | succ n ih =>
    have hil : i.val < 3 := by omega
    obtain ⟨next,out,en,hstep,hout⟩ := first_contraction_extension_step dots g extension i 3#usize hil (by decide) (cg ⟨i.val,hil⟩) (cc ⟨i.val,hil⟩)
      (by intro k; rw [(inv k).1]; omega) (by intro k; exact (inv k).2.1)
    have inv1 : ∀ k : Fin 4, (out.val[k.val]'(by simp)).count.val = n0+next.val ∧
        FirstEBound (out.val[k.val]'(by simp)) ∧
        firstEValue (out.val[k.val]'(by simp)) = firstEValue (orig.val[k.val]'(by simp))+
          ∑ j ∈ Finset.range next.val, firstExtensionContractionTerm g extension j k := by
      intro k
      obtain ⟨nc,bc,vc⟩ := hout k
      refine ⟨by rw [nc,(inv k).1,en]; omega,bc,?_⟩
      rw [vc,(inv k).2.2,en,Finset.sum_range_succ,add_assoc]
      congr 2
      simp only [firstExtensionContractionTerm,hil,_root_.dite_true]
    obtain ⟨result,ho,hresult⟩ := ih out next (by omega) inv1 (by omega)
    refine ⟨result,?_,hresult⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension_loop at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- The complete actual 3-lane contraction; no prefix invariant is assumed. -/
theorem first_extension_contraction_refines
    (dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (extension : Array (Array aspis_core.field.QM31 4#usize) 3#usize)  (n0 : Nat) (hn0 : n0+3 ≤ 4096)
    (cg : ∀ j : Fin 3, CanonE (g.val[26+j.val]'(by simpa only [Array.length_eq,UScalar.ofNatCore_val_eq] using Nat.add_lt_add_left j.isLt 26)))
    (cc : ∀ j : Fin 3, ∀ k : Fin 4, CanonQM31 ((extension.val[j.val]'(by simpa only [Array.length_eq,UScalar.ofNatCore_val_eq] using j.isLt)).val[k.val]'(by simp)))
    (hn : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val = n0)
    (hb : ∀ k : Fin 4, FirstEBound (dots.val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.first_fold_extension dots g extension =
      Result.ok (.Ok (),out) ∧
      ∀ k : Fin 4, (out.val[k.val]'(by simp)).count.val = n0+3 ∧
        FirstEBound (out.val[k.val]'(by simp)) ∧
        firstEValue (out.val[k.val]'(by simp)) = firstEValue (dots.val[k.val]'(by simp))+
          ∑ j ∈ Finset.range 3, firstExtensionContractionTerm g extension j k := by
  exact first_extension_contraction_loop dots dots g extension 0#usize n0 (by decide) hn0 cg cc (by
    intro k
    refine ⟨by simpa using hn k,hb k,?_⟩
    simp)

#print axioms first_extension_contraction_loop
#print axioms first_extension_contraction_refines
end AspisRefine
