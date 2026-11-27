import AspisFirstExtensionStep
import AspisFirstFinish4

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem first_extension_window_bound (openings : Slice U8)
    (hlen : 18080 ≤ openings.val.length) (j : Fin 22) :
    j.val*832+608 ≤ openings.val.length := by
  have hj := j.isLt
  omega

/-- A physical opening's contribution, not a changed protocol model. Outside
22 queries the function is explicitly zero. Only source view bounds occur. -/
noncomputable def firstExtensionTerm (openings : Slice U8)
    (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (hlen : 18080 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (which j : Nat) (k : Fin 4) : QM31Exact :=
  if hj : j < 22 then
    let q := firstQuery608 openings ⟨j,hj⟩ (first_extension_window_bound openings hlen ⟨j,hj⟩)
    absQM31 ((circle.val[j]'(Nat.lt_of_lt_of_le hj hcircle)).val[k.val]'(by simp))*
      firstSigned (absQM31 (firstExtensionK q which 0)) (absQM31 (firstExtensionK q which 1))
        (absQM31 (firstExtensionK q which 2)) (absQM31 (firstExtensionK q which 3)) k
  else 0

/-- Internal query-loop invariant, derived from new by the outer theorem. -/
theorem first_extension_loop (openings : Slice U8)
    (circle : Slice (Array aspis_core.field.QM31 4#usize)) (which i : Usize)
    (dots : Array aspis_r1_cost_probe.fast_pairing.KbyKDot 4#usize)
    (hw : which.val < 3) (hi : i.val ≤ 22)
    (hlen : 18080 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (scan : ∀ j : Fin 22, FirstExtensionScan (firstQuery608 openings j (first_extension_window_bound openings hlen j)) which.val)
    (cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp)))
    (inv : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val = i.val ∧
      FirstKBound (dots.val[k.val]'(by simp)) ∧
      firstKValue (dots.val[k.val]'(by simp)) =
        ∑ j ∈ Finset.range i.val, firstExtensionTerm openings circle hlen hcircle which.val j k) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop
      ⟨i,22#usize⟩ openings circle which dots = Result.ok (.Ok out) ∧
      ∀ k : Fin 4, CanonQM31 (out.val[k.val]'(by simp)) ∧
        absQM31 (out.val[k.val]'(by simp)) =
          ∑ j ∈ Finset.range 22, firstExtensionTerm openings circle hlen hcircle which.val j k := by
  generalize he : 22-i.val = n
  induction n generalizing i dots with
  | zero =>
    have ei : i.val = 22 := by omega
    obtain ⟨out,hbody,hout⟩ := first_extension_done dots openings circle which i 22#usize (by change 22 ≤ i.val; omega)
    refine ⟨out,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop
      rw [loop]
      simp only [hbody,bind_ok]
    · intro k
      refine ⟨(hout k).1,?_⟩
      rw [(hout k).2,(inv k).2.2,ei]
  | succ n ih =>
    have hil : i.val < 22 := by omega
    obtain ⟨next,out,en,hstep,hout⟩ := first_extension_step openings circle which i 22#usize dots
      hw hil (by decide) (by omega) (by omega) (scan ⟨i.val,hil⟩) (cc ⟨i.val,hil⟩)
      (by intro k; rw [(inv k).1]; omega) (by intro k; exact (inv k).2.1)
    have inv1 : ∀ k : Fin 4, (out.val[k.val]'(by simp)).count.val = next.val ∧
        FirstKBound (out.val[k.val]'(by simp)) ∧
        firstKValue (out.val[k.val]'(by simp)) =
          ∑ j ∈ Finset.range next.val, firstExtensionTerm openings circle hlen hcircle which.val j k := by
      intro k
      obtain ⟨nc,bc,vc⟩ := hout k
      refine ⟨by rw [nc,(inv k).1,en],bc,?_⟩
      rw [vc,(inv k).2.2,en,Finset.sum_range_succ]
      congr 1
      simp only [firstExtensionTerm,hil,_root_.dite_true]
    obtain ⟨result,ho,hresult⟩ := ih next out (by omega) inv1 (by omega)
    refine ⟨result,?_,hresult⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- Complete actual extension lane on its named scan/coefficient domain.
The minimum byte bound is the last accessed prefix (18080); the source may
ignore longer suffixes. fold_sums separately enforces its full opening size. -/
theorem first_extension_lane_refines (openings : Slice U8)
    (circle : Slice (Array aspis_core.field.QM31 4#usize)) (which : Usize)
    (hw : which.val < 3) (hlen : 18080 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (scan : ∀ j : Fin 22, FirstExtensionScan (firstQuery608 openings j (first_extension_window_bound openings hlen j)) which.val)
    (cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane openings circle which = Result.ok (.Ok out) ∧
      ∀ k : Fin 4, CanonQM31 (out.val[k.val]'(by simp)) ∧
        absQM31 (out.val[k.val]'(by simp)) =
          ∑ j ∈ Finset.range 22, firstExtensionTerm openings circle hlen hcircle which.val j k := by
  obtain ⟨d,hd,nd,bd,vd⟩ := first_k_new
  let dots := Array.make 4#usize [d,d,d,d]
  have inv : ∀ k : Fin 4, (dots.val[k.val]'(by simp)).count.val = (0#usize).val ∧
      FirstKBound (dots.val[k.val]'(by simp)) ∧
      firstKValue (dots.val[k.val]'(by simp)) =
        ∑ j ∈ Finset.range (0#usize).val, firstExtensionTerm openings circle hlen hcircle which.val j k := by
    intro k
    fin_cases k <;> simpa [dots,UScalar.ofNatCore_val_eq,vd] using And.intro nd (And.intro bd vd)
  obtain ⟨out,ho,hout⟩ := first_extension_loop openings circle which 0#usize dots hw (by decide)
    hlen hcircle scan cc inv
  refine ⟨out,?_,hout⟩
  simpa only [aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane,hd,bind_ok,
    aspis_r1_cost_probe.compact.QUERIES,dots] using ho

#print axioms first_extension_window_bound
#print axioms first_extension_loop
#print axioms first_extension_lane_refines
end AspisRefine
