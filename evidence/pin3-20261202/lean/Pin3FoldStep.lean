import Pin3FoldBase
import Pin3FoldAlgebra
import Pin3FoldFoldTable

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

def FoldedInv
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (cs : Nat → QM31Exact) (round : Nat) (f : host_sumcheck.Folded) : Prop :=
  f.size.val = 2 ^ (10 - round) ∧
  f.plain.val.length = 29 * 2 ^ (10 - round) ∧
  (∀ q ∈ f.plain.val, CanonQM31 q) ∧
  (∀ l < 29, ∀ i < 2 ^ (10 - round),
    absQM31 f.plain.val[l * 2 ^ (10 - round) + i]! =
      foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) cs round i) ∧
  f.absorbed.val.length = 29 * 2 ^ (10 - round) ∧
  (∀ q ∈ f.absorbed.val, CanonQM31 q) ∧
  (∀ l < 29, ∀ i < 2 ^ (10 - round),
    absQM31 f.absorbed.val[l * 2 ^ (10 - round) + i]! =
      foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (absorbedPoint cs) round i)

theorem folded_fold_spec
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (cs : Nat → QM31Exact) (round : U32) (hr : round.val < 10)
    (f : host_sumcheck.Folded) (hf : FoldedInv columns cs round.val f)
    (challenge : aspis_core.field.QM31) (cchal : CanonQM31 challenge)
    (hcs_r : cs round.val = absQM31 challenge) :
    ∃ f', host_sumcheck.Folded.fold f round challenge = ok f' ∧
      FoldedInv columns cs (round.val + 1) f' := by
  rcases hf with ⟨hsize, hplen, cplain, hplain, halen, cabs, habs⟩
  unfold host_sumcheck.Folded.fold
  have habs_chal : ∃ abs_c,
      (if round = 6#u32 then aspis_core.field.QM31.sub aspis_core.field.QM31.ONE challenge
       else if round = 7#u32 then aspis_core.field.QM31.sub aspis_core.field.QM31.ONE challenge
       else ok challenge) = ok abs_c ∧
      CanonQM31 abs_c ∧
      absQM31 abs_c = absorbedPoint cs round.val := by
    by_cases h6 : round = 6#u32
    · obtain ⟨q, hq, cq, aq⟩ := qm31_sub_spec aspis_core.field.QM31.ONE challenge qm31_one_canon cchal
      refine ⟨q, by simp only [h6, ↓reduceIte, hq], cq, ?_⟩
      have hr6 : round.val = 6 := by rw [h6]; rfl
      rw [hr6] at hcs_r ⊢
      simp [aq, qm31_one_abs, absorbedPoint, hcs_r]
    · by_cases h7 : round = 7#u32
      · obtain ⟨q, hq, cq, aq⟩ := qm31_sub_spec aspis_core.field.QM31.ONE challenge qm31_one_canon cchal
        refine ⟨q, by split_ifs <;> exact hq, cq, ?_⟩
        have hr7 : round.val = 7 := by rw [h7]; rfl
        rw [hr7] at hcs_r ⊢
        simp [aq, qm31_one_abs, absorbedPoint, hcs_r]
      · refine ⟨challenge, by simp only [h6, h7, ↓reduceIte], cchal, ?_⟩
        have hne6 : round.val ≠ 6 := fun h => h6 (UScalar.eq_of_val_eq h)
        have hne7 : round.val ≠ 7 := fun h => h7 (UScalar.eq_of_val_eq h)
        simp [absorbedPoint, hne6, hne7, hcs_r]
  obtain ⟨abs_c, habs_c_eq, cabs_c, aabs_c⟩ := habs_chal
  simp only [habs_c_eq, bind_ok]
  have hhalf_eq_pow : 2 ^ (10 - round.val) = 2 * 2 ^ (10 - (round.val + 1)) := by
    have : 10 - round.val = (10 - (round.val + 1)) + 1 := by omega
    rw [this, pow_succ']
  have hhalf_le : 2 ^ (10 - (round.val + 1)) ≤ 512 := by
    have h1 : 2 ^ (10 - (round.val + 1)) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdp : (alloc.vec.Vec.deref f.plain).val = f.plain.val := by simp [alloc.vec.Vec.deref]
  have hda : (alloc.vec.Vec.deref f.absorbed).val = f.absorbed.val := by simp [alloc.vec.Vec.deref]
  have cplain_idx : ∀ i < 29 * f.size.val, CanonQM31 (alloc.vec.Vec.deref f.plain).val[i]! := by
    intro i hi; rw [hdp]
    have hlt : i < f.plain.val.length := by omega
    apply cplain; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
  have cabs_idx : ∀ i < 29 * f.size.val, CanonQM31 (alloc.vec.Vec.deref f.absorbed).val[i]! := by
    intro i hi; rw [hda]
    have hlt : i < f.absorbed.val.length := by omega
    apply cabs; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
  obtain ⟨v, hv, hvlen, cv, av⟩ := fold_table_spec (alloc.vec.Vec.deref f.plain) f.size challenge cchal
    (2 ^ (10 - (round.val + 1))) (by omega) hhalf_le (by rw [hdp]; omega) cplain_idx
  obtain ⟨v1, hv1, hv1len, cv1, av1⟩ := fold_table_spec (alloc.vec.Vec.deref f.absorbed) f.size abs_c cabs_c
    (2 ^ (10 - (round.val + 1))) (by omega) hhalf_le (by rw [hda]; omega) cabs_idx
  have hdiv : ∃ sz', f.size / 2#usize = ok sz' ∧ sz'.val = 2 ^ (10 - (round.val + 1)) := by
    have h2 : ((2#usize : Usize).bv != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro heq
      have h1 : (2#usize : Usize).val = 0 := by
        change (2#usize : Usize).bv.toNat = 0; rw [heq]; rfl
      have h2v : (2#usize : Usize).val = 2 := rfl
      omega
    refine ⟨⟨BitVec.udiv f.size.bv (2#usize : Usize).bv⟩, ?_, ?_⟩
    · change UScalar.div f.size 2#usize = _
      unfold UScalar.div
      simp only [h2, ↓reduceIte]
    · change (BitVec.udiv f.size.bv (2#usize : Usize).bv).toNat = 2 ^ (10 - (round.val + 1))
      have hdiv_nat := @BitVec.toNat_udiv _ f.size.bv (2#usize : Usize).bv
      have h2v : (2#usize : Usize).val = 2 := rfl
      exact hdiv_nat.trans (by change f.size.val / (2#usize : Usize).val = 2 ^ (10 - (round.val + 1)); rw [h2v]; omega)
  obtain ⟨sz', hsz'_eq, hsz'_val⟩ := hdiv
  refine ⟨{ plain := v, absorbed := v1, size := sz' }, by simp only [hv, hv1, hsz'_eq, bind_ok],
    hsz'_val, hvlen, cv, ?_, hv1len, cv1, ?_⟩
  · intro l hl i hi
    rw [av l hl i hi]
    simp only [foldPrefix, foldStep, hdp, hsize, hcs_r]
    have h1 : 10 - (round.val + 1) = 10 - 1 - round.val := by omega
    rw [hplain l hl i (by omega), hplain l hl (2 ^ (10 - (round.val + 1)) + i) (by omega), ← h1]
  · intro l hl i hi
    rw [av1 l hl i hi]
    simp only [foldPrefix, foldStep, hda, hsize, aabs_c]
    have h1 : 10 - (round.val + 1) = 10 - 1 - round.val := by omega
    rw [habs l hl i (by omega), habs l hl (2 ^ (10 - (round.val + 1)) + i) (by omega), ← h1]

#print axioms folded_fold_spec

end Pin3Fold
