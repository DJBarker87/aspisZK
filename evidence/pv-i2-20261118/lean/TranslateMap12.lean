import TranslateIdentity12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
unseal Result

def translatedLimb12 : PoolV1PairTupleLimbV1 → PoolV1PairTupleLimbV1
  | .Zero => .Zero
  | .Cell source offset =>
    if 864 ≤ source.cell.row.val then
      .Cell {source with cell := {source.cell with row := source.cell.row.wrapping_add 48#u16}} offset
    else .Cell source offset

def translatedSlice12 (s : Slice PoolV1PairTupleLimbV1) : Slice PoolV1PairTupleLimbV1 :=
  Slice.from (s.val.map translatedLimb12) (by simpa using Slice.length_ineq s)

theorem translated_restore12 (s : Slice PoolV1PairTupleLimbV1) i (hi : i < s.val.length) :
    (translatedSlice12 s).setAtNat i (translatedLimb12 s.val[i]) = translatedSlice12 s := by
  apply Slice.ext
  have hlen : i < (translatedSlice12 s).val.length := by simpa [translatedSlice12] using hi
  have read : (translatedSlice12 s).val[i] = translatedLimb12 s.val[i] := by
    simp [translatedSlice12]
  simp only [Slice.setAtNat]
  rw [←read]
  simp

def TranslatedSuffix12 (original : Slice PoolV1PairTupleLimbV1) (n : Nat)
    (s : Slice PoolV1PairTupleLimbV1) : Prop :=
  s.val.length = original.val.length ∧ ∀ j, n ≤ j → j < original.val.length →
    s.val[j]! = (translatedSlice12 original).val[j]!

theorem translated_read12 (original : Slice PoolV1PairTupleLimbV1) i
    (hi : i < original.val.length) :
    (translatedSlice12 original).val[i]! = translatedLimb12 original.val[i]! := by
  have hm : i < (translatedSlice12 original).val.length := by simpa [translatedSlice12] using hi
  rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem hm),
    List.getElem!_of_getElem? (List.getElem?_eq_getElem hi)]
  simp [translatedSlice12]

theorem translated_suffix_step12 original s i
    (hi : i < original.val.length) (hs : TranslatedSuffix12 original (i+1) s) :
    TranslatedSuffix12 original i (s.setAtNat i (translatedLimb12 original.val[i]!)) := by
  obtain ⟨len,suffix⟩ := hs
  refine ⟨by simpa [Slice.setAtNat] using len,?_⟩
  intro j hj hb
  by_cases he : j=i
  · subst j
    have ib : i < s.val.length := by omega
    rw [translated_read12 original i hi]
    simp [Slice.setAtNat,List.getElem!_eq_getElem?_getD,ib]
  · have old := suffix j (by omega) hb
    simpa [Slice.setAtNat,List.getElem!_eq_getElem?_getD,List.getElem?_set_ne (by omega : i ≠ j)] using old

theorem translate_loop_map12 (original : Slice PoolV1PairTupleLimbV1)
    (iter : core.slice.iter.IterMut PoolV1PairTupleLimbV1)
    (back : core.slice.iter.IterMut PoolV1PairTupleLimbV1 → core.slice.iter.IterMut PoolV1PairTupleLimbV1)
    (hs : iter.slice = original) (hi : iter.i ≤ original.val.length)
    (hb : ∀ im, TranslatedSuffix12 original iter.i im.slice → (back im).slice = translatedSlice12 original) :
    translate_aux_tuple_loop iter back ⦃ out => out.slice = translatedSlice12 original ⦄ := by
  unfold translate_aux_tuple_loop
  apply loop.spec_decr_nat (fun s => original.val.length-s.1.i)
    (fun s => s.1.slice = original ∧ s.1.i ≤ original.val.length ∧
      ∀ im, TranslatedSuffix12 original s.1.i im.slice → (s.2 im).slice = translatedSlice12 original)
  · rintro ⟨current,back⟩ ⟨hs,hi,hb⟩
    dsimp only at hs hi hb ⊢
    unfold translate_aux_tuple_loop.body
    by_cases hit : current.i < current.slice.val.length
    · have hnext : current.i < current.slice.len := by simpa [Slice.len] using hit
      have bound : current.i < original.val.length := by simpa only [hs] using hit
      have restore (im : core.slice.iter.IterMut PoolV1PairTupleLimbV1)
          (he : TranslatedSuffix12 original (current.i+1) im.slice) :
          (back {im with slice := im.slice.setAtNat current.i (translatedLimb12 current.slice.val[current.i])}).slice = translatedSlice12 original := by
        apply hb
        have eq : current.slice.val[current.i] = original.val[current.i]! := by
          simp only [hs,List.getElem!_of_getElem? (List.getElem?_eq_getElem bound)]
        rw [eq]
        exact translated_suffix_step12 original im.slice current.i bound he
      simp only [core.slice.iter.IteratorIterMut.next,hnext,↓reduceDIte,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      cases hl : current.slice.val[current.i] with
      | Zero =>
        simp only [hl,spec_ok]
        exact ⟨⟨hs,by omega,fun im he => by simpa only [hl,translatedLimb12] using restore im he⟩,by omega⟩
      | Cell source offset =>
        simp only [hl,lift,bind_tc_eq,bind_ok,core.convert.num.FromUsizeU16.from_val_eq,
          ge_iff_le,UScalar.le_equiv,show (864#usize).val = 864 from rfl]
        split_ifs with hrow
        all_goals
          simp only [lift,bind_tc_eq,bind_ok,spec_ok]
          exact ⟨⟨hs,by omega,fun im he => by simpa only [hl,translatedLimb12,hrow,↓reduceIte] using restore im he⟩,by omega⟩
    · have hnext : ¬current.i < current.slice.len := by simpa [Slice.len] using hit
      simp only [core.slice.iter.IteratorIterMut.next,hnext,↓reduceDIte,bind_tc_eq,bind_ok,Aeneas.Std.uncurry,spec_ok]
      apply hb current
      refine ⟨by rw [hs],?_⟩
      intro j hj hbound
      have ib : current.i ≥ original.val.length := by simpa only [hs] using Nat.le_of_not_gt hit
      omega
  · exact ⟨hs,hi,hb⟩

theorem translated_suffix_zero12 original s (h : TranslatedSuffix12 original 0 s) :
    s = translatedSlice12 original := by
  apply Slice.ext
  apply List.ext_getElem (by simpa [translatedSlice12] using h.1)
  intro i hi hm
  have ib : i < original.val.length := by rw [←h.1]; exact hi
  have he := h.2 i (by omega) ib
  simpa only [List.getElem!_of_getElem? (List.getElem?_eq_getElem hi),
    List.getElem!_of_getElem? (List.getElem?_eq_getElem hm)] using he

theorem translate_tuple_map12 (tuple : PoolV1PairCopyTupleV1) :
    ∃ out, translate_aux_tuple tuple = ok out ∧
      out.row = (if 864 ≤ tuple.row.val then tuple.row.wrapping_add 48#u16 else tuple.row) ∧
      out.limbs.val = tuple.limbs.val.map translatedLimb12 := by
  have total : translate_aux_tuple tuple ⦃ out =>
      out.row = (if 864 ≤ tuple.row.val then tuple.row.wrapping_add 48#u16 else tuple.row) ∧
      out.limbs.val = tuple.limbs.val.map translatedLimb12 ⦄ := by
    unfold translate_aux_tuple
    simp only [lift,bind_tc_eq,bind_ok,ge_iff_le,UScalar.le_equiv,
      core.convert.num.FromUsizeU16.from_val_eq,show (864#usize).val=864 from rfl]
    split_ifs <;> simp only [bind_tc_eq,bind_ok,
      MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,Aeneas.Std.uncurry]
    all_goals
      apply spec_bind (translate_loop_map12 (Array.to_slice tuple.limbs) _ _ rfl (by simp) (by
        intro im he
        exact translated_suffix_zero12 _ _ he))
      intro back hb
      simp [bind_tc_eq,bind_ok,spec_ok,Array.from_slice,hb,translatedSlice12,Array.to_slice]
  obtain ⟨out,h,hr,hl⟩ := spec_return7 _ _ total
  exact ⟨out,h,hr,hl⟩

#print axioms translated_restore12
#print axioms translated_read12
#print axioms translated_suffix_step12
#print axioms translate_loop_map12
#print axioms translated_suffix_zero12
#print axioms translate_tuple_map12
end I2
