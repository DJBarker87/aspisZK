import RegistryTranslate10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

def SmallLimb12 : PoolV1PairTupleLimbV1 → Prop
  | .Zero => True
  | .Cell source _ => source.cell.row.val < 864

theorem translate_loop_identity12 (original : Slice PoolV1PairTupleLimbV1)
    (small : ∀ limb ∈ original.val, SmallLimb12 limb)
    (iter : core.slice.iter.IterMut PoolV1PairTupleLimbV1)
    (back : core.slice.iter.IterMut PoolV1PairTupleLimbV1 → core.slice.iter.IterMut PoolV1PairTupleLimbV1)
    (hs : iter.slice = original) (hi : iter.i ≤ original.val.length)
    (hb : ∀ im, im.slice = original → (back im).slice = original) :
    translate_aux_tuple_loop iter back ⦃ out => out.slice = original ⦄ := by
  unfold translate_aux_tuple_loop
  apply loop.spec_decr_nat (fun s => original.val.length-s.1.i)
    (fun s => s.1.slice = original ∧ s.1.i ≤ original.val.length ∧
      ∀ im, im.slice = original → (s.2 im).slice = original)
  · rintro ⟨current,back⟩ ⟨hs,hi,hb⟩
    dsimp only at hs hi hb ⊢
    unfold translate_aux_tuple_loop.body
    by_cases hit : current.i < current.slice.val.length
    · have hnext : current.i < current.slice.len := by simpa [Slice.len] using hit
      have bound : current.i < original.val.length := by simpa only [hs] using hit
      have sm := small original.val[current.i] (List.getElem_mem bound)
      have restore (im : core.slice.iter.IterMut PoolV1PairTupleLimbV1) (he : im.slice = original) :
          (back {im with slice := im.slice.setAtNat current.i current.slice.val[current.i]}).slice = original := by
        apply hb
        apply Slice.ext
        simp [Slice.setAtNat,he,hs,List.set_getElem_self]
      simp only [core.slice.iter.IteratorIterMut.next,hnext,↓reduceDIte,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      cases hl : current.slice.val[current.i] with
      | Zero =>
        simp only [hl,spec_ok]
        exact ⟨⟨hs,by omega,fun im he => by simpa only [hl] using restore im he⟩,by omega⟩
      | Cell source offset =>
        have sb : source.cell.row.val < 864 := by simpa only [←hs,hl,SmallLimb12] using sm
        simp only [hl,lift,bind_tc_eq,bind_ok,core.convert.num.FromUsizeU16.from_val_eq,
          ge_iff_le,UScalar.le_equiv,show (864#usize).val = 864 from rfl,
          show ¬864 ≤ source.cell.row.val from (by omega),↓reduceIte,spec_ok]
        exact ⟨⟨hs,by omega,fun im he => by simpa only [hl] using restore im he⟩,by omega⟩
    · have hnext : ¬current.i < current.slice.len := by simpa [Slice.len] using hit
      simp only [core.slice.iter.IteratorIterMut.next,hnext,↓reduceDIte,bind_tc_eq,bind_ok,Aeneas.Std.uncurry,spec_ok]
      exact hb current hs
  · exact ⟨hs,hi,hb⟩

theorem translate_tuple_identity12 (tuple : PoolV1PairCopyTupleV1)
    (hr : tuple.row.val < 864)
    (small : ∀ limb ∈ tuple.limbs.val, SmallLimb12 limb) :
    translate_aux_tuple tuple = ok tuple := by
  have total : translate_aux_tuple tuple ⦃ out => out = tuple ⦄ := by
    unfold translate_aux_tuple
    simp only [lift,bind_tc_eq,bind_ok,core.convert.num.FromUsizeU16.from_val_eq,
      ge_iff_le,UScalar.le_equiv,show (864#usize).val = 864 from rfl,
      show ¬864 ≤ tuple.row.val from (by omega),↓reduceIte,
      MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,Aeneas.Std.uncurry]
    apply spec_bind (translate_loop_identity12 (Array.to_slice tuple.limbs) (by simpa [Array.to_slice] using small) _ _ rfl (by simp) (by intros; assumption))
    intro back hb
    simp only [bind_tc_eq,bind_ok,spec_ok]
    congr
    simp [hb,Array.from_slice,Array.to_slice]
  obtain ⟨out,h,he⟩ := spec_return7 _ _ total
  simpa only [he] using h

#print axioms translate_loop_identity12
#print axioms translate_tuple_identity12
end I2
