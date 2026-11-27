import AspisSemanticPublicFields
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Source little-endian field bytes, with field order preserved. -/
def fieldBytes (xs : List aspis_core.field.M31) : List U8 :=
  xs.flatMap (fun x => (core.num.U32.to_le_bytes x).val)

theorem public_fields_loop_bytes (it : core.slice.iter.Iter aspis_core.field.M31)
    (out : alloc.vec.Vec U8)
    (hc : ∀ x ∈ it.slice.val, CanonM31 x)
    (hb : out.val.length + 4 * (it.slice.val.length - it.i) ≤ Usize.max) :
    ∃ out', r0.Public.public_bytes.fields_loop it out = .ok (.Ok (), out') ∧
      out'.val = out.val ++ fieldBytes (it.slice.val.drop it.i) := by
  by_cases hi : it.i < it.slice.val.length
  · let x := it.slice.val[it.i]'hi
    have hx : x.val < aspis_core.field.P.val := by
      have h := hc x (List.getElem_mem hi)
      simpa [CanonM31, aspis_core.field.P, AspisV8R15.ExactTowerBase.P] using h
    let bs := (Array.to_slice (core.num.U32.to_le_bytes x))
    have hbl : bs.val.length = 4 := by
      have h := (core.num.U32.to_le_bytes x).property
      simpa [bs, Array.to_slice] using h
    obtain ⟨out1, hext, hout1⟩ := extend_bytes out bs (by omega)
    have hlen1 : out1.val.length = out.val.length + 4 := by
      rw [hout1, List.length_append, hbl]
    let it1 : core.slice.iter.Iter aspis_core.field.M31 := {it with i := it.i + 1}
    obtain ⟨out2, hloop, hlen2⟩ := public_fields_loop_bytes it1 out1 hc (by
      dsimp only [it1]; omega)
    refine ⟨out2, ?_, ?_⟩
    · have hbody : r0.Public.public_bytes.fields_loop.body it out =
          .ok (.cont (it1, out1)) := by
        dsimp only [bs, x] at hx hext
        simp [r0.Public.public_bytes.fields_loop.body,
          core.slice.iter.IteratorSliceIter.next, Slice.len, hi,
          Slice.getElem_Nat_eq, Nat.not_le_of_gt hx,
          Aeneas.Std.lift, hext, it1]
      unfold r0.Public.public_bytes.fields_loop
      rw [loop.eq_1]
      simp only [hbody, bind_ok, bind_tc_ok]
      exact hloop
    · rw [hlen2, hout1, List.append_assoc]
      congr 1
      simp only [bs, Array.to_slice, Slice.from_val, it1]
      change (core.num.U32.to_le_bytes x).val ++
        fieldBytes (it.slice.val.drop (it.i + 1)) = _
      rw [List.drop_eq_getElem_cons hi]
      rfl

  · refine ⟨out, ?_, by simp [List.drop_eq_nil_of_le (by omega : it.slice.val.length ≤ it.i), fieldBytes]⟩
    unfold r0.Public.public_bytes.fields_loop
    rw [loop.eq_1]
    simp [r0.Public.public_bytes.fields_loop.body,
      core.slice.iter.IteratorSliceIter.next, Slice.len, Slice.length, hi]
termination_by it.slice.val.length - it.i

/-- Canonical public fields serialize successfully and add four bytes each. -/
theorem public_fields_bytes (out : alloc.vec.Vec U8) (values : Slice aspis_core.field.M31)
    (hc : ∀ x ∈ values.val, CanonM31 x)
    (hb : out.val.length + 4 * values.val.length ≤ Usize.max) :
    ∃ out', r0.Public.public_bytes.fields out values = .ok (.Ok (), out') ∧
      out'.val = out.val ++ fieldBytes values.val := by
  simpa only [r0.Public.public_bytes.fields,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok, Nat.sub_zero, List.drop_zero] using public_fields_loop_bytes ⟨values, 0⟩ out hc hb


#print axioms public_fields_loop_bytes
#print axioms public_fields_bytes
end AspisRefine.Semantic
