import AspisAbsField
import AspisScalarNoWrap

/-! Length and existence for public field serialization; no concrete table
is normalized. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The byte clone is the real Aeneas library implementation, not an opaque
external contract. -/
theorem extend_bytes (out : alloc.vec.Vec U8) (s : Slice U8)
    (hb : out.val.length + s.val.length ≤ Usize.max) :
    ∃ out', alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s = .ok out' ∧
      out'.val = out.val ++ s.val := by
  have hc := List.clone_spec (l := s.val)
    (clone := core.clone.CloneU8.clone) (by intro x hx; rfl)
  obtain ⟨v, hv, he⟩ := result_of_spec _ _ hc
  have hvv : v = ⟨s.val, rfl⟩ := Subtype.ext he.1
  rw [hvv] at hv
  refine ⟨alloc.vec.Vec.from (out.val ++ s.val) (by simpa using hb), ?_, by simp⟩
  simp [alloc.vec.Vec.extend_from_slice, hb, hv]

/-- Whole iterator domain on canonical fields; exhaustion at or beyond the
slice end is handled explicitly. Bounds prevent Vec growth aborts. -/
theorem public_fields_loop_length (it : core.slice.iter.Iter aspis_core.field.M31)
    (out : alloc.vec.Vec U8)
    (hc : ∀ x ∈ it.slice.val, CanonM31 x)
    (hb : out.val.length + 4 * (it.slice.val.length - it.i) ≤ Usize.max) :
    ∃ out', r0.Public.public_bytes.fields_loop it out = .ok (.Ok (), out') ∧
      out'.val.length = out.val.length + 4 * (it.slice.val.length - it.i) := by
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
    obtain ⟨out2, hloop, hlen2⟩ := public_fields_loop_length it1 out1 hc (by
      dsimp only [it1]; omega)
    refine ⟨out2, ?_, by dsimp only [it1] at hlen2; omega⟩
    have hbody : r0.Public.public_bytes.fields_loop.body it out =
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

  · refine ⟨out, ?_, by omega⟩
    unfold r0.Public.public_bytes.fields_loop
    rw [loop.eq_1]
    simp [r0.Public.public_bytes.fields_loop.body,
      core.slice.iter.IteratorSliceIter.next, Slice.len, Slice.length, hi]
termination_by it.slice.val.length - it.i

/-- Canonical public fields serialize successfully and add four bytes each. -/
theorem public_fields_length (out : alloc.vec.Vec U8) (values : Slice aspis_core.field.M31)
    (hc : ∀ x ∈ values.val, CanonM31 x)
    (hb : out.val.length + 4 * values.val.length ≤ Usize.max) :
    ∃ out', r0.Public.public_bytes.fields out values = .ok (.Ok (), out') ∧
      out'.val.length = out.val.length + 4 * values.val.length := by
  simpa only [r0.Public.public_bytes.fields,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok, Nat.sub_zero] using public_fields_loop_length ⟨values, 0⟩ out hc hb

#print axioms extend_bytes
#print axioms public_fields_loop_length
#print axioms public_fields_length
end AspisRefine.Semantic
