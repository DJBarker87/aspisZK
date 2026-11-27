import AspisSemanticPublicFields
import AspisRelationEquality
import AspisSamplerCanonical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Success of the source serializer proves canonicality of every remaining
iterator cell; the previously consumed prefix is outside this helper's domain. -/
theorem public_fields_loop_canonical (it : core.slice.iter.Iter aspis_core.field.M31)
    (out out' : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes.fields_loop it out=.ok (.Ok (),out')) :
    ∀ (j : Nat) (hj : j < it.slice.val.length), it.i ≤ j → CanonM31 (it.slice.val[j]'hj) := by
  by_cases hi : it.i < it.slice.val.length
  · let x := it.slice.val[it.i]'hi
    have hn : core.slice.iter.IteratorSliceIter.next it =
        .ok (some x,{it with i:=it.i+1}) := by
      simp [core.slice.iter.IteratorSliceIter.next,Slice.len,hi,Slice.getElem_Nat_eq,x]
    have hb : r0.Public.public_bytes.fields_loop.body it out =
        (if aspis_core.field.P.val ≤ x.val then
          .ok (.done (.Err aspis_core.state_only_prefix.r0.Error.Public,out))
        else do
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out
            (Array.to_slice (core.num.U32.to_le_bytes x))
          Result.ok (.cont ({it with i:=it.i+1},out1))) := by
      simp only [r0.Public.public_bytes.fields_loop.body,hn,uncurry,UScalar.le_equiv,lift,bind_ok]
    unfold r0.Public.public_bytes.fields_loop at h
    rw [loop.eq_1] at h
    simp only [hb] at h
    by_cases hc : x.val ≥ aspis_core.field.P.val
    · simp only [hc,ite_true,bind_tc_eq,bind_ok,bind_tc_ok] at h
      have e := Result.ok_injective h
      have e1 := (Prod.mk.inj e).1
      cases e1
    · have cx : CanonM31 x := by
        simp only [CanonM31]
        have hx := hc
        simp only [aspis_core.field.P,AspisV8R15.ExactTowerBase.P] at hx
        scalar_tac
      simp only [hc,ite_false,lift,bind_tc_eq,bind_ok] at h
      simp only [Aeneas.Std.bind_assoc,bind_ok] at h
      obtain ⟨next,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      try simp only [bind_ok,bind_tc_ok,uncurry] at h
      change r0.Public.public_bytes.fields_loop {it with i:=it.i+1} next=.ok (.Ok (),out') at h
      have rest := public_fields_loop_canonical {it with i:=it.i+1} next out' h
      intro j hj hij
      by_cases e : j=it.i
      · subst j
        exact cx
      · exact rest j hj (by change it.i+1 ≤ j; omega)
  · intro j hj hij
    omega
termination_by it.slice.val.length-it.i

/-- Every field in a successfully serialized slice passed the source's P check. -/
theorem public_fields_canonical (out out' : alloc.vec.Vec U8) (values : Slice aspis_core.field.M31)
    (h : r0.Public.public_bytes.fields out values=.ok (.Ok (),out')) :
    ∀ x ∈ values.val, CanonM31 x := by
  simp only [r0.Public.public_bytes.fields,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at h
  have hc := public_fields_loop_canonical ⟨values,0⟩ out out' h
  intro x hx
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hx
  rw [← e]
  exact hc j hj (by change 0 ≤ j; omega)

#print axioms public_fields_loop_canonical
#print axioms public_fields_canonical
end AspisRefine.Semantic
