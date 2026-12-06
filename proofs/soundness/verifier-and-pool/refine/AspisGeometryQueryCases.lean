import AspisGeometryRange

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Complete emitted checked-index result, without a platform-width hypothesis. -/
theorem geometry_fibre_index_cases (v : Usize) :
    aspis_core.r0.domain.FibreIndex.new v = Result.ok
      (if v.val < 262144 then core.result.Result.Ok v
       else core.result.Result.Err aspis_core.r0.Error.IndexOutOfRange) := by
  have hcount : aspis_core.r0.FIBRE_COUNT = Result.ok 262144#usize := by
    unfold aspis_core.r0.FIBRE_COUNT
    change UScalar.shiftLeft_IScalar 1#usize 18#i32 = _
    unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
    have hw : 18 < UScalarTy.Usize.numBits := by
      change 18 < System.Platform.numBits
      have := System.Platform.le_numBits
      omega
    simp only [IScalar.ofInt_val_eq, IScalar.toNat]
    change (if 18 < UScalarTy.Usize.numBits then _ else _) = _
    simp only [hw, ite_true]
    congr 1
    apply UScalar.eq_of_val_eq
    simp [UScalar.val, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (show 262144 < 4294967296 by decide) geometry_word_size_lower)]
  by_cases hv : v.val < 262144 <;> simp [aspis_core.r0.domain.FibreIndex.new,hcount,hv]

/-- An invalid next query cleanly rejects before touching the field or accumulators. -/
theorem geometry_range_step_invalid (start : Usize) (it : core.slice.iter.Iter U32)
    (zs flat : alloc.vec.Vec aspis_core.field.M31)
    (hi : it.i < it.slice.val.length)
    (hq : 262144 ≤ (it.slice.val[it.i]).val) :
    aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body start it zs flat =
      Result.ok (ControlFlow.done (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Query)) := by
  let query := it.slice.val[it.i]
  have hnxt : core.slice.iter.IteratorSliceIter.next it =
      Result.ok (some query,{it with i := it.i+1}) := by
    simp [core.slice.iter.IteratorSliceIter.next,hi,query]
    rfl
  have hu : ¬(UScalar.cast .Usize query).val < 262144 := by
    rw [U32.cast_Usize_val_eq]
    dsimp [query]
    omega
  unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop.body
  rw [hnxt,bind_ok]
  dsimp! only
  simp only [bind_lift]
  rw [geometry_fibre_index_cases]
  simp only [hu,ite_false,bind_ok]
  simp! [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    aspis_r1_cost_probe.verifier.QueryGeometry.for_range.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
    aspis_r1_cost_probe.verifier.QueryGeometry.for_range.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

/-- The successful prefix cannot bypass a later invalid selected query. -/
theorem geometry_iteration_invalid (qs : Slice U32) (start : Usize)
    (hlen : qs.val.length ≤ 22) (bad : Nat) (hb : bad < qs.val.length)
    (hbad : 262144 ≤ (qs.val[bad]).val)
    (hpre : ∀ j (hj : j < bad), (qs.val[j]'(by omega)).val < 262144)
    (i : Nat) (zs flat : alloc.vec.Vec aspis_core.field.M31)
    (hi : i ≤ bad) (hz : zs.val.length = i) (hf : flat.val.length = 5*i) :
    aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop ⟨qs,i⟩ start zs flat =
      Result.ok (core.result.Result.Err aspis_r1_cost_probe.verifier.Error.Query) := by
  generalize hn : bad-i = n
  induction n generalizing i zs flat with
  | zero =>
    have ei : i = bad := by omega
    have hbi : i < qs.val.length := by omega
    have hvi : 262144 ≤ (qs.val[i]).val := by simpa only [ei] using hbad
    unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop
    rw [loop]
    simp only [geometry_range_step_invalid start ⟨qs,i⟩ zs flat (by simpa using hbi) (by simpa using hvi),bind_ok]
  | succ n ih =>
    have hil : i < bad := by omega
    obtain ⟨a,zs1,flat1,hstep,ezs,eflat,ea⟩ := geometry_range_step start ⟨qs,i⟩ zs flat
      (by simp; omega) (by simpa using hpre i hil) (by omega) (by omega)
    have hz1 : zs1.val.length = i+1 := by simp [ezs,hz]
    have hf1 : flat1.val.length = 5*(i+1) := by simp [eflat,hf]; omega
    have hrun := ih (i+1) zs1 flat1 (by omega) hz1 hf1 (by omega)
    unfold aspis_r1_cost_probe.verifier.QueryGeometry.for_range_loop at hrun ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using hrun

#print axioms geometry_fibre_index_cases
#print axioms geometry_range_step_invalid
#print axioms geometry_iteration_invalid
end AspisRefine
