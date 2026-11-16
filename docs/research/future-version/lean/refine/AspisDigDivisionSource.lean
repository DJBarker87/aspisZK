import AspisDigDivision

set_option autoImplicit false
namespace AspisRefine.SamplerDivision
open Aeneas Aeneas.Std AspisX1

def wordJoin (r : U64) (w : U32) : U64 :=
  UScalar.or (U64.wrapping_shl r 32#u32) (UScalar.cast .U64 w)
def wordQuot (r : U64) (w : U32) : U32 :=
  UScalar.cast .U32 (⟨BitVec.udiv (wordJoin r w).bv (2147483647#u64).bv⟩ : U64)
def wordRem (r : U64) (w : U32) : U64 :=
  ⟨BitVec.umod (wordJoin r w).bv (2147483647#u64).bv⟩

theorem wordJoin_val (r : U64) (w : U32) (hr : r.val < P) :
    (wordJoin r w).val = dividend r.val w.val := by
  change (U64.wrapping_shl r 32#u32).bv.toNat |||
      (UScalar.cast .U64 w).bv.toNat = _
  rw [show (U64.wrapping_shl r 32#u32).bv.toNat = r.val * B from
    remainder_shift_no_wrap r hr]
  change r.val * B ||| (UScalar.cast .U64 w).val = _
  rw [U32.cast_U64_val_eq]
  simpa [dividend, B, Nat.mul_comm] using (Nat.two_pow_add_eq_or_of_lt w.bv.isLt r.val).symm

theorem wordQuot_val (r : U64) (w : U32) (hr : r.val < P) :
    (wordQuot r w).val = dividend r.val w.val / P := by
  unfold wordQuot
  rw [UScalar.cast_val_eq]
  change ((wordJoin r w).val / P) % B = _
  rw [wordJoin_val r w hr]
  exact Nat.mod_eq_of_lt (step_bounds _ _ hr w.bv.isLt).2.2.2.1

theorem wordRem_val (r : U64) (w : U32) (hr : r.val < P) :
    (wordRem r w).val = dividend r.val w.val % P := by
  change (wordJoin r w).val % P = _
  rw [wordJoin_val r w hr]

theorem wordRem_bound (r : U64) (w : U32) (hr : r.val < P) :
    (wordRem r w).val < P := by
  rw [wordRem_val r w hr]
  exact Nat.mod_lt _ (by decide)

/-- Actual wrapping decrement is exact; this statement is width generic. -/
theorem index_sub_no_wrap (j : Usize) (hj : 0 < j.val) :
    (Usize.wrapping_sub j 1#usize).val = j.val-1 := by
  rw [Usize.wrapping_sub_val_eq]
  have hb : j.val < UScalar.size .Usize := j.hSize
  have hs : 0 < UScalar.size .Usize := by simp [UScalar.size_def]
  change (j.val + (UScalar.size .Usize - 1)) % UScalar.size .Usize = _
  have he : j.val + (UScalar.size .Usize - 1) = (j.val-1) + UScalar.size .Usize := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (show j.val-1 < UScalar.size .Usize by omega)]


theorem divP_eq (d : U64) :
    (d / 2147483647#u64 : Result U64) =
      .ok ⟨BitVec.udiv d.bv (2147483647#u64).bv⟩ := by
  change UScalar.div _ _ = _
  simp [UScalar.div]

theorem remP_eq (d : U64) :
    (d % 2147483647#u64 : Result U64) =
      .ok ⟨BitVec.umod d.bv (2147483647#u64).bv⟩ := by
  change UScalar.rem _ _ = _
  simp [UScalar.rem]

/-- Exact success equation for the pinned emitted division loop body. The
remainder invariant discharges shift/quotient bounds; no field fact is assumed. -/
theorem div_body (rank : Aeneas.Std.Array U32 8#usize) (r : U64) (j : Usize)
    (hj : 0 < j.val) (h8 : j.val ≤ 8) :
    let j' := Usize.wrapping_sub j 1#usize
    let w := SamplerDecode.limb rank ⟨j'.val, by rw [index_sub_no_wrap j hj]; omega⟩
    aspis_r1_cost_probe.sampler.qm31_div_pass_loop.body rank r j =
      .ok (.cont (Array.from (rank.val.set j'.val (wordQuot r w)) (by simp),
        wordRem r w, j')) := by
  dsimp only
  have hi : (Usize.wrapping_sub j 1#usize).val < 8 := by rw [index_sub_no_wrap j hj]; omega
  have hn : j > 0#usize := by change j.val > 0; exact hj
  simp only [aspis_r1_cost_probe.sampler.qm31_div_pass_loop.body, if_pos hn,
    lift, bind_ok, SamplerDecode.index8 rank _ hi]
  have hl : (Usize.wrapping_sub j 1#usize).val < rank.val.length := by simpa using hi
  rw [show core.convert.num.FromU64U32.from aspis_core.field.P = 2147483647#u64 by
    unfold core.convert.num.FromU64U32.from aspis_core.field.P
    rfl]
  let w := SamplerDecode.limb rank ⟨(Usize.wrapping_sub j 1#usize).val, hi⟩
  change (do
    let d ← (wordJoin r w / 2147483647#u64 : Result U64)
    let a ← Array.update rank (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 d)
    let rr ← (wordJoin r w % 2147483647#u64 : Result U64)
    Result.ok (ControlFlow.cont (β := Aeneas.Std.Array U32 8#usize × U64)
      (a, rr, Usize.wrapping_sub j 1#usize))) = _
  simp only [divP_eq, remP_eq, bind_tc_eq, bind_ok]
  simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl, bind_tc_eq, bind_ok]
  rfl


#print axioms wordJoin_val
#print axioms wordQuot_val
#print axioms wordRem_val
#print axioms wordRem_bound
#print axioms index_sub_no_wrap
#print axioms div_body
end AspisRefine.SamplerDivision
