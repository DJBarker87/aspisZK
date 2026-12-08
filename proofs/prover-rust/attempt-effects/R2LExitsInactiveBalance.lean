import R2LExitsNoncanonical

noncomputable section
namespace PTOP.R2L.Exits
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false

/-! ## Exit 1: `prover.count_inactive_balanced` and `prover.inactive_sum_k` -/

theorem count_inactive_balanced_loop_eq (platform : I1.PlatformWord64)
    (columns : Slice (alloc.vec.Vec aspis_core.field.M31))
    (masks : Array U16 64#usize)
    (hlen : columns.val.length ≤ 1024)
    (hzero : ∀ k (hk : k < columns.val.length),
      prover.inactive_sum_m31 (alloc.vec.Vec.deref (columns.val[k]'hk)) masks =
        ok aspis_core.field.M31.ZERO) :
    ∀ n (count index : Usize), index.val + n = columns.val.length →
      count.val = index.val →
      prover.count_inactive_balanced_loop columns masks count index = ok (Slice.len columns) := by
  intro n
  induction n with
  | zero =>
    intro count index hidx hcnt
    have hbody : prover.count_inactive_balanced_loop.body columns masks count index =
        ok (ControlFlow.done count) := by
      unfold prover.count_inactive_balanced_loop.body
      have hnotlt : ¬ (index < Slice.len columns) := by
        change ¬ index.val < columns.val.length
        omega
      simp [hnotlt]
    unfold prover.count_inactive_balanced_loop
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    change count.val = columns.val.length
    omega
  | succ m ih =>
    intro count index hidx hcnt
    have hlt : index < Slice.len columns := by
      change index.val < columns.val.length
      omega
    have hslice : Slice.index_usize columns index = ok (columns.val[index.val]'(by omega)) := by
      unfold Slice.index_usize
      have e : columns[index]? = some (columns.val[index.val]'(by omega)) := by
        rw [Slice.getElem?_Usize_eq]
        exact List.getElem?_eq_getElem (by omega)
      rw [e]
    have hz := hzero index.val (by omega)
    have hcast : UScalar.cast_fromBool .Usize true = 1#usize := by
      apply UScalar.eq_of_val_eq
      rw [PlatformWord.cast_bool_to_usize_val]
      rfl
    have hbody : prover.count_inactive_balanced_loop.body columns masks count index =
        ok (ControlFlow.cont (Std.Usize.wrapping_add count 1#usize,
          Std.Usize.wrapping_add index 1#usize)) := by
      unfold prover.count_inactive_balanced_loop.body
      simp only [hlt, ↓reduceIte, hslice, hz, m31_eq_decide, decide_true, hcast,
        bind_tc_eq, bind_ok, lift]
    have hstep_idx : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      usize_add_one_eq platform index (by omega)
    have hstep_cnt : (Std.Usize.wrapping_add count 1#usize).val = count.val + 1 :=
      usize_add_one_eq platform count (by omega)
    unfold prover.count_inactive_balanced_loop
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact ih (Std.Usize.wrapping_add count 1#usize) (Std.Usize.wrapping_add index 1#usize)
      (by omega) (by omega)

/-- Exit 1a: `prover.count_inactive_balanced` returns `ok (Slice.len columns)` (so `16#usize` on
`c1` and `10#usize` on `mask_only_c1`) whenever every column has zero inactive `M31` sum under
`masks`. -/
theorem count_inactive_balanced_eq_len (platform : I1.PlatformWord64)
    (columns : Slice (alloc.vec.Vec aspis_core.field.M31))
    (masks : Array U16 64#usize)
    (hlen : columns.val.length ≤ 1024)
    (hzero : ∀ k (hk : k < columns.val.length),
      prover.inactive_sum_m31 (alloc.vec.Vec.deref (columns.val[k]'hk)) masks =
        ok aspis_core.field.M31.ZERO) :
    prover.count_inactive_balanced columns masks = ok (Slice.len columns) := by
  unfold prover.count_inactive_balanced
  exact count_inactive_balanced_loop_eq platform columns masks hlen hzero
    columns.val.length 0#usize 0#usize (by simp) rfl

theorem count_inactive_balanced_c1_16 (platform : I1.PlatformWord64)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (masks : Array U16 64#usize)
    (hzero : ∀ k (hk : k < 16),
      prover.inactive_sum_m31 (alloc.vec.Vec.deref (c1.val[k]'(by rw [c1.property]; exact hk))) masks =
        ok aspis_core.field.M31.ZERO) :
    prover.count_inactive_balanced (Array.to_slice c1) masks = ok 16#usize := by
  have hlen : (Array.to_slice c1).val.length = 16 := by simp [Array.to_slice, c1.property]
  have h0 : ∀ k (hk : k < (Array.to_slice c1).val.length),
      prover.inactive_sum_m31 (alloc.vec.Vec.deref ((Array.to_slice c1).val[k]'hk)) masks =
        ok aspis_core.field.M31.ZERO := by
    intro k hk
    have hk16 : k < 16 := by omega
    have hEq : (Array.to_slice c1).val[k]'hk = c1.val[k]'(by rw [c1.property]; exact hk16) := by
      simp [Array.to_slice]
    rw [hEq]
    exact hzero k hk16
  have hmain := count_inactive_balanced_eq_len platform (Array.to_slice c1) masks (by omega) h0
  rw [hmain]
  congr 1
  apply UScalar.eq_of_val_eq
  exact hlen

theorem count_inactive_balanced_mask_only_10 (platform : I1.PlatformWord64)
    (mc1 : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (masks : Array U16 64#usize)
    (hzero : ∀ k (hk : k < 10),
      prover.inactive_sum_m31 (alloc.vec.Vec.deref (mc1.val[k]'(by rw [mc1.property]; exact hk))) masks =
        ok aspis_core.field.M31.ZERO) :
    prover.count_inactive_balanced (Array.to_slice mc1) masks = ok 10#usize := by
  have hlen : (Array.to_slice mc1).val.length = 10 := by simp [Array.to_slice, mc1.property]
  have h0 : ∀ k (hk : k < (Array.to_slice mc1).val.length),
      prover.inactive_sum_m31 (alloc.vec.Vec.deref ((Array.to_slice mc1).val[k]'hk)) masks =
        ok aspis_core.field.M31.ZERO := by
    intro k hk
    have hk10 : k < 10 := by omega
    have hEq : (Array.to_slice mc1).val[k]'hk = mc1.val[k]'(by rw [mc1.property]; exact hk10) := by
      simp [Array.to_slice]
    rw [hEq]
    exact hzero k hk10
  have hmain := count_inactive_balanced_eq_len platform (Array.to_slice mc1) masks (by omega) h0
  rw [hmain]
  congr 1
  apply UScalar.eq_of_val_eq
  exact hlen

/-- Exit 1b: whenever `prover.inactive_sum_k` returns `ok QM31.ZERO` (as ensured by
`balance_qm31_copy_inactive` in Package 4 for `d`, `g`, and `h1_padding`), the comparison
`QM31.eq q QM31.ZERO` returns `ok true`. -/
theorem inactive_sum_k_check_true (values : Slice aspis_core.field.QM31)
    (masks : Array U16 64#usize)
    (hzero : prover.inactive_sum_k values masks = ok aspis_core.field.QM31.ZERO) :
    (do
      let q ← prover.inactive_sum_k values masks
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq q aspis_core.field.QM31.ZERO) =
    ok true := by
  simp only [hzero, qm31_eq_decide, decide_true, bind_tc_eq, bind_ok]

/-! ## Exit 3: `host_commitment.EncodingDomain.new` (input-independent, allocation-only) -/

/-- `host_commitment.EncodingDomain.new` takes NO payment, witness, public input, or entropy
arguments. Whenever its four fixed-size domain-table allocations succeed (environmental
allocation premise, same class as `weights_total` and `evaluation_total` in `R2LAllPayments`),
`EncodingDomain.new` returns `ok (.Ok { xy, levels })` and never exits. -/
theorem encoding_domain_new_ok_of_parts
    (xy : alloc.vec.Vec (aspis_core.r0.domain.Point aspis_core.field.M31))
    (reserved levels1 levels2 : alloc.vec.Vec (alloc.vec.Vec aspis_core.field.M31))
    (first : alloc.vec.Vec aspis_core.field.M31)
    (hpts : host_commitment.domain_points = ok (.Ok xy))
    (hres : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (alloc.vec.Vec aspis_core.field.M31)) 9#usize = ok (.Ok (), reserved))
    (hfirst : host_commitment.domain_first_level (alloc.vec.Vec.deref xy) = ok (.Ok first))
    (hpush : alloc.vec.Vec.push reserved first = ok levels1)
    (happend : host_commitment.domain_append_levels levels1 0#usize = ok (.Ok levels2)) :
    host_commitment.EncodingDomain.new = ok (.Ok { xy := xy, levels := levels2 }) := by
  unfold host_commitment.EncodingDomain.new
  simp only [hpts, hres, hfirst, hpush, happend,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err,
    uncurry_apply_pair, bind_tc_eq, bind_ok]

#print axioms count_inactive_balanced_eq_len
#print axioms count_inactive_balanced_c1_16
#print axioms count_inactive_balanced_mask_only_10
#print axioms inactive_sum_k_check_true
#print axioms encoding_domain_new_ok_of_parts
end PTOP.R2L.Exits
end
