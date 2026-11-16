import AspisPairingRawRefine
import AspisM31InverseRefine

set_option maxRecDepth 4096
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

abbrev dotState (a b c d : U64) : canonical.Dot :=
  { sums := Array.make 4#usize [a,b,c,d] }

abbrev foldRaw (x : U64) : U64 :=
  U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr x 31#u32)

/-- S1 :5481-5482: a fold is exact and <2^34 on every u64, without
canonical-input assumptions. -/
theorem pairing_fold_bound (x : U64) :
    (foldRaw x).val = mersenneFold x.val ∧ (foldRaw x).val < 17179869184 := by
  have hv := reduce_first_no_wrap x
  have hb := mersenneFold_u64_bound x.val (by have := U64.le_max x; omega)
  exact ⟨hv, by change (foldRaw x).val = _ at hv; omega⟩

/-- S1 :5483: no wrap for a state reached after n<4096 pushes.
The bound is a numeric Rust precondition, not a field-equality hypothesis. -/
theorem pairing_accumulate_no_wrap (s r : U64) (n : Nat)
    (hn : n < 4096) (hs : s.val ≤ n * 17179869184) :
    (U64.wrapping_add s (foldRaw r)).val = s.val + (foldRaw r).val ∧
    (U64.wrapping_add s (foldRaw r)).val ≤ (n+1)*17179869184 := by
  have hf := (pairing_fold_bound r).2
  have hsn : s.val ≤ 4095 * 17179869184 :=
    hs.trans (Nat.mul_le_mul_right _ (by omega))
  have hv := u64_add_no_wrap s (foldRaw r) (by omega)
  exact ⟨hv, by rw [hv]; nlinarith⟩

@[simp] theorem array_four_update_0 {α : Type} (a b c d x : α) :
    Array.update (Array.make 4#usize [a,b,c,d]) 0#usize x =
      Result.ok (Array.make 4#usize [x,b,c,d]) := by
  simp [Array.update, Array.make]

@[simp] theorem array_four_update_1 {α : Type} (a b c d x : α) :
    Array.update (Array.make 4#usize [a,b,c,d]) 1#usize x =
      Result.ok (Array.make 4#usize [a,x,c,d]) := by
  simp [Array.update, Array.make]

@[simp] theorem array_four_update_2 {α : Type} (a b c d x : α) :
    Array.update (Array.make 4#usize [a,b,c,d]) 2#usize x =
      Result.ok (Array.make 4#usize [a,b,x,d]) := by
  simp [Array.update, Array.make]

@[simp] theorem array_four_update_3 {α : Type} (a b c d x : α) :
    Array.update (Array.make 4#usize [a,b,c,d]) 3#usize x =
      Result.ok (Array.make 4#usize [a,b,c,x]) := by
  simp [Array.update, Array.make]

/-- Finite four-coordinate emitted loop, including its exhausted-range step. -/
theorem pairing_dot_loop_four (a b c d r s t u : U64) :
    canonical.Dot.push_loop { start := 0#usize, «end» := 4#usize }
      (dotState a b c d) (Array.make 4#usize [r,s,t,u]) =
    Result.ok (dotState (U64.wrapping_add a (foldRaw r))
      (U64.wrapping_add b (foldRaw s))
      (U64.wrapping_add c (foldRaw t))
      (U64.wrapping_add d (foldRaw u))) := by
  have next0 : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := 0#usize, «end» := 4#usize } =
      Result.ok (some 0#usize, { start := 1#usize, «end» := 4#usize }) := by
    obtain ⟨v,hv,he⟩ := usize_range_next_lt 0#usize 4#usize (by decide)
    have ev : v = 1#usize := UScalar.val_eq_imp _ _ (by simpa using hv)
    simpa only [ev] using he
  have next1 : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := 1#usize, «end» := 4#usize } =
      Result.ok (some 1#usize, { start := 2#usize, «end» := 4#usize }) := by
    obtain ⟨v,hv,he⟩ := usize_range_next_lt 1#usize 4#usize (by decide)
    have ev : v = 2#usize := UScalar.val_eq_imp _ _ (by simpa using hv)
    simpa only [ev] using he
  have next2 : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := 2#usize, «end» := 4#usize } =
      Result.ok (some 2#usize, { start := 3#usize, «end» := 4#usize }) := by
    obtain ⟨v,hv,he⟩ := usize_range_next_lt 2#usize 4#usize (by decide)
    have ev : v = 3#usize := UScalar.val_eq_imp _ _ (by simpa using hv)
    simpa only [ev] using he
  have next3 : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := 3#usize, «end» := 4#usize } =
      Result.ok (some 3#usize, { start := 4#usize, «end» := 4#usize }) := by
    obtain ⟨v,hv,he⟩ := usize_range_next_lt 3#usize 4#usize (by decide)
    have ev : v = 4#usize := UScalar.val_eq_imp _ _ (by simpa using hv)
    simpa only [ev] using he
  have next4 := usize_range_next_ge 4#usize 4#usize (by omega)
  unfold canonical.Dot.push_loop
  rw [loop]
  simp [bind_lift, canonical.Dot.push_loop.body, next0, dotState, pairing_P_eq]
  rw [loop]
  simp [bind_lift, canonical.Dot.push_loop.body, next1, dotState, pairing_P_eq]
  rw [loop]
  simp [bind_lift, canonical.Dot.push_loop.body, next2, dotState, pairing_P_eq]
  rw [loop]
  simp [bind_lift, canonical.Dot.push_loop.body, next3, dotState, pairing_P_eq]
  rw [loop]
  simp [bind_lift, canonical.Dot.push_loop.body, next4, dotState, pairing_P_eq]
  rfl

/-- Full-width canonical reduction; the emitted branch subtracts in u64
before narrowing, so the source differs from field.reduce_u64. -/
theorem pairing_reduce_refines (x : U64) :
    ∃ y, canonical.reduce x = Result.ok y ∧ CanonM31 y ∧
      absM31 y = (x.val : M31Exact) := by
  let x1 := foldRaw x
  let x2 := foldRaw x1
  have hv : x2.val = mersenneFold (mersenneFold x.val) := reduce_second_no_wrap x
  have hb := mersenneFold_second_bound (mersenneFold x.val)
    (mersenneFold_u64_bound x.val (by have := U64.le_max x; omega))
  have hx2 : x2.val ≤ P+3 := by omega
  let p := UScalar.cast .U64 aspis_core.field.P
  have hp : p.val = P := by rw [U32.cast_U64_val_eq,emitted_P_val]
  have ep : (p.val : M31Exact) = 0 := by rw [hp]; exact ZMod.natCast_self P
  by_cases h : p.val ≤ x2.val
  · let z := U64.wrapping_sub x2 p
    have vz : z.val = x2.val - p.val := u64_sub_no_wrap _ _ h
    have hz : z.val < 2^UScalarTy.U32.numBits := by rw [vz]; change _ < 4294967296; unfold P at *; omega
    have cz := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 z hz
    refine ⟨UScalar.cast .U32 z, ?_, ?_, ?_⟩
    · simp only [canonical.reduce,pairing_P_eq,bind_lift]
      change (if x2 ≥ p then _ else _) = _
      simp only [ge_iff_le, UScalar.le_equiv] -- scalar comparison is numeric
      rw [if_pos h]
      rfl
    · unfold CanonM31
      rw [cz,vz,hp]
      unfold P at *
      omega
    · unfold absM31
      rw [cz,vz,Nat.cast_sub h,ep,sub_zero,hv,mersenneFold_residue,mersenneFold_residue]
  · have hz : x2.val < 2^UScalarTy.U32.numBits := by change _ < 4294967296; unfold P at *; omega
    have cz := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x2 hz
    refine ⟨UScalar.cast .U32 x2, ?_, ?_, ?_⟩
    · simp only [canonical.reduce,pairing_P_eq,bind_lift]
      change (if x2 ≥ p then _ else _) = _
      simp only [ge_iff_le, UScalar.le_equiv]
      rw [if_neg h]
      rfl
    · unfold CanonM31
      rw [cz]
      omega
    · unfold absM31
      rw [cz,hv,mersenneFold_residue,mersenneFold_residue]

/-- Both observations of a concrete state reduce each coordinate canonically. -/
theorem pairing_dot_finish_refines (a b c d : U64) :
    ∃ z : aspis_core.field.QM31,
      canonical.Dot.finish (dotState a b c d) = Result.ok (qLimbs z) ∧
      CanonQM31 z ∧ absQM31 z = absRaw a b c d := by
  obtain ⟨w, hw, cw, ew⟩ := pairing_reduce_refines a
  obtain ⟨x, hx, cx, ex⟩ := pairing_reduce_refines b
  obtain ⟨y, hy, cy, ey⟩ := pairing_reduce_refines c
  obtain ⟨z, hz, cz, ez⟩ := pairing_reduce_refines d
  refine ⟨⟨⟨w,x⟩,⟨y,z⟩⟩, ?_, ⟨⟨cw,cx⟩,⟨cy,cz⟩⟩, ?_⟩
  · simp only [canonical.Dot.finish, dotState, array_four_0, array_four_1,
      array_four_2, array_four_3, hw, hx, hy, hz, bind_ok, qLimbs]
  · change (⟨⟨absM31 w, absM31 x⟩,⟨absM31 y,absM31 z⟩⟩ : QM31Exact) = _
    rw [ew, ex, ey, ez]
    rfl

theorem pairing_dot_value_eq_finish (s : canonical.Dot) :
    canonical.Dot.value s = canonical.Dot.finish s := by rfl

/-- One emitted push preserves the model sum and the concrete lazy bound. -/
theorem pairing_dot_push_refines (a b c d : U64) (n : Nat)
    (hn : n < 4096)
    (ha : a.val ≤ n*17179869184) (hb : b.val ≤ n*17179869184)
    (hc : c.val ≤ n*17179869184) (hd : d.val ≤ n*17179869184)
    (x y : aspis_core.field.QM31) (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ a' b' c' d' : U64,
      canonical.Dot.push (dotState a b c d) (qLimbs x) (qLimbs y) =
        Result.ok (dotState a' b' c' d') ∧
      a'.val ≤ (n+1)*17179869184 ∧ b'.val ≤ (n+1)*17179869184 ∧
      c'.val ≤ (n+1)*17179869184 ∧ d'.val ≤ (n+1)*17179869184 ∧
      absRaw a' b' c' d' = absRaw a b c d + absQM31 x * absQM31 y := by
  obtain ⟨r,s,t,u,hr,er⟩ := pairing_raw_refines x y hx hy
  have ar := pairing_accumulate_no_wrap a r n hn ha
  have bs := pairing_accumulate_no_wrap b s n hn hb
  have ct := pairing_accumulate_no_wrap c t n hn hc
  have du := pairing_accumulate_no_wrap d u n hn hd
  refine ⟨_,_,_,_, ?_, ar.2,bs.2,ct.2,du.2, ?_⟩
  · simp only [canonical.Dot.push, hr, bind_ok, pairing_dot_loop_four]
  · rw [← er]
    unfold absRaw
    rw [ar.1,bs.1,ct.1,du.1, (pairing_fold_bound r).1,
      (pairing_fold_bound s).1,(pairing_fold_bound t).1,(pairing_fold_bound u).1]
    simp only [Nat.cast_add, mersenneFold_residue]
    rfl

#print axioms pairing_dot_push_refines
#print axioms pairing_fold_bound
#print axioms pairing_accumulate_no_wrap
#print axioms array_four_update_0
#print axioms array_four_update_1
#print axioms array_four_update_2
#print axioms array_four_update_3
#print axioms pairing_dot_loop_four
#print axioms pairing_reduce_refines
#print axioms pairing_dot_finish_refines
#print axioms pairing_dot_value_eq_finish
end AspisRefine
