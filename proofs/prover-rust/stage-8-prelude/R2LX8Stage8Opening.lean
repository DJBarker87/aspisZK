import PlatformWord
import R2LX8WideExact

/-!
# Stage 8 Opening Pure Helpers Totality (Exits #1, #2, #6)

Proves totality and output-length invariants for:
- `transport.Variant.row .S2` (maps any `j` to `r < 1024`)
- Exit #1 (`hcoeffs`): `prover.opening_coefficients .S2` (`len = messages.len`)
- `aspis_core.r0.basis.values 512` and `aspis_core.r0.encoder.eval_message` on `WideExact`
- Exit #2 (`hy1`): `prover.opening_claim_bytes`
- Exit #6 (`hq`): `prover.opening_batch` (`len = 1024`).
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem wp_ok_of_spec_x8 {α : Type _} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ a, m = ok a ∧ P a := by
  cases m with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | div => exact (WP.spec_div.mp h).elim
  | vis effect k => exact (WP.spec_vis effect k |>.mp h).elim

theorem range_next_usize_stage8 (_platform : I1.PlatformWord64) (k e : Usize) (hke : k.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := k, «end» := e } =
      ok (some k, { start := Usize.wrapping_add k 1#usize, «end» := e }) := by
  have he_lt : e.val < UScalar.size .Usize := PlatformWord.usize_val_lt_uscalar_size e
  have hmax : UScalar.max .Usize = UScalar.size .Usize - 1 := by
    rw [UScalar.max, UScalar.size_def]
  have h1v : (1#usize).val = 1 := rfl
  have hadd : k.val + (1#usize).val ≤ UScalar.max .Usize := by rw [h1v, hmax]; omega
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.iter.range.UScalarStep.forward_checked core.cmp.PartialOrdUsize
    core.cmp.impls.PartialOrdUsize.lt core.clone.CloneUsize
  have hcmp : (decide (k.val < e.val)) = true := decide_eq_true hke
  simp only [bind_ok, hcmp, ↓reduceIte, hadd, ↓reduceDIte]
  congr 1; congr 1; congr 1
  apply UScalar.eq_of_val_eq
  have hw : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
    rw [Usize.wrapping_add_val_eq, h1v]
    exact Nat.mod_eq_of_lt (by omega)
  simp [hw, h1v]

theorem range_next_usize_done_stage8 (s e : Usize) (hle : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
  have hcmp : (decide (s.val < e.val)) = false := decide_eq_false (by omega)
  simp only [bind_ok, hcmp, Bool.false_eq_true, ↓reduceIte]

theorem vec_push_ok_x8 {α : Type} (_platform : I1.PlatformWord64)
    (v : alloc.vec.Vec α) (x : α) (hfit : v.val.length + 1 ≤ 2 ^ 32 - 1) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val.length = v.val.length + 1 := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  have hlt : v.length < Usize.max := by
    change v.val.length < Usize.max; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega), ?_, ?_⟩
  · unfold alloc.vec.Vec.push
    simp [hlt]
  · simp [alloc.vec.Vec.from_val]

theorem vec_extend_from_slice_u8_ok_x8 (_platform : I1.PlatformWord64)
    (v : alloc.vec.Vec U8) (s : Slice U8)
    (hfit : v.val.length + s.val.length ≤ 2 ^ 32 - 1) :
    ∃ out : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok out ∧
      out.val.length = v.val.length + s.val.length := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  have hfit' : v.length + s.length ≤ Usize.max := by
    change v.val.length + s.val.length ≤ Usize.max; omega
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos hfit']
  have hsp : List.clone core.clone.CloneU8.clone s.val
      ⦃ l => l.val = s.val ∧ l.val.length = s.val.length ⦄ :=
    List.clone_spec (fun _ _ => rfl)
  obtain ⟨l, hl, heq, _⟩ := wp_ok_of_spec_x8 hsp
  refine ⟨alloc.vec.Vec.from (v.val ++ l.val) (by simpa [heq] using hfit'), ?_, ?_⟩
  · simp [hl]
  · simp [alloc.vec.Vec.from_val, heq]

/-! ## 1. `transport.Variant.row .S2` and Exit #1 (`hcoeffs`) -/

private theorem tau_entry_lt_5 (_platform : I1.PlatformWord64) (d : Usize) (hd : d.val < 5) :
    ∃ t : Usize, Array.index_usize transport.TAU d = ok t ∧ t.val < 5 := by
  have h5v : (5#usize).val = 5 := rfl
  obtain ⟨t, ht⟩ := array_index_ok_x8 transport.TAU d (by rw [h5v]; exact hd)
  refine ⟨t, ht, ?_⟩
  have hlen : d.val < transport.TAU.val.length := by rw [transport.TAU.property, h5v]; exact hd
  have hteq : t = transport.TAU.val[d.val]'hlen := by
    have : Array.index_usize transport.TAU d = ok (transport.TAU.val[d.val]'hlen) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hlen]
    rw [ht] at this; simpa using this
  rw [hteq]
  have h0 : (0#usize).val = 0 := rfl
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have h3 : (3#usize).val = 3 := rfl
  have h4 : (4#usize).val = 4 := rfl
  have hdv : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 := by omega
  rcases hdv with h | h | h | h | h <;>
    simp [transport.TAU, h, h0, h1, h2, h3, h4]

private theorem usize_or_lt_1024 (a b : Usize) (ha : a.val < 1024) (hb : b.val < 1024) :
    (a ||| b).val < 1024 := by
  change (a.bv ||| b.bv).toNat < 1024
  rw [BitVec.toNat_or]
  exact Nat.or_lt_two_pow (n := 10) ha hb

private theorem usize_and_3_lt_4 (_platform : I1.PlatformWord64) (x : Usize) :
    (x &&& 3#usize).val < 4 := by
  have h3v : (3#usize).val = 3 := rfl
  have hand : (x &&& 3#usize).val = x.val &&& (3#usize).val :=
    BitVec.toNat_and x.bv (3#usize).bv
  rw [hand, h3v]
  have := Nat.and_le_right (n := x.val) (m := 3)
  omega

private theorem usize_wrapping_shl_lt_1024 (_platform : I1.PlatformWord64)
    (a : Usize) (t : Usize) (ha : a.val < 4) (ht : t.val < 5) :
    (Usize.wrapping_shl a (UScalar.cast .U32 (Usize.wrapping_mul 2#usize t))).val < 1024 := by
  have h2v : (2#usize).val = 2 := rfl
  have hmul : (Usize.wrapping_mul 2#usize t).val = 2 * t.val := by
    simpa [h2v] using PlatformWord.usize_wrapping_mul_val 2#usize t (by rw [h2v]; omega)
  have hcast : (UScalar.cast .U32 (Usize.wrapping_mul 2#usize t)).val = 2 * t.val := by
    rw [PlatformWord.cast_usize_to_u32_val _ (by omega), hmul]
  have hpow : 2 ^ (2 * t.val) ≤ 256 := by
    have : 2 * t.val ≤ 8 := by omega
    calc 2 ^ (2 * t.val) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) this
      _ = 256 := by decide
  have hprod : a.val * 2 ^ (2 * t.val) < 1024 := by nlinarith
  have hshl : (Usize.wrapping_shl a (UScalar.cast .U32 (Usize.wrapping_mul 2#usize t))).val =
      a.val * 2 ^ (2 * t.val) := by
    simpa [hcast] using PlatformWord.usize_wrapping_shl_val a
      (UScalar.cast .U32 (Usize.wrapping_mul 2#usize t))
      (by rw [hcast]; omega) (by rw [hcast]; omega)
  rw [hshl]
  exact hprod

private theorem variant_row_loop_total (platform : I1.PlatformWord64) (j : Usize) :
    ∀ (k : Nat) (s out : Usize),
      s.val + k = 5 → out.val < 1024 →
      ∃ r, transport.Variant.row_loop { start := s, «end» := 5#usize } j out = ok r ∧
           r.val < 1024 := by
  intro k
  induction k with
  | zero =>
    intro s out hs hout
    have h5v : (5#usize).val = 5 := rfl
    unfold transport.Variant.row_loop
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 s 5#usize (by rw [h5v]; omega)
    have hbody : transport.Variant.row_loop.body j { start := s, «end» := 5#usize } out = ok (.done out) := by
      unfold transport.Variant.row_loop.body
      simp only [hnext, bind_ok]
      rfl
    rw [hbody]; simp only [bind_ok]
    exact ⟨out, rfl, hout⟩
  | succ k ih =>
    intro s out hs hout
    have h5v : (5#usize).val = 5 := rfl
    unfold transport.Variant.row_loop
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_stage8 platform s 5#usize (by rw [h5v]; omega)
    obtain ⟨t, ht, ht5⟩ := tau_entry_lt_5 platform s (by omega)
    let i := Usize.wrapping_mul 2#usize s
    let i1 := UScalar.cast .U32 i
    let i2 := Usize.wrapping_shr j i1
    let i3 := i2 &&& 3#usize
    let i5 := Usize.wrapping_mul 2#usize t
    let i6 := UScalar.cast .U32 i5
    let i7 := Usize.wrapping_shl i3 i6
    let out1 := out ||| i7
    have hi3_lt : i3.val < 4 := usize_and_3_lt_4 platform i2
    have hi7_lt : i7.val < 1024 := usize_wrapping_shl_lt_1024 platform i3 t hi3_lt ht5
    have hout1_lt : out1.val < 1024 := usize_or_lt_1024 out i7 hout hi7_lt
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hbody : transport.Variant.row_loop.body j { start := s, «end» := 5#usize } out =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := 5#usize }, out1)) := by
      unfold transport.Variant.row_loop.body
      simp only [hnext, lift, bind_ok]
      show (do let i4 ← Array.index_usize transport.TAU s; ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := 5#usize } : core.ops.range.Range Usize), out ||| Usize.wrapping_shl (Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize s)) &&& 3#usize) (UScalar.cast .U32 (Usize.wrapping_mul 2#usize i4))))) = _
      simp only [ht, bind_tc_eq, bind_ok]
      rfl
    rw [hbody]; simp only [bind_ok]
    exact ih (Usize.wrapping_add s 1#usize) out1 (by omega) hout1_lt

theorem variant_s2_row_total (platform : I1.PlatformWord64) (j : Usize) :
    ∃ r, transport.Variant.row .S2 j = ok r ∧ r.val < 1024 := by
  have heq : transport.Variant.Insts.CoreCmpPartialEqVariant.eq .S2 .D = ok false := by
    simp [transport.Variant.Insts.CoreCmpPartialEqVariant.eq, transport.Variant.read_discriminant]
  unfold transport.Variant.row
  rw [heq]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  have h0v : (0#usize).val = 0 := rfl
  exact variant_row_loop_total platform j 5 0#usize 0#usize (by omega) (by omega)

private theorem variant_s2_coefficients_total (platform : I1.PlatformWord64)
    (rows : Array aspis_core.field.wide_exact.WideExact 1024#usize) :
    ∃ res, transport.Variant.coefficients
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy .S2 rows = ok res := by
  have h1024 : (1024#usize).val = 1024 := rfl
  unfold transport.Variant.coefficients
  have hspec := core.array.from_fn.spec 1024#usize
    (transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy)
    (rows, transport.Variant.S2)
    (fun _ g => g = (rows, transport.Variant.S2))
    (fun _ _ => True)
    rfl
    (by
      intro i g hi hg
      subst hg
      obtain ⟨r, hr, hr1024⟩ := variant_s2_row_total platform i
      obtain ⟨v, hv⟩ := array_index_ok_x8 rows r (by rw [h1024]; exact hr1024)
      show WP.spec (do
        let r' ← transport.Variant.row transport.Variant.S2 i
        let v' ← rows.index_usize r'
        ok (v', (rows, transport.Variant.S2))) _
      simp only [hr, hv, bind_tc_eq, bind_ok]
      exact (WP.spec_ok _).mpr ⟨trivial, rfl⟩)
  obtain ⟨arr, harr, _⟩ := wp_ok_of_spec_x8 hspec
  exact ⟨arr, harr⟩

private theorem opening_coefficients_loop_total (platform : I1.PlatformWord64)
    (messages : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hmsg : messages.val.length ≤ 29) :
    ∀ (k : Nat) (coeffs : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (lane : Usize),
      lane.val + k = messages.val.length →
      coeffs.val.length = lane.val →
      ∃ out, prover.opening_coefficients_loop .S2 messages coeffs lane = ok out ∧
             out.val.length = messages.val.length := by
  intro k
  induction k with
  | zero =>
    intro coeffs lane hlane hclen
    unfold prover.opening_coefficients_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (lane < Slice.len messages) := by
      intro hc; change lane.val < messages.val.length at hc; omega
    have hbody : prover.opening_coefficients_loop.body .S2 messages coeffs lane = ok (.done coeffs) := by
      unfold prover.opening_coefficients_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]
    exact ⟨coeffs, rfl, by omega⟩
  | succ k ih =>
    intro coeffs lane hlane hclen
    unfold prover.opening_coefficients_loop
    rw [loop.eq_def]; dsimp only
    have hlt : lane < Slice.len messages := by change lane.val < messages.val.length; omega
    obtain ⟨a, ha⟩ := slice_index_ok_x8 messages lane (by omega)
    obtain ⟨a1, ha1⟩ := variant_s2_coefficients_total platform a
    obtain ⟨coeffs1, hc1, hc1len⟩ := vec_push_ok_x8 platform coeffs a1 (by omega)
    have hlane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_one_x8 platform lane (by omega)
    have hbody : prover.opening_coefficients_loop.body .S2 messages coeffs lane =
        ok (.cont (coeffs1, Usize.wrapping_add lane 1#usize)) := by
      unfold prover.opening_coefficients_loop.body
      simp only [hlt, ↓reduceIte, ha, ha1, hc1, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih coeffs1 (Usize.wrapping_add lane 1#usize) (by omega) (by omega)

/-- Exit #1 (`hcoeffs`): `prover.opening_coefficients .S2 messages` returns `ok coeffs`
with `coeffs.val.length = messages.val.length`. -/
theorem opening_coefficients_s2_total (platform : I1.PlatformWord64)
    (messages : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hmsg : messages.val.length ≤ 29) :
    ∃ coeffs, prover.opening_coefficients .S2 messages = ok coeffs ∧
              coeffs.val.length = messages.val.length := by
  unfold prover.opening_coefficients
  have h0v : (0#usize).val = 0 := rfl
  exact opening_coefficients_loop_total platform messages hmsg messages.val.length
    (alloc.vec.Vec.with_capacity _ (Slice.len messages)) 0#usize
    (by omega) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])

/-! ## 2. `basis.values`, `eval_message`, and Exit #2 (`hy1`) -/

private theorem basis_double_wide_exact_total (x : aspis_core.field.wide_exact.WideExact) :
    ∃ y, aspis_core.r0.basis.double
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField x = ok y := by
  unfold aspis_core.r0.basis.double
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.add
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.sub
  obtain ⟨sq, hsq⟩ := wide_exact_mul_total x x
  obtain ⟨t, ht⟩ := wide_exact_add_total sq sq
  obtain ⟨r, hr⟩ := wide_exact_sub_total t aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ONE
  simp only [hsq, ht, hr, bind_ok]
  exact ⟨r, rfl⟩

private theorem basis_values_inner_total (platform : I1.PlatformWord64)
    (width : Usize) (factor : aspis_core.field.wide_exact.WideExact) (e : Usize)
    (he : width.val + e.val ≤ 512) :
    ∀ (k : Nat) (s : Usize) (out : Array aspis_core.field.wide_exact.WideExact 512#usize),
      s.val + k = e.val →
      ∃ out', aspis_core.r0.basis.values_loop0_loop0
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        { start := s, «end» := e } out width factor = ok out' := by
  intro k
  induction k with
  | zero =>
    intro s out hs
    unfold aspis_core.r0.basis.values_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_done_stage8 s e (by omega)
    have hbody : aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        width factor { start := s, «end» := e } out = ok (.done out) := by
      unfold aspis_core.r0.basis.values_loop0_loop0.body
      simp only [hnext, bind_ok]
      rfl
    rw [hbody]; simp only [bind_ok]
    exact ⟨out, rfl⟩
  | succ k ih =>
    intro s out hs
    have h512 : (512#usize).val = 512 := rfl
    unfold aspis_core.r0.basis.values_loop0_loop0
    rw [loop.eq_def]; dsimp only
    have hnext := range_next_usize_stage8 platform s e (by omega)
    obtain ⟨t, ht⟩ := array_index_ok_x8 out s (by rw [h512]; omega)
    obtain ⟨t1, ht1⟩ := wide_exact_mul_total t factor
    have hi_val : (Usize.wrapping_add width s).val = width.val + s.val :=
      PlatformWord.usize_wrapping_add_val width s (by omega)
    obtain ⟨a, ha⟩ := array_update_ok_x8 out (Usize.wrapping_add width s) t1 (by rw [h512, hi_val]; omega)
    have hs1v : (Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_one_x8 platform s (by omega)
    have hbody : aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        width factor { start := s, «end» := e } out =
        ok (.cont ({ start := Usize.wrapping_add s 1#usize, «end» := e }, a)) := by
      unfold aspis_core.r0.basis.values_loop0_loop0.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul
      simp only [hnext, lift, bind_ok]
      show (do let t ← out.index_usize s; let t1 ← t.mul factor; let a ← out.update (width.wrapping_add s) t1; ok (ControlFlow.cont (({ start := Usize.wrapping_add s 1#usize, «end» := e } : core.ops.range.Range Usize), a))) = _
      simp only [ht, ht1, ha, bind_tc_eq, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih (Usize.wrapping_add s 1#usize) a (by omega)

private theorem basis_values_outer_total (platform : I1.PlatformWord64) :
    ∀ (fuel : Nat) (out : Array aspis_core.field.wide_exact.WideExact 512#usize)
      (width : Usize) (factor : aspis_core.field.wide_exact.WideExact),
      1 ≤ width.val → 512 - width.val ≤ fuel →
      ∃ out', aspis_core.r0.basis.values_loop0
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        out width factor = ok out' := by
  intro fuel
  induction fuel with
  | zero =>
    intro out width factor _ hfuel
    have h512 : (512#usize).val = 512 := rfl
    unfold aspis_core.r0.basis.values_loop0
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (width < 512#usize) := by intro hc; change width.val < (512#usize).val at hc; omega
    have hbody : aspis_core.r0.basis.values_loop0.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        out width factor = ok (.done out) := by
      unfold aspis_core.r0.basis.values_loop0.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨out, rfl⟩
  | succ fuel ih =>
    intro out width factor hw1 hfuel
    have h512 : (512#usize).val = 512 := rfl
    have h2v : (2#usize).val = 2 := rfl
    unfold aspis_core.r0.basis.values_loop0
    rw [loop.eq_def]; dsimp only
    by_cases hlt : width < 512#usize
    · have hwlt : width.val < 512 := by change width.val < (512#usize).val at hlt; omega
      let rem := Usize.wrapping_sub 512#usize width
      have hrem : rem.val = 512 - width.val := by
        simpa [rem, h512] using PlatformWord.usize_wrapping_sub_val 512#usize width (by rw [h512]; omega)
      let i1 := core.cmp.impls.OrdUsize.min width rem
      have hi1_le : i1.val ≤ 512 - width.val := by
        show (core.cmp.impls.OrdUsize.min width rem).val ≤ 512 - width.val
        unfold core.cmp.impls.OrdUsize.min
        split_ifs with h
        · omega
        · have : width.val ≤ rem.val := by
            have hnot : ¬ (rem.val < width.val) := h
            omega
          omega
      have h0v : (0#usize).val = 0 := rfl
      obtain ⟨out1, hout1⟩ := basis_values_inner_total platform width factor i1 (by omega)
        i1.val 0#usize out (by omega)
      obtain ⟨factor1, hfactor1⟩ := basis_double_wide_exact_total factor
      have hw2 : (Usize.wrapping_mul width 2#usize).val = width.val * 2 := by
        simpa [h2v] using PlatformWord.usize_wrapping_mul_val width 2#usize (by rw [h2v]; omega)
      have hbody : aspis_core.r0.basis.values_loop0.body
          aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
          out width factor = ok (.cont (out1, Usize.wrapping_mul width 2#usize, factor1)) := by
        unfold aspis_core.r0.basis.values_loop0.body
        dsimp only [i1, rem] at hout1
        simp only [hlt, ↓reduceIte, hout1, hfactor1, lift, bind_ok]
      rw [hbody]; simp only [bind_ok]
      exact ih out1 (Usize.wrapping_mul width 2#usize) factor1 (by omega) (by omega)
    · have hbody : aspis_core.r0.basis.values_loop0.body
          aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
          out width factor = ok (.done out) := by
        unfold aspis_core.r0.basis.values_loop0.body; simp only [hlt, ↓reduceIte]
      rw [hbody]; simp only [bind_ok]; exact ⟨out, rfl⟩

private theorem eval_pair_loop_wide_exact_total (platform : I1.PlatformWord64)
    (q : Array aspis_core.field.wide_exact.WideExact 1024#usize)
    (basis : Array aspis_core.field.wide_exact.WideExact 512#usize) :
    ∀ (k : Nat) (p0 p1 : aspis_core.field.wide_exact.WideExact) (idx : Usize),
      idx.val + k = 512 →
      ∃ res, aspis_core.r0.encoder.eval_pair_loop
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        q basis p0 p1 idx = ok res := by
  intro k
  induction k with
  | zero =>
    intro p0 p1 idx hidx
    have h512 : (512#usize).val = 512 := rfl
    unfold aspis_core.r0.encoder.eval_pair_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (idx < 512#usize) := by intro hc; change idx.val < (512#usize).val at hc; omega
    have hbody : aspis_core.r0.encoder.eval_pair_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        q basis p0 p1 idx = ok (.done (p0, p1)) := by
      unfold aspis_core.r0.encoder.eval_pair_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨_, rfl⟩
  | succ k ih =>
    intro p0 p1 idx hidx
    have h512 : (512#usize).val = 512 := rfl
    have h1024 : (1024#usize).val = 1024 := rfl
    have h2v : (2#usize).val = 2 := rfl
    unfold aspis_core.r0.encoder.eval_pair_loop
    rw [loop.eq_def]; dsimp only
    have hlt : idx < 512#usize := by change idx.val < (512#usize).val; omega
    have hi_val : (Usize.wrapping_mul 2#usize idx).val = 2 * idx.val := by
      simpa [h2v] using PlatformWord.usize_wrapping_mul_val 2#usize idx (by rw [h2v]; omega)
    have hi2_val : (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize).val = 2 * idx.val + 1 := by
      have h := usize_wrapping_add_one_x8 platform (Usize.wrapping_mul 2#usize idx) (by omega)
      omega
    obtain ⟨t, ht⟩ := array_index_ok_x8 q (Usize.wrapping_mul 2#usize idx) (by rw [h1024, hi_val]; omega)
    obtain ⟨t1, ht1⟩ := array_index_ok_x8 basis idx (by rw [h512]; omega)
    obtain ⟨t2, ht2⟩ := wide_exact_mul_total t t1
    obtain ⟨p01, hp01⟩ := wide_exact_add_total p0 t2
    obtain ⟨t3, ht3⟩ := array_index_ok_x8 q (Usize.wrapping_add (Usize.wrapping_mul 2#usize idx) 1#usize)
      (by rw [h1024, hi2_val]; omega)
    obtain ⟨t4, ht4⟩ := wide_exact_mul_total t3 t1
    obtain ⟨p11, hp11⟩ := wide_exact_add_total p1 t4
    have hk1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      usize_wrapping_add_one_x8 platform idx (by omega)
    have hbody : aspis_core.r0.encoder.eval_pair_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        q basis p0 p1 idx = ok (.cont (p01, p11, Usize.wrapping_add idx 1#usize)) := by
      unfold aspis_core.r0.encoder.eval_pair_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.add
      simp only [hlt, ↓reduceIte, ht, ht1, ht2, hp01, ht3, ht4, hp11, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih p01 p11 (Usize.wrapping_add idx 1#usize) (by omega)

theorem eval_message_wide_exact_total (platform : I1.PlatformWord64)
    (q : Array aspis_core.field.wide_exact.WideExact 1024#usize)
    (z : aspis_core.r0.domain.Point aspis_core.field.wide_exact.WideExact) :
    ∃ v, aspis_core.r0.encoder.eval_message
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField q z = ok v := by
  have h1v : (1#usize).val = 1 := rfl
  have h0v : (0#usize).val = 0 := rfl
  unfold aspis_core.r0.encoder.eval_message aspis_core.r0.encoder.eval_pair aspis_core.r0.basis.values
  obtain ⟨basis, hbasis⟩ := basis_values_outer_total platform 512
    (Array.repeat 512#usize aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ONE)
    1#usize z.x (by omega) (by omega)
  obtain ⟨⟨p0, p1⟩, hpair⟩ := eval_pair_loop_wide_exact_total platform q basis 512
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ZERO
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ZERO
    0#usize (by omega)
  obtain ⟨t, ht⟩ := wide_exact_mul_total z.y p1
  obtain ⟨r, hr⟩ := wide_exact_add_total p0 t
  simp only [aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField,
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul,
    aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.add,
    hbasis, hpair, bind_ok]
  show ∃ v, (do let t ← z.y.mul p1; p0.add t) = ok v
  simp only [ht, hr, bind_tc_eq, bind_ok]
  exact ⟨r, rfl⟩

private theorem opening_claim_bytes_loop_total (platform : I1.PlatformWord64)
    (htole : ∀ w, ∃ b : Array U8 32#usize, aspis_core.field.wide_exact.WideExact.to_le_bytes w = ok b)
    (coeffs : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (z1 : aspis_core.r0.domain.Point aspis_core.field.wide_exact.WideExact)
    (hlen : coeffs.val.length ≤ 29) :
    ∀ (k : Nat) (bytes : alloc.vec.Vec U8) (lane : Usize),
      lane.val + k = coeffs.val.length →
      bytes.val.length ≤ 32 * lane.val →
      ∃ out, prover.opening_claim_bytes_loop coeffs z1 bytes lane = ok out := by
  intro k
  induction k with
  | zero =>
    intro bytes lane hlane _
    unfold prover.opening_claim_bytes_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (lane < Slice.len coeffs) := by
      intro hc; change lane.val < coeffs.val.length at hc; omega
    have hbody : prover.opening_claim_bytes_loop.body coeffs z1 bytes lane = ok (.done bytes) := by
      unfold prover.opening_claim_bytes_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨bytes, rfl⟩
  | succ k ih =>
    intro bytes lane hlane hblen
    unfold prover.opening_claim_bytes_loop
    rw [loop.eq_def]; dsimp only
    have hlt : lane < Slice.len coeffs := by change lane.val < coeffs.val.length; omega
    obtain ⟨a, ha⟩ := slice_index_ok_x8 coeffs lane (by omega)
    obtain ⟨v, hv⟩ := eval_message_wide_exact_total platform a z1
    obtain ⟨a1, ha1⟩ := htole v
    have h32 : (Array.to_slice a1).val.length = 32 := by
      simpa [Array.to_slice, show (32#usize).val = 32 from rfl] using a1.property
    obtain ⟨bytes1, hb1, hb1len⟩ := vec_extend_from_slice_u8_ok_x8 platform bytes (Array.to_slice a1)
      (by rw [h32]; omega)
    have hlane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_one_x8 platform lane (by omega)
    have hbody : prover.opening_claim_bytes_loop.body coeffs z1 bytes lane =
        ok (.cont (bytes1, Usize.wrapping_add lane 1#usize)) := by
      unfold prover.opening_claim_bytes_loop.body
      simp only [hlt, ↓reduceIte, ha, hv, ha1, hb1, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih bytes1 (Usize.wrapping_add lane 1#usize) (by omega) (by rw [hb1len, h32]; omega)

/-- Exit #2 (`hy1`): `prover.opening_claim_bytes coeffs z1` returns `ok y1`. -/
theorem opening_claim_bytes_total (platform : I1.PlatformWord64)
    (htole : ∀ w, ∃ b : Array U8 32#usize, aspis_core.field.wide_exact.WideExact.to_le_bytes w = ok b)
    (coeffs : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (z1 : aspis_core.r0.domain.Point aspis_core.field.wide_exact.WideExact)
    (hlen : coeffs.val.length ≤ 29) :
    ∃ y1, prover.opening_claim_bytes coeffs z1 = ok y1 := by
  unfold prover.opening_claim_bytes
  have h0v : (0#usize).val = 0 := rfl
  simp only [lift, bind_ok]
  exact opening_claim_bytes_loop_total platform htole coeffs z1 hlen coeffs.val.length
    (alloc.vec.Vec.with_capacity _ _) 0#usize (by omega)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])

/-! ## 3. Exit #6 (`hq`): `prover.opening_batch` -/

private theorem opening_row_loop_total (platform : I1.PlatformWord64)
    (coeffs : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (gp : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (row : Usize) (hlen : coeffs.val.length = 29) (hrow : row.val < 1024) :
    ∀ (k : Nat) (val : aspis_core.field.wide_exact.WideExact) (lane : Usize),
      lane.val + k = 29 →
      ∃ out, prover.opening_row_loop coeffs gp row val lane = ok out := by
  intro k
  induction k with
  | zero =>
    intro val lane hlane
    have h29 : (29#usize).val = 29 := rfl
    unfold prover.opening_row_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (lane < 29#usize) := by intro hc; change lane.val < (29#usize).val at hc; omega
    have hbody : prover.opening_row_loop.body coeffs gp row val lane = ok (.done val) := by
      unfold prover.opening_row_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨val, rfl⟩
  | succ k ih =>
    intro val lane hlane
    have h29 : (29#usize).val = 29 := rfl
    have h1024 : (1024#usize).val = 1024 := rfl
    unfold prover.opening_row_loop
    rw [loop.eq_def]; dsimp only
    have hlt : lane < 29#usize := by change lane.val < (29#usize).val; omega
    obtain ⟨we, hwe⟩ := array_index_ok_x8 gp lane (by rw [h29]; omega)
    obtain ⟨a, ha⟩ := slice_index_ok_x8 coeffs lane (by omega)
    obtain ⟨we1, hwe1⟩ := array_index_ok_x8 a row (by rw [h1024]; exact hrow)
    obtain ⟨we2, hwe2⟩ := wide_exact_mul_total we we1
    obtain ⟨val1, hval1⟩ := wide_exact_add_total val we2
    have hlane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_one_x8 platform lane (by omega)
    have hbody : prover.opening_row_loop.body coeffs gp row val lane =
        ok (.cont (val1, Usize.wrapping_add lane 1#usize)) := by
      unfold prover.opening_row_loop.body
      simp only [hlt, ↓reduceIte, hwe, ha, hwe1, hwe2, hval1, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih val1 (Usize.wrapping_add lane 1#usize) (by omega)

private theorem opening_batch_loop_total (platform : I1.PlatformWord64)
    (coeffs : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (gp : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (hlen : coeffs.val.length = 29) :
    ∀ (k : Nat) (q : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (row : Usize),
      row.val + k = 1024 → q.val.length = row.val →
      ∃ out, prover.opening_batch_loop coeffs gp q row = ok out ∧ out.val.length = 1024 := by
  intro k
  induction k with
  | zero =>
    intro q row hrow hqlen
    have h1024 : (1024#usize).val = 1024 := rfl
    unfold prover.opening_batch_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (row < 1024#usize) := by intro hc; change row.val < (1024#usize).val at hc; omega
    have hbody : prover.opening_batch_loop.body coeffs gp q row = ok (.done q) := by
      unfold prover.opening_batch_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨q, rfl, by omega⟩
  | succ k ih =>
    intro q row hrow hqlen
    have h1024 : (1024#usize).val = 1024 := rfl
    have h0v : (0#usize).val = 0 := rfl
    unfold prover.opening_batch_loop
    rw [loop.eq_def]; dsimp only
    have hlt : row < 1024#usize := by change row.val < (1024#usize).val; omega
    obtain ⟨we, hwe⟩ : ∃ we, prover.opening_row coeffs gp row = ok we := by
      unfold prover.opening_row
      exact opening_row_loop_total platform coeffs gp row hlen (by omega)
        29 aspis_core.field.wide_exact.WideExact.ZERO 0#usize (by omega)
    obtain ⟨q1, hq1, hq1len⟩ := vec_push_ok_x8 platform q we (by omega)
    have hrow1 : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
      usize_wrapping_add_one_x8 platform row (by omega)
    have hbody : prover.opening_batch_loop.body coeffs gp q row =
        ok (.cont (q1, Usize.wrapping_add row 1#usize)) := by
      unfold prover.opening_batch_loop.body
      simp only [hlt, ↓reduceIte, hwe, hq1, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih q1 (Usize.wrapping_add row 1#usize) (by omega) (by omega)

/-- Exit #6 (`hq`): `prover.opening_batch coeffs gp` returns `ok q` with `q.val.length = 1024`. -/
theorem opening_batch_total (platform : I1.PlatformWord64)
    (coeffs : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (gp : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (hlen : coeffs.val.length = 29) :
    ∃ q, prover.opening_batch coeffs gp = ok q ∧ q.val.length = 1024 := by
  unfold prover.opening_batch
  have h0v : (0#usize).val = 0 := rfl
  exact opening_batch_loop_total platform coeffs gp hlen 1024
    (alloc.vec.Vec.with_capacity _ 1024#usize) 0#usize
    (by omega) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, h0v])

#print axioms variant_s2_row_total
#print axioms opening_coefficients_s2_total
#print axioms eval_message_wide_exact_total
#print axioms opening_claim_bytes_total
#print axioms opening_batch_total

end PTOP.R2L.X8
end
