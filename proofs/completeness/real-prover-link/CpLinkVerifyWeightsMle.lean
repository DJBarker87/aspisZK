import PlatformWord
import CpLinkVerifyWeightsNew

/-! # Cross-Emission Bridge for `weights.Weights.mle_at` (`ProverAspis` → `AspisX1`)

Proves canonical-preserving cross-emission equivalence (`LiftOk`) for all helpers
of `weights.Weights.mle_at`:
`powers`, `digit_dot`, `Weights.row_product`, `Weights.scalar_factor`,
`Weights.product_rows`, `inactive_groups`, `perm_dot`, `Weights.inactive_tensor`,
`factored_s2_libra_weights`, `libra_at`, `kappa_sum`, and **`weights.Weights.mle_at`**.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8

/-! ## Constants and Small Helpers -/

theorem pa_weights_PERM_eq_x1 :
    ProverAspis.weights.PERM = AspisX1.aspis_r1_cost_probe.weights.PERM := by
  unfold ProverAspis.weights.PERM AspisX1.aspis_r1_cost_probe.weights.PERM; rfl

theorem pa_weights_QUARTER_eq_x1 :
    ProverAspis.weights.QUARTER = AspisX1.aspis_r1_cost_probe.weights.QUARTER := by
  unfold ProverAspis.weights.QUARTER AspisX1.aspis_r1_cost_probe.weights.QUARTER; rfl

theorem canon_weights_QUARTER : PVQM31.CanonM31 ProverAspis.weights.QUARTER := by
  unfold PVQM31.CanonM31 ProverAspis.weights.QUARTER; decide

theorem pa_weights_KINDS_eq_x1 :
    ProverAspis.weights.Weights.product_rows.KINDS =
    AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows.KINDS := by
  unfold ProverAspis.weights.Weights.product_rows.KINDS
    AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows.KINDS; rfl

theorem pa_weights_S2_INACTIVE_GROUPS_eq_x1 :
    ProverAspis.weights.S2_INACTIVE_GROUPS =
    AspisX1.aspis_r1_cost_probe.weights.S2_INACTIVE_GROUPS := by
  unfold ProverAspis.weights.S2_INACTIVE_GROUPS
    AspisX1.aspis_r1_cost_probe.weights.S2_INACTIVE_GROUPS; rfl

theorem pa_weights_S2_INACTIVE_MASKS_eq_x1 :
    ProverAspis.weights.S2_INACTIVE_MASKS =
    AspisX1.aspis_r1_cost_probe.weights.S2_INACTIVE_MASKS := by
  unfold ProverAspis.weights.S2_INACTIVE_MASKS
    AspisX1.aspis_r1_cost_probe.weights.S2_INACTIVE_MASKS; rfl

theorem trWideExact_zero_w :
    trWideExact ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO =
    AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
  unfold trWideExact ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO
    AspisX1.aspis_core.field.wide_exact.WideExact.ZERO
  dsimp only
  rw [trQM31_zero_l]

private theorem fast_reduce_canon (x : U64) (m : U32)
    (h : ProverAspis.fast_pairing.canonical.reduce x = ok m) :
    PVQM31.CanonM31 m := by
  unfold ProverAspis.fast_pairing.canonical.reduce at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  set p64 : U64 := core.convert.num.FromU64U32.from ProverAspis.fast_pairing.canonical.P
  have hp64_val : p64.val = 2147483647 := by
    change (core.convert.num.FromU64U32.from ProverAspis.fast_pairing.canonical.P).val = 2147483647
    unfold ProverAspis.fast_pairing.canonical.P; decide
  have hand_le : ∀ a : U64, (a &&& p64).val ≤ 2147483647 := by
    intro a
    change (a.bv &&& p64.bv).toNat ≤ 2147483647
    rw [BitVec.toNat_and]
    have hp : p64.bv.toNat = 2 ^ 31 - 1 := hp64_val
    rw [hp, Nat.and_two_pow_sub_one_eq_mod]
    have hlt := Nat.mod_lt a.bv.toNat (by decide : 0 < 2 ^ 31)
    omega
  have hshr : ∀ a : U64, (Std.U64.wrapping_shr a 31#u32).val = a.val / 2 ^ 31 := by
    intro a
    change (BitVec.ushiftRight a.bv (31 % 64)).toNat = a.bv.toNat / 2 ^ 31
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hadd_val : ∀ a b : U64, a.val + b.val < 2 ^ 64 →
      (core.num.U64.wrapping_add a b).val = a.val + b.val := by
    intro a b hlt
    change (a.bv + b.bv).toNat = a.bv.toNat + b.bv.toNat
    change a.bv.toNat + b.bv.toNat < 2 ^ 64 at hlt
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
  have hx_lt : x.val < 2 ^ 64 := x.bv.isLt
  set x1 := core.num.U64.wrapping_add (x &&& p64) (Std.U64.wrapping_shr x 31#u32)
  have hx1_lt : x1.val ≤ 2147483647 + 2 ^ 33 := by
    have ha := hand_le x
    have hb := hshr x
    have hsum : (x &&& p64).val + (Std.U64.wrapping_shr x 31#u32).val < 2 ^ 64 := by omega
    rw [hadd_val _ _ hsum]; omega
  set x2 := core.num.U64.wrapping_add (x1 &&& p64) (Std.U64.wrapping_shr x1 31#u32)
  have hx2_lt : x2.val < 2 * 2147483647 := by
    have ha := hand_le x1
    have hb := hshr x1
    have hsum : (x1 &&& p64).val + (Std.U64.wrapping_shr x1 31#u32).val < 2 ^ 64 := by omega
    rw [hadd_val _ _ hsum]; omega
  split at h
  · rename_i hge
    have hm_eq := ok_inj_l h
    subst hm_eq
    have hsub_val : (core.num.U64.wrapping_sub x2 p64).val = x2.val - p64.val := by
      change (x2.bv - p64.bv).toNat = x2.bv.toNat - p64.bv.toNat
      have hle : p64.bv.toNat ≤ x2.bv.toNat := hge
      rw [BitVec.toNat_sub_of_le hle]
    unfold PVQM31.CanonM31
    simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
    have hlt' : (core.num.U64.wrapping_sub x2 p64).val < 2147483647 := by omega
    exact (Nat.mod_le _ _).trans_lt hlt'
  · rename_i hlt
    have hm_eq := ok_inj_l h
    subst hm_eq
    unfold PVQM31.CanonM31
    simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
    have hlt' : x2.val < 2147483647 := by
      have : ¬ (p64.val ≤ x2.val) := hlt; omega
    exact (Nat.mod_le _ _).trans_lt hlt'

theorem pa_kby_finish_lift (d : ProverAspis.fast_pairing.KbyKDot) :
    LiftOk (ProverAspis.fast_pairing.KbyKDot.finish d)
           (AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.finish (HasTr.tr d)) := by
  intro q hq
  refine ⟨by change AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot.finish (trKbyKDot d) = ok (trQM31 q); rw [pa_kby_finish_eq_x1, hq, mapRes_ok], ?_⟩
  unfold ProverAspis.fast_pairing.KbyKDot.finish ProverAspis.fast_pairing.canonical.Dot.finish
    ProverAspis.fast_pairing.qm31_of ProverAspis.fast_pairing.canonical.Q.limbs at hq
  obtain ⟨arr, harr, hqm⟩ := ok_of_bind_ok_l hq
  obtain ⟨s0, _, harr⟩ := ok_of_bind_ok_l harr
  obtain ⟨r0, hr0, harr⟩ := ok_of_bind_ok_l harr
  obtain ⟨s1, _, harr⟩ := ok_of_bind_ok_l harr
  obtain ⟨r1, hr1, harr⟩ := ok_of_bind_ok_l harr
  obtain ⟨s2, _, harr⟩ := ok_of_bind_ok_l harr
  obtain ⟨r2, hr2, harr⟩ := ok_of_bind_ok_l harr
  obtain ⟨s3, _, harr⟩ := ok_of_bind_ok_l harr
  obtain ⟨r3, hr3, harr⟩ := ok_of_bind_ok_l harr
  have harreq := ok_inj_l harr
  subst harreq
  simp only [bind_ok] at hqm
  have hi0 : Array.index_usize (Array.make 4#usize [r0, r1, r2, r3]) 0#usize = ok r0 := by
    unfold Array.index_usize; simp [Array.make]
  have hi1 : Array.index_usize (Array.make 4#usize [r0, r1, r2, r3]) 1#usize = ok r1 := by
    unfold Array.index_usize; simp [Array.make]
  have hi2 : Array.index_usize (Array.make 4#usize [r0, r1, r2, r3]) 2#usize = ok r2 := by
    unfold Array.index_usize; simp [Array.make]
  have hi3 : Array.index_usize (Array.make 4#usize [r0, r1, r2, r3]) 3#usize = ok r3 := by
    unfold Array.index_usize; simp [Array.make]
  simp only [hi0, hi1, hi2, hi3, bind_ok] at hqm
  have hqeq := ok_inj_l hqm
  subst hqeq
  exact ⟨⟨fast_reduce_canon s0 r0 hr0, fast_reduce_canon s1 r1 hr1⟩,
         ⟨fast_reduce_canon s2 r2 hr2, fast_reduce_canon s3 r3 hr3⟩⟩

/-! ## Section 1: `weights.powers` -/

theorem pa_weights_powers_lift (N : Usize)
    (x : ProverAspis.aspis_core.field.wide_exact.WideExact) (hx : CanonWide x) :
    LiftOk
      (ProverAspis.weights.powers N x)
      (AspisX1.aspis_r1_cost_probe.weights.powers N (HasTr.tr x)) := by
  unfold ProverAspis.weights.powers AspisX1.aspis_r1_cost_probe.weights.powers
  dsimp only
  unfold ProverAspis.weights.powers_loop AspisX1.aspis_r1_cost_probe.weights.powers_loop
  have hrep : HasTr.tr (Array.repeat N ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
      Array.repeat N AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
    change mapArray trWideExact _ = _
    rw [mapArray_repeat, trWideExact_zero_w]
  rw [← hrep, ← trWideExact_one]
  refine LiftOk.loop ?_
    (Array.repeat N ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO,
     ProverAspis.aspis_core.field.wide_exact.WideExact.ONE, 0#usize)
    ⟨canon_array_repeat canon_wide_zero, canon_wide_one, trivial⟩
  intro ⟨out, p, i⟩ ⟨hout, hp, _⟩
  unfold ProverAspis.weights.powers_loop.body AspisX1.aspis_r1_cost_probe.weights.powers_loop.body
  apply LiftOkWith.ite
  · intro _
    apply LiftOk.array_index_mut_usize out i hout
    intro _ b1 b2 _ hback
    simp only [uncurry_apply_pair, Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.ite
    · intro _
      have ⟨hb_eq, hb_c⟩ := hback p hp
      rw [← hb_eq]
      exact LiftOkWith.ok (a := ControlFlow.done (b1 p)) hb_c
    · intro _
      apply LiftOkWith.bind (wide_mul_lift p x hp hx); intro p1 hp1
      have ⟨hb_eq, hb_c⟩ := hback p hp
      rw [← hb_eq]
      exact LiftOkWith.ok (a := ControlFlow.cont (b1 p, p1, Std.Usize.wrapping_add i 1#usize))
        ⟨hb_c, hp1, trivial⟩
  · intro _
    exact LiftOkWith.ok (a := ControlFlow.done out) hout

/-! ## Section 2: `digit_dot`, `row_product`, `scalar_factor`, `product_rows` -/

theorem pa_weights_digit_dot_lift
    (digits : Array ProverAspis.aspis_core.field.QM31 4#usize) (hd : HasCanon.canon digits)
    (factors : Array ProverAspis.aspis_core.field.QM31 4#usize) (hf : HasCanon.canon factors) :
    LiftOk
      (ProverAspis.weights.digit_dot digits factors)
      (AspisX1.aspis_r1_cost_probe.weights.digit_dot (HasTr.tr digits) (HasTr.tr factors)) := by
  unfold ProverAspis.weights.digit_dot AspisX1.aspis_r1_cost_probe.weights.digit_dot
  apply LiftOkWith.bind pa_kby_new_lift; intro dot _
  unfold ProverAspis.weights.digit_dot_loop AspisX1.aspis_r1_cost_probe.weights.digit_dot_loop
  refine LiftOk.loop ?_ (({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize), dot)
    ⟨trivial, trivial⟩
  intro ⟨it, d1⟩ _
  unfold ProverAspis.weights.digit_dot_loop.body AspisX1.aspis_r1_cost_probe.weights.digit_dot_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none =>
    apply LiftOkWith.bind (pa_kby_finish_lift d1); intro q hq
    exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok q)) hq
  | some m =>
    apply LiftOkWith.bind (LiftOk.array_index_usize digits m hd); intro q _
    apply LiftOkWith.bind (LiftOk.array_index_usize factors m hf); intro q1 _
    apply LiftOkWith.bind (pa_kby_push_lift d1 q q1); intro ⟨r, d2⟩ _
    cases r with
    | Ok _ => exact LiftOkWith.ok (a := ControlFlow.cont (it1, d2)) ⟨trivial, trivial⟩
    | Err _ => exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse)) trivial

theorem pa_weights_row_product_lift
    (self : ProverAspis.weights.Weights) (hself : CanonWeights self) (k : Usize)
    (digits : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 3#usize) (hd : HasCanon.canon digits) :
    LiftOk
      (ProverAspis.weights.Weights.row_product self k digits)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.row_product (HasTr.tr self) k (HasTr.tr digits)) := by
  unfold ProverAspis.weights.Weights.row_product AspisX1.aspis_r1_cost_probe.weights.Weights.row_product
    ProverAspis.weights.Weights.row_product_loop AspisX1.aspis_r1_cost_probe.weights.Weights.row_product_loop
  rw [← trQM31_one]
  refine LiftOk.loop ?_
    (({ start := 0#usize, «end» := 3#usize } : core.ops.range.Range Usize), ProverAspis.aspis_core.field.QM31.ONE)
    ⟨trivial, canon_qm31_one⟩
  intro ⟨it, prod⟩ ⟨_, hprod⟩
  unfold ProverAspis.weights.Weights.row_product_loop.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.row_product_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok prod)) hprod
  | some d =>
    apply LiftOkWith.bind (LiftOk.array_index_usize digits d hd); intro a ha
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.bind (LiftOk.array_index_usize self.factors k hself.1); intro a1 ha1
    apply LiftOkWith.bind (LiftOk.array_index_usize a1 (Std.Usize.wrapping_add d 2#usize) ha1); intro a2 ha2
    apply LiftOkWith.bind (pa_weights_digit_dot_lift a ha a2 ha2); intro r hr
    apply LiftOkWith.bind (LiftOk.try_branch r hr); intro cf hcf
    cases cf with
    | Continue val =>
      apply LiftOkWith.ite
      · intro _; exact LiftOkWith.ok (a := ControlFlow.cont (it1, val)) ⟨trivial, hcf⟩
      · intro _
        apply LiftOkWith.bind (qm31_mul_lift prod val hprod hcf); intro val1 hval1
        exact LiftOkWith.ok (a := ControlFlow.cont (it1, val1)) ⟨trivial, hval1⟩
    | Break residual =>
      apply LiftOkWith.bind (LiftOk.from_residual residual); intro r1 hr1
      exact LiftOkWith.ok (a := ControlFlow.done r1) hr1

theorem pa_weights_scalar_factor_lift
    (f : Array ProverAspis.aspis_core.field.QM31 4#usize) (hf : HasCanon.canon f)
    (p : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hp : HasCanon.canon p) :
    LiftOk
      (ProverAspis.weights.Weights.scalar_factor f p)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor (HasTr.tr f) (HasTr.tr p)) := by
  unfold ProverAspis.weights.Weights.scalar_factor AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor
  have hloop :
      LiftOk
        (ProverAspis.weights.Weights.scalar_factor_loop f p ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO 0#usize)
        (AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor_loop (HasTr.tr f) (HasTr.tr p)
          AspisX1.aspis_core.field.wide_exact.WideExact.ZERO 0#usize) := by
    unfold ProverAspis.weights.Weights.scalar_factor_loop
      AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor_loop
    rw [← trWideExact_zero_w]
    refine LiftOk.loop ?_ (ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO, 0#usize)
      ⟨canon_wide_zero, trivial⟩
    intro ⟨v, s⟩ ⟨hv, _⟩
    unfold ProverAspis.weights.Weights.scalar_factor_loop.body
      AspisX1.aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body
    apply LiftOkWith.ite
    · intro _
      rw [← pa_weights_PERM_eq_x1]
      apply LiftOkWith.bind_eq; intro i
      apply LiftOkWith.bind (LiftOk.array_index_usize p i hp); intro we hwe
      apply LiftOkWith.bind (LiftOk.array_index_usize f s hf); intro q hq
      apply LiftOkWith.bind (wide_mul_qm31_lift we q hwe hq); intro we1 hwe1
      apply LiftOkWith.bind (wide_add_lift v we1 hv hwe1); intro v1 hv1
      simp only [Aeneas.Std.lift, bind_ok]
      exact LiftOkWith.ok (a := ControlFlow.cont (v1, Std.Usize.wrapping_add s 1#usize)) ⟨hv1, trivial⟩
    · intro _; exact LiftOkWith.ok (a := ControlFlow.done v) hv
  apply LiftOkWith.bind hloop; intro v hv
  rw [← pa_weights_QUARTER_eq_x1]
  exact wide_mul_m31_lift v ProverAspis.weights.QUARTER hv canon_weights_QUARTER

theorem pa_weights_product_rows_lift
    (self : ProverAspis.weights.Weights) (hself : CanonWeights self)
    (ap0 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap0 : HasCanon.canon ap0)
    (ap1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap1 : HasCanon.canon ap1)
    (digits : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 3#usize) (hd : HasCanon.canon digits)
    (parts : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize) (hparts : HasCanon.canon parts) :
    LiftOk
      (ProverAspis.weights.Weights.product_rows self ap0 ap1 digits parts)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows
        (HasTr.tr self) (HasTr.tr ap0) (HasTr.tr ap1) (HasTr.tr digits) (HasTr.tr parts)) := by
  unfold ProverAspis.weights.Weights.product_rows AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows
    ProverAspis.weights.Weights.product_rows_loop AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows_loop
  refine LiftOk.loop ?_ (({ start := 0#usize, «end» := 5#usize } : core.ops.range.Range Usize), parts)
    ⟨trivial, hparts⟩
  intro ⟨it, pts⟩ ⟨_, hpts⟩
  unfold ProverAspis.weights.Weights.product_rows_loop.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.product_rows_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok (), pts)) ⟨trivial, hpts⟩
  | some k =>
    apply LiftOkWith.bind (pa_weights_row_product_lift self hself k digits hd); intro r hr
    apply LiftOkWith.bind (LiftOk.try_branch r hr); intro cf hcf
    cases cf with
    | Continue val =>
      apply LiftOkWith.bind (LiftOk.array_index_usize self.factors k hself.1); intro a ha
      apply LiftOkWith.bind (LiftOk.array_index_usize a 0#usize ha); intro a1 ha1
      apply LiftOkWith.bind (pa_weights_scalar_factor_lift a1 ha1 ap0 hap0); intro we hwe
      apply LiftOkWith.bind (LiftOk.array_index_usize a 1#usize ha); intro a2 ha2
      apply LiftOkWith.bind (pa_weights_scalar_factor_lift a2 ha2 ap1 hap1); intro we1 hwe1
      apply LiftOkWith.bind (wide_mul_lift we we1 hwe hwe1); intro sc hsc
      apply LiftOkWith.bind (wide_mul_qm31_lift sc val hsc hcf); intro we2 hwe2
      rw [← pa_weights_KINDS_eq_x1]
      apply LiftOkWith.bind_eq; intro i
      apply LiftOkWith.bind (LiftOk.array_update pts i we2 hpts hwe2); intro a3 ha3
      exact LiftOkWith.ok (a := ControlFlow.cont (it1, a3)) ⟨trivial, ha3⟩
    | Break residual =>
      apply LiftOkWith.bind (LiftOk.from_residual residual); intro r1 hr1
      exact LiftOkWith.ok (a := ControlFlow.done (r1, pts)) ⟨hr1, hpts⟩

/-! ## Section 3: `inactive_groups`, `perm_dot`, `inactive_tensor` -/

theorem pa_weights_inactive_groups_lift
    (eq : Array ProverAspis.aspis_core.field.QM31 64#usize) (heq : HasCanon.canon eq) :
    LiftOk
      (ProverAspis.weights.inactive_groups eq)
      (AspisX1.aspis_r1_cost_probe.weights.inactive_groups (HasTr.tr eq)) := by
  unfold ProverAspis.weights.inactive_groups AspisX1.aspis_r1_cost_probe.weights.inactive_groups
  dsimp only
  unfold ProverAspis.weights.inactive_groups_loop AspisX1.aspis_r1_cost_probe.weights.inactive_groups_loop
  have hrep : HasTr.tr (Array.repeat 12#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      Array.repeat 12#usize AspisX1.aspis_core.field.QM31.ZERO := by
    change mapArray trQM31 _ = _; rw [mapArray_repeat, trQM31_zero_l]
  rw [← hrep]
  refine LiftOk.loop ?_
    (({ start := 0#usize, «end» := 64#usize } : core.ops.range.Range Usize),
     Array.repeat 12#usize ProverAspis.aspis_core.field.QM31.ZERO)
    ⟨trivial, canon_array_repeat canon_qm31_zero⟩
  intro ⟨it, grp⟩ ⟨_, hgrp⟩
  unfold ProverAspis.weights.inactive_groups_loop.body
    AspisX1.aspis_r1_cost_probe.weights.inactive_groups_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done grp) hgrp
  | some j =>
    rw [← pa_weights_S2_INACTIVE_GROUPS_eq_x1]
    apply LiftOkWith.bind_eq; intro i
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.bind (LiftOk.array_index_usize grp (UScalar.cast .Usize i) hgrp); intro q hq
    apply LiftOkWith.bind (LiftOk.array_index_usize eq j heq); intro q1 hq1
    apply LiftOkWith.bind (qm31_add_lift q q1 hq hq1); intro q2 hq2
    apply LiftOkWith.bind (LiftOk.array_update grp (UScalar.cast .Usize i) q2 hgrp hq2); intro a ha
    exact LiftOkWith.ok (a := ControlFlow.cont (it1, a)) ⟨trivial, ha⟩

theorem pa_weights_perm_dot_lift
    (ap : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap : HasCanon.canon ap)
    (m : Array ProverAspis.aspis_core.field.QM31 16#usize) (hm : HasCanon.canon m) (base : Usize) :
    LiftOk
      (ProverAspis.weights.perm_dot ap m base)
      (AspisX1.aspis_r1_cost_probe.weights.perm_dot (HasTr.tr ap) (HasTr.tr m) base) := by
  unfold ProverAspis.weights.perm_dot AspisX1.aspis_r1_cost_probe.weights.perm_dot
  apply LiftOkWith.bind pa_eby_new_lift; intro dot _
  unfold ProverAspis.weights.perm_dot_loop AspisX1.aspis_r1_cost_probe.weights.perm_dot_loop
  refine LiftOk.loop ?_ (({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize), dot)
    ⟨trivial, trivial⟩
  intro ⟨it, d1⟩ _
  unfold ProverAspis.weights.perm_dot_loop.body AspisX1.aspis_r1_cost_probe.weights.perm_dot_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none =>
    apply LiftOkWith.bind (pa_eby_finish_lift d1); intro we hwe
    exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok we)) hwe
  | some a =>
    rw [← pa_weights_PERM_eq_x1]
    apply LiftOkWith.bind_eq; intro i
    apply LiftOkWith.bind (LiftOk.array_index_usize ap i hap); intro we _
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.bind (LiftOk.array_index_usize m (Std.Usize.wrapping_add a base) hm); intro q _
    apply LiftOkWith.bind (pa_eby_push_lift d1 we q); intro ⟨r, d2⟩ _
    cases r with
    | Ok _ => exact LiftOkWith.ok (a := ControlFlow.cont (it1, d2)) ⟨trivial, trivial⟩
    | Err _ => exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse)) trivial

theorem pa_weights_inactive_tensor_lift
    (ap0 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap0 : HasCanon.canon ap0)
    (ap1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap1 : HasCanon.canon ap1)
    (groups : Array ProverAspis.aspis_core.field.QM31 12#usize) (hgrp : HasCanon.canon groups) :
    LiftOk
      (ProverAspis.weights.Weights.inactive_tensor ap0 ap1 groups)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor (HasTr.tr ap0) (HasTr.tr ap1) (HasTr.tr groups)) := by
  unfold ProverAspis.weights.Weights.inactive_tensor AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor
  dsimp only
  have hrep : HasTr.tr (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      Array.repeat 16#usize AspisX1.aspis_core.field.QM31.ZERO := by
    change mapArray trQM31 _ = _; rw [mapArray_repeat, trQM31_zero_l]
  rw [← hrep]
  have hloop0 :
      LiftOk
        (ProverAspis.weights.Weights.inactive_tensor_loop0 { start := 0#usize, «end» := 12#usize } groups
          (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO))
        (AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0 { start := 0#usize, «end» := 12#usize }
          (HasTr.tr groups) (HasTr.tr (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO))) := by
    unfold ProverAspis.weights.Weights.inactive_tensor_loop0
      AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0
    refine LiftOk.loop ?_
      (({ start := 0#usize, «end» := 12#usize } : core.ops.range.Range Usize),
       Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO)
      ⟨trivial, canon_array_repeat canon_qm31_zero⟩
    intro ⟨it, m⟩ ⟨_, hm⟩
    unfold ProverAspis.weights.Weights.inactive_tensor_loop0.body
      AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0.body
    apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
    cases o with
    | none => exact LiftOkWith.ok (a := ControlFlow.done m) hm
    | some g =>
      have hinner :
          LiftOk
            (ProverAspis.weights.Weights.inactive_tensor_loop0_loop0 { start := 0#usize, «end» := 16#usize } groups m g)
            (AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0_loop0
              { start := 0#usize, «end» := 16#usize } (HasTr.tr groups) (HasTr.tr m) g) := by
        unfold ProverAspis.weights.Weights.inactive_tensor_loop0_loop0
          AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0_loop0
        refine LiftOk.loop ?_ (({ start := 0#usize, «end» := 16#usize } : core.ops.range.Range Usize), m)
          ⟨trivial, hm⟩
        intro ⟨it2, m2⟩ ⟨_, hm2⟩
        unfold ProverAspis.weights.Weights.inactive_tensor_loop0_loop0.body
          AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop0_loop0.body
        apply LiftOkWith.bind_eq; intro ⟨o2, it3⟩
        cases o2 with
        | none => exact LiftOkWith.ok (a := ControlFlow.done m2) hm2
        | some bit =>
          rw [← pa_weights_S2_INACTIVE_MASKS_eq_x1]
          apply LiftOkWith.bind_eq; intro i
          simp only [Aeneas.Std.lift, bind_ok]
          apply LiftOkWith.ite
          · intro _
            apply LiftOkWith.bind (LiftOk.array_index_usize m2 bit hm2); intro q hq
            apply LiftOkWith.bind (LiftOk.array_index_usize groups g hgrp); intro q1 hq1
            apply LiftOkWith.bind (qm31_add_lift q q1 hq hq1); intro q2 hq2
            apply LiftOkWith.bind (LiftOk.array_update m2 bit q2 hm2 hq2); intro a ha
            exact LiftOkWith.ok (a := ControlFlow.cont (it3, a)) ⟨trivial, ha⟩
          · intro _
            exact LiftOkWith.ok (a := ControlFlow.cont (it3, m2)) ⟨trivial, hm2⟩
      apply LiftOkWith.bind hinner; intro m1 hm1
      exact LiftOkWith.ok (a := ControlFlow.cont (it1, m1)) ⟨trivial, hm1⟩
  apply LiftOkWith.bind hloop0; intro m1 hm1
  unfold ProverAspis.weights.Weights.inactive_tensor_loop1
    AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop1
  rw [← trWideExact_zero_w]
  refine LiftOk.loop ?_
    (({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize),
     ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
    ⟨trivial, canon_wide_zero⟩
  intro ⟨it, tot⟩ ⟨_, htot⟩
  unfold ProverAspis.weights.Weights.inactive_tensor_loop1.body
    AspisX1.aspis_r1_cost_probe.weights.Weights.inactive_tensor_loop1.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none =>
    rw [← pa_weights_QUARTER_eq_x1]
    apply LiftOkWith.bind (m31_mul_lift ProverAspis.weights.QUARTER ProverAspis.weights.QUARTER
      canon_weights_QUARTER canon_weights_QUARTER); intro m1_ hm1_
    apply LiftOkWith.bind (wide_mul_m31_lift tot m1_ htot hm1_); intro we hwe
    exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok we)) hwe
  | some b =>
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.bind (pa_weights_perm_dot_lift ap0 hap0 m1 hm1 (Std.Usize.wrapping_mul 4#usize b)); intro r hr
    apply LiftOkWith.bind (LiftOk.try_branch r hr); intro cf hcf
    cases cf with
    | Continue val =>
      rw [← pa_weights_PERM_eq_x1]
      apply LiftOkWith.bind_eq; intro i1
      apply LiftOkWith.bind (LiftOk.array_index_usize ap1 i1 hap1); intro we hwe
      apply LiftOkWith.bind (wide_mul_lift we val hwe hcf); intro we1 hwe1
      apply LiftOkWith.bind (wide_add_lift tot we1 htot hwe1); intro tot1 htot1
      exact LiftOkWith.ok (a := ControlFlow.cont (it1, tot1)) ⟨trivial, htot1⟩
    | Break residual =>
      apply LiftOkWith.bind (LiftOk.from_residual residual); intro r1 hr1
      exact LiftOkWith.ok (a := ControlFlow.done r1) hr1

/-! ## Section 4: `factored_s2_libra_weights`, `libra_at`, `kappa_sum`, `Weights.mle_at` -/

theorem pa_weights_factored_s2_libra_lift
    (ap0 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap0 : HasCanon.canon ap0)
    (ap1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hap1 : HasCanon.canon ap1)
    (extra : Array ProverAspis.aspis_core.field.QM31 2#usize) (hextra : HasCanon.canon extra) :
    LiftOk
      (ProverAspis.weights.factored_s2_libra_weights ap0 ap1 extra)
      (AspisX1.aspis_r1_cost_probe.weights.factored_s2_libra_weights
        (HasTr.tr ap0) (HasTr.tr ap1) (HasTr.tr extra)) := by
  unfold ProverAspis.weights.factored_s2_libra_weights
    AspisX1.aspis_r1_cost_probe.weights.factored_s2_libra_weights
  dsimp only
  unfold ProverAspis.weights.factored_s2_libra_weights_loop
    AspisX1.aspis_r1_cost_probe.weights.factored_s2_libra_weights_loop
  have hrep : HasTr.tr (Array.repeat 4#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
      Array.repeat 4#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
    change mapArray trWideExact _ = _; rw [mapArray_repeat, trWideExact_zero_w]
  rw [← hrep]
  refine LiftOk.loop ?_
    (({ start := 0#usize, «end» := 2#usize } : core.ops.range.Range Usize),
     Array.repeat 4#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
    ⟨trivial, canon_array_repeat canon_wide_zero⟩
  intro ⟨it, lw⟩ ⟨_, hlw⟩
  unfold ProverAspis.weights.factored_s2_libra_weights_loop.body
    AspisX1.aspis_r1_cost_probe.weights.factored_s2_libra_weights_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done lw) hlw
  | some side =>
    apply LiftOkWith.bind (LiftOk.array_index_usize extra side hextra); intro q hq
    rw [← trQM31_one]
    apply LiftOkWith.bind (qm31_mul_lift ProverAspis.aspis_core.field.QM31.ONE q canon_qm31_one hq); intro q1 hq1
    apply LiftOkWith.bind (qm31_mul_lift q1 q hq1 hq); intro q2 hq2
    apply LiftOkWith.bind (qm31_mul_lift q2 q hq2 hq); intro q3 hq3
    apply LiftOkWith.bind (qm31_mul_lift q3 q hq3 hq); intro _ _
    have hmk1 : HasTr.tr (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, q1, q2, q3]) =
        Array.make 4#usize [trQM31 ProverAspis.aspis_core.field.QM31.ONE, HasTr.tr q1, HasTr.tr q2, HasTr.tr q3] :=
      mapArray_make4 trQM31 _ _ _ _
    have hmk1_c : HasCanon.canon (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, q1, q2, q3]) :=
      canon_make4 canon_qm31_one hq1 hq2 hq3
    rw [← hmk1]
    apply LiftOkWith.bind (LiftOk.array_index_usize _ 2#usize hmk1_c); intro q4 hq4
    apply LiftOkWith.bind (qm31_square_lift q4 hq4); intro q41 hq41
    apply LiftOkWith.bind (qm31_square_lift q41 hq41); intro q8 hq8
    apply LiftOkWith.bind (qm31_mul_lift q8 q41 hq8 hq41); intro q12 hq12
    apply LiftOkWith.bind (qm31_square_lift q8 hq8); intro q16 hq16
    apply LiftOkWith.bind (pa_weights_scalar_factor_lift _ hmk1_c ap0 hap0); intro low hlow
    have hmk2 : HasTr.tr (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, q41, q8, q12]) =
        Array.make 4#usize [trQM31 ProverAspis.aspis_core.field.QM31.ONE, HasTr.tr q41, HasTr.tr q8, HasTr.tr q12] :=
      mapArray_make4 trQM31 _ _ _ _
    have hmk2_c : HasCanon.canon (Array.make 4#usize [ProverAspis.aspis_core.field.QM31.ONE, q41, q8, q12]) :=
      canon_make4 canon_qm31_one hq41 hq8 hq12
    rw [← hmk2, ← pa_weights_PERM_eq_x1, ← pa_weights_QUARTER_eq_x1]
    apply LiftOkWith.bind_eq; intro i0
    apply LiftOkWith.bind (LiftOk.array_index_usize ap1 i0 hap1); intro we0 hwe0
    apply LiftOkWith.bind (LiftOk.array_index_usize _ 0#usize hmk2_c); intro q5 hq5
    apply LiftOkWith.bind (wide_mul_qm31_lift we0 q5 hwe0 hq5); intro we1 hwe1
    apply LiftOkWith.bind (wide_mul_m31_lift we1 ProverAspis.weights.QUARTER hwe1 canon_weights_QUARTER); intro t0 ht0
    apply LiftOkWith.bind_eq; intro i1
    apply LiftOkWith.bind (LiftOk.array_index_usize ap1 i1 hap1); intro we2 hwe2
    apply LiftOkWith.bind (LiftOk.array_index_usize _ 1#usize hmk2_c); intro q6 hq6
    apply LiftOkWith.bind (wide_mul_qm31_lift we2 q6 hwe2 hq6); intro we3 hwe3
    apply LiftOkWith.bind (wide_mul_m31_lift we3 ProverAspis.weights.QUARTER hwe3 canon_weights_QUARTER); intro t1 ht1
    apply LiftOkWith.bind_eq; intro i2
    apply LiftOkWith.bind (LiftOk.array_index_usize ap1 i2 hap1); intro we4 hwe4
    apply LiftOkWith.bind (LiftOk.array_index_usize _ 2#usize hmk2_c); intro q7 hq7
    apply LiftOkWith.bind (wide_mul_qm31_lift we4 q7 hwe4 hq7); intro we5 hwe5
    apply LiftOkWith.bind (wide_mul_m31_lift we5 ProverAspis.weights.QUARTER hwe5 canon_weights_QUARTER); intro t2 ht2
    apply LiftOkWith.bind_eq; intro i3
    apply LiftOkWith.bind (LiftOk.array_index_usize ap1 i3 hap1); intro we6 hwe6
    apply LiftOkWith.bind (LiftOk.array_index_usize _ 3#usize hmk2_c); intro q9 hq9
    apply LiftOkWith.bind (wide_mul_qm31_lift we6 q9 hwe6 hq9); intro we7 hwe7
    apply LiftOkWith.bind (wide_mul_m31_lift we7 ProverAspis.weights.QUARTER hwe7 canon_weights_QUARTER); intro t3 ht3
    have hmk3 : HasTr.tr (Array.make 4#usize [t0, t1, t2, t3]) =
        Array.make 4#usize [HasTr.tr t0, HasTr.tr t1, HasTr.tr t2, HasTr.tr t3] :=
      mapArray_make4 trWideExact _ _ _ _
    have hmk3_c : HasCanon.canon (Array.make 4#usize [t0, t1, t2, t3]) :=
      canon_make4 ht0 ht1 ht2 ht3
    rw [← hmk3]
    apply LiftOkWith.bind (LiftOk.array_index_usize _ 0#usize hmk3_c); intro we8 hwe8
    apply LiftOkWith.bind (LiftOk.array_index_usize _ 1#usize hmk3_c); intro we9 hwe9
    apply LiftOkWith.bind (wide_add_lift we8 we9 hwe8 hwe9); intro f2 hf2
    apply LiftOkWith.bind (LiftOk.array_index_usize _ 2#usize hmk3_c); intro we10 hwe10
    apply LiftOkWith.bind (wide_add_lift f2 we10 hf2 hwe10); intro f3 hf3
    apply LiftOkWith.bind (LiftOk.array_index_usize _ 3#usize hmk3_c); intro we11 hwe11
    apply LiftOkWith.bind (wide_add_lift f3 we11 hf3 hwe11); intro all hall
    apply LiftOkWith.ite
    · intro _
      apply LiftOkWith.bind (wide_mul_lift low all hlow hall); intro we12 hwe12
      apply LiftOkWith.bind (LiftOk.array_update lw 0#usize we12 hlw hwe12); intro lw1 hlw1
      apply LiftOkWith.bind (wide_mul_lift low f3 hlow hf3); intro we13 hwe13
      apply LiftOkWith.bind (wide_mul_qm31_lift we13 q16 hwe13 hq16); intro we14 hwe14
      apply LiftOkWith.bind (LiftOk.array_update lw1 1#usize we14 hlw1 hwe14); intro a ha
      exact LiftOkWith.ok (a := ControlFlow.cont (it1, a)) ⟨trivial, ha⟩
    · intro _
      apply LiftOkWith.bind (LiftOk.array_index_usize lw 1#usize hlw); intro we12 hwe12
      apply LiftOkWith.bind (LiftOk.array_index_usize ap1 i3 hap1); intro we13 hwe13
      apply LiftOkWith.bind (wide_mul_m31_lift we13 ProverAspis.weights.QUARTER hwe13 canon_weights_QUARTER); intro we14 hwe14
      apply LiftOkWith.bind (wide_mul_lift low we14 hlow hwe14); intro we15 hwe15
      apply LiftOkWith.bind (wide_add_lift we12 we15 hwe12 hwe15); intro we16 hwe16
      apply LiftOkWith.bind (LiftOk.array_update lw 1#usize we16 hlw hwe16); intro lw1 hlw1
      apply LiftOkWith.bind (wide_mul_lift low all hlow hall); intro we17 hwe17
      apply LiftOkWith.bind (wide_mul_qm31_lift we17 q41 hwe17 hq41); intro we18 hwe18
      apply LiftOkWith.bind (LiftOk.array_update lw1 2#usize we18 hlw1 hwe18); intro lw2 hlw2
      apply LiftOkWith.bind (wide_mul_lift low f2 hlow hf2); intro we19 hwe19
      apply LiftOkWith.bind (qm31_mul_lift q16 q41 hq16 hq41); intro q10 hq10
      apply LiftOkWith.bind (wide_mul_qm31_lift we19 q10 hwe19 hq10); intro we20 hwe20
      apply LiftOkWith.bind (LiftOk.array_update lw2 3#usize we20 hlw2 hwe20); intro a ha
      exact LiftOkWith.ok (a := ControlFlow.cont (it1, a)) ⟨trivial, ha⟩

theorem pa_weights_libra_at_lift
    (libra : Array ProverAspis.aspis_core.field.wide_exact.WideExact 4#usize) (hlib : HasCanon.canon libra)
    (eq : Array ProverAspis.aspis_core.field.QM31 64#usize) (heq : HasCanon.canon eq) :
    LiftOk
      (ProverAspis.weights.libra_at libra eq)
      (AspisX1.aspis_r1_cost_probe.weights.libra_at (HasTr.tr libra) (HasTr.tr eq)) := by
  unfold ProverAspis.weights.libra_at AspisX1.aspis_r1_cost_probe.weights.libra_at
  apply LiftOkWith.bind pa_eby_new_lift; intro dot _
  unfold ProverAspis.weights.libra_at_loop AspisX1.aspis_r1_cost_probe.weights.libra_at_loop
  refine LiftOk.loop ?_ (({ start := 0#usize, «end» := 4#usize } : core.ops.range.Range Usize), dot)
    ⟨trivial, trivial⟩
  intro ⟨it, d1⟩ _
  unfold ProverAspis.weights.libra_at_loop.body AspisX1.aspis_r1_cost_probe.weights.libra_at_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none =>
    apply LiftOkWith.bind (pa_eby_finish_lift d1); intro we hwe
    exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Ok we)) hwe
  | some j =>
    apply LiftOkWith.bind (LiftOk.array_index_usize libra j hlib); intro we _
    apply LiftOkWith.bind (LiftOk.array_index_usize eq j heq); intro q _
    apply LiftOkWith.bind (pa_eby_push_lift d1 we q); intro ⟨r, d2⟩ _
    cases r with
    | Ok _ => exact LiftOkWith.ok (a := ControlFlow.cont (it1, d2)) ⟨trivial, trivial⟩
    | Err _ => exact LiftOkWith.ok (a := ControlFlow.done (core.result.Result.Err ProverAspis.verifier.Error.Parse)) trivial

theorem pa_weights_kappa_sum_lift
    (kappa : ProverAspis.aspis_core.field.wide_exact.WideExact) (hk : CanonWide kappa)
    (parts : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize) (hp : HasCanon.canon parts) :
    LiftOk
      (ProverAspis.weights.kappa_sum kappa parts)
      (AspisX1.aspis_r1_cost_probe.weights.kappa_sum (HasTr.tr kappa) (HasTr.tr parts)) := by
  unfold ProverAspis.weights.kappa_sum AspisX1.aspis_r1_cost_probe.weights.kappa_sum
  apply LiftOkWith.bind (pa_weights_powers_lift 7#usize kappa hk); intro k hk_arr
  unfold ProverAspis.weights.kappa_sum_loop AspisX1.aspis_r1_cost_probe.weights.kappa_sum_loop
  rw [← trWideExact_zero_w]
  refine LiftOk.loop ?_
    (({ start := 0#usize, «end» := 7#usize } : core.ops.range.Range Usize),
     ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
    ⟨trivial, canon_wide_zero⟩
  intro ⟨it, sum⟩ ⟨_, hsum⟩
  unfold ProverAspis.weights.kappa_sum_loop.body AspisX1.aspis_r1_cost_probe.weights.kappa_sum_loop.body
  apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
  cases o with
  | none => exact LiftOkWith.ok (a := ControlFlow.done sum) hsum
  | some kind =>
    apply LiftOkWith.bind (LiftOk.array_index_usize k kind hk_arr); intro we hwe
    apply LiftOkWith.bind (LiftOk.array_index_usize parts kind hp); intro we1 hwe1
    apply LiftOkWith.bind (wide_mul_lift we we1 hwe hwe1); intro we2 hwe2
    apply LiftOkWith.bind (wide_add_lift sum we2 hsum hwe2); intro sum1 hsum1
    exact LiftOkWith.ok (a := ControlFlow.cont (it1, sum1)) ⟨trivial, hsum1⟩

private theorem pa_variant_ne_eq_x1 (v1 v2 : ProverAspis.transport.Variant) :
    core.cmp.PartialEq.ne.trait_default
      AspisX1.aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant
      (trVariant v1) (trVariant v2) =
    core.cmp.PartialEq.ne.trait_default
      ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant v1 v2 := by
  cases v1 <;> cases v2 <;>
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      AspisX1.aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant
      AspisX1.aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      AspisX1.aspis_r1_cost_probe.transport.Variant.read_discriminant
      ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant
      ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      ProverAspis.transport.Variant.read_discriminant
      trVariant <;> simp

theorem pa_weights_mle_at_lift
    (self : ProverAspis.weights.Weights) (hself : CanonWeights self)
    (alpha : Slice ProverAspis.aspis_core.field.wide_exact.WideExact) (halpha : HasCanon.canon alpha)
    (kappa : ProverAspis.aspis_core.field.wide_exact.WideExact) (hkappa : CanonWide kappa)
    (eq : Array ProverAspis.aspis_core.field.QM31 64#usize) (heq : HasCanon.canon eq)
    (digits : Array (Array ProverAspis.aspis_core.field.QM31 4#usize) 3#usize) (hdig : HasCanon.canon digits) :
    LiftOk
      (ProverAspis.weights.Weights.mle_at self alpha kappa eq digits)
      (AspisX1.aspis_r1_cost_probe.weights.Weights.mle_at
        (HasTr.tr self) (HasTr.tr alpha) (HasTr.tr kappa) (HasTr.tr eq) (HasTr.tr digits)) := by
  unfold ProverAspis.weights.Weights.mle_at AspisX1.aspis_r1_cost_probe.weights.Weights.mle_at
  have hne : core.cmp.PartialEq.ne.trait_default
      AspisX1.aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant
      (HasTr.tr self).variant AspisX1.aspis_r1_cost_probe.transport.Variant.S2 =
      core.cmp.PartialEq.ne.trait_default
      ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant
      self.variant ProverAspis.transport.Variant.S2 :=
    pa_variant_ne_eq_x1 self.variant ProverAspis.transport.Variant.S2
  rw [hne]
  apply LiftOkWith.bind_eq; intro b
  apply LiftOkWith.ite
  · intro _
    exact LiftOkWith.ok (a := core.result.Result.Err ProverAspis.verifier.Error.Parse) trivial
  · intro _
    have hlen : Slice.len (HasTr.tr alpha) = Slice.len alpha := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len]
      rw [PlatformWord.usize_ofNatCore_val, PlatformWord.usize_ofNatCore_val]
      change (mapSlice trWideExact alpha).val.length = alpha.val.length
      rw [mapSlice_val, List.length_map]
    rw [hlen]
    apply LiftOkWith.ite
    · intro _
      exact LiftOkWith.ok (a := core.result.Result.Err ProverAspis.verifier.Error.Parse) trivial
    · intro _
      apply LiftOkWith.bind (LiftOk.slice_index_usize alpha 0#usize halpha); intro we hwe
      apply LiftOkWith.bind (pa_weights_powers_lift 4#usize we hwe); intro ap0 hap0
      apply LiftOkWith.bind (LiftOk.slice_index_usize alpha 1#usize halpha); intro we1 hwe1
      apply LiftOkWith.bind (pa_weights_powers_lift 4#usize we1 hwe1); intro ap1 hap1
      dsimp only
      have hrep : HasTr.tr (Array.repeat 7#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
          Array.repeat 7#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
        change mapArray trWideExact _ = _; rw [mapArray_repeat, trWideExact_zero_w]
      rw [← hrep]
      apply LiftOkWith.bind
        (pa_weights_product_rows_lift self hself ap0 hap0 ap1 hap1 digits hdig _
          (canon_array_repeat canon_wide_zero))
      intro ⟨r, parts1⟩ ⟨hr, hparts1⟩
      apply LiftOkWith.bind (LiftOk.try_branch r hr); intro cf _
      cases cf with
      | Continue _ =>
        apply LiftOkWith.bind (pa_weights_inactive_groups_lift eq heq); intro groups hgrp
        apply LiftOkWith.bind (pa_weights_inactive_tensor_lift ap0 hap0 ap1 hap1 groups hgrp); intro r1 hr1
        apply LiftOkWith.bind (LiftOk.try_branch r1 hr1); intro cf1 hcf1
        cases cf1 with
        | Continue val =>
          apply LiftOk.array_index_mut_usize parts1 0#usize hparts1
          intro _ b1 b2 _ hback
          simp only [uncurry_apply_pair]
          apply LiftOkWith.bind (pa_weights_factored_s2_libra_lift ap0 hap0 ap1 hap1 self.extra hself.2.2)
          intro libra hlib
          apply LiftOkWith.bind (pa_weights_libra_at_lift libra hlib eq heq); intro r2 hr2
          apply LiftOkWith.bind (LiftOk.try_branch r2 hr2); intro cf2 hcf2
          cases cf2 with
          | Continue val1 =>
            have ⟨hb_eq, hb_c⟩ := hback val hcf1
            rw [← hb_eq]
            apply LiftOkWith.bind (LiftOk.array_update (b1 val) 4#usize val1 hb_c hcf2); intro parts3 hparts3
            apply LiftOkWith.bind (pa_weights_kappa_sum_lift kappa hkappa parts3 hparts3); intro we2 hwe2
            exact LiftOkWith.ok (a := core.result.Result.Ok we2) hwe2
          | Break residual => exact LiftOk.from_residual residual
        | Break residual => exact LiftOk.from_residual residual
      | Break residual => exact LiftOk.from_residual residual

#print axioms pa_kby_finish_lift
#print axioms pa_weights_mle_at_lift

end CpLink.VerifyBridge
