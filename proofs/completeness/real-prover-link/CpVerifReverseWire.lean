import CpVerifReverseLift
import CpLinkVerifySemantic

/-! # Stage 3A Wire & Transcript Reverse Bridges (`Prefix.parse`, `decode_k`, `public_transcript`, `r1_wire.begin`)

Split out of `CpVerifReverseSemantic` so each module stays well below the 6 GiB memory envelope.
Provides reverse (`AspisX1` → `ProverAspis`) bridges for:
- Field & circle sampling (`M31.neg`, `M31.reduce_u64`, `M31.inv`, `CM31.*`, `QM31.try_inv`, `circle_sample`)
- Wire prefix parsing (`r1_wire.Prefix.parse`, `ValidRecordFields`, `ValidPrefixRecords`, `ValidatedRecord.decode_k`)
- Public serialization & transcript (`r0.Public.public_bytes`, `r1_semantic.public_transcript`, `r1_wire.begin`, `semantic_validated`, `circle_validated`)

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpVerif.Reverse

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 CpLink.VerifyBridge CpVerif

/-! ## 1. Local Helpers & `PABoxClaims3Ok` Contract -/

/-- ProverAspis counterpart of `X1BoxClaims3Ok`: `Vec::into_boxed_slice` followed by
`Box<[T]>::try_into::<[T; 3]>` succeeds on any 3-element `Vec` in `ProverAspis`. -/
def PABoxClaims3Ok : Prop :=
  ∀ (v : alloc.vec.Vec (Array ProverAspis.aspis_core.field.QM31 29#usize)),
    v.val.length = 3 →
    ∃ s a,
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = ok s ∧
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize s = ok (.Ok a)

theorem branch_ok_bind_rs {α ε γ : Type _} (v : α)
    (k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → Result γ) :
    Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok v : core.result.Result α ε)) k =
    k (core.ops.control_flow.ControlFlow.Continue v) := by
  change Aeneas.Std.bind (ok _) k = _; rw [bind_ok]

theorem let_prod_branch_ok_rs {α β ε γ : Type _} (v : α) (t : β)
    (k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → β → Result γ) :
    (do
      let (r, s) := ((core.result.Result.Ok v : core.result.Result α ε), t)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      k cf s) = k (core.ops.control_flow.ControlFlow.Continue v) t := by
  change Aeneas.Std.bind (ok _) _ = _; rw [bind_ok]

theorem let_prod3_rs {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

theorem let_prod4_rs {α β γ δ ρ : Type _} (a : α) (b : β) (c : γ) (d : δ)
    (f : α → β → γ → δ → Result ρ) :
    (do let (x, y, z, w) := (a, b, c, d); f x y z w) = f a b c d := rfl

theorem mapSlice_id_rs {α : Type _} (s : Slice α) : mapSlice id s = s := by
  apply Slice.ext; simp [mapSlice_val]

theorem mapVec_id_rs {α : Type _} (v : alloc.vec.Vec α) : mapVec id v = v := by
  rcases v with ⟨l, hl⟩; simp [mapVec]

theorem trQM31_one_rs :
    trQM31 ProverAspis.aspis_core.field.QM31.ONE = AspisX1.aspis_core.field.QM31.ONE := by
  unfold ProverAspis.aspis_core.field.QM31.ONE AspisX1.aspis_core.field.QM31.ONE; rfl

theorem hsz_usize_rs : 2 ^ 32 ≤ UScalar.size UScalarTy.Usize := by
  rw [UScalar.size]; exact PlatformWord.two_pow_32_le_two_pow_usize_numBits

theorem match_u8_25_rs {α : Type _} (a b : α) (c : U8 → α) :
    (match (25#u8 : U8) with | 25#uscalar => a | 26#uscalar => b | x => c x) = a := rfl

theorem match_u8_26_rs {α : Type _} (a b : α) (c : U8 → α) :
    (match (26#u8 : U8) with | 25#uscalar => a | 26#uscalar => b | x => c x) = b := rfl

private theorem rev_ok_triv {α β : Type} {tr : α → β} {P : α → Prop} {a : α} {b : β}
    (hb : tr a = b) (ha : P a) : RevLiftOkWith tr P (ok a) (ok b) :=
  RevLiftOkWith.ok hb ha

theorem revLiftOkWith_try_branch_cases
    {α β ε₁ ε₂ γ δ : Type} {tr2 : γ → δ} {Q : γ → Prop}
    (trA : α → β) (trE : ε₁ → ε₂) (PA : α → Prop)
    {r : core.result.Result α ε₁}
    {k1 : core.ops.control_flow.ControlFlow (core.result.Result Never ε₁) α → Result γ}
    {k2 : core.ops.control_flow.ControlFlow (core.result.Result Never ε₂) β → Result δ}
    (hr : match r with | .Ok a => PA a | .Err _ => True)
    (hBreak : ∀ res, RevLiftOkWith tr2 Q (k1 (.Break res)) (k2 (.Break (mapCoreResult id trE res))))
    (hCont : ∀ a, PA a → RevLiftOkWith tr2 Q (k1 (.Continue a)) (k2 (.Continue (trA a)))) :
    RevLiftOkWith tr2 Q
      (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k1)
      (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (mapCoreResult trA trE r)) k2) := by
  cases r with
  | Ok a =>
    intro b hb
    unfold core.result.Result.Insts.CoreOpsTry.branch at hb ⊢
    dsimp only [mapCoreResult] at hb ⊢
    rw [bind_ok] at hb ⊢
    exact hCont a hr b hb
  | Err e =>
    intro b hb
    unfold core.result.Result.Insts.CoreOpsTry.branch at hb ⊢
    dsimp only [mapCoreResult] at hb ⊢
    rw [bind_ok] at hb ⊢
    exact hBreak (.Err e) b hb

theorem revLiftOkWith_from_residual {α β ε₁ ε₂ : Type}
    (trA : α → β) (trE : ε₁ → ε₂) (PA : α → Prop)
    (res : core.result.Result Never ε₁) :
    RevLiftOkWith (mapCoreResult trA trE)
      (fun r => match r with | .Ok a => PA a | .Err _ => True)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame ε₁) res)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame ε₂)
        (mapCoreResult id trE res)) := by
  cases res with
  | Ok n => nomatch n
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      core.convert.FromSame core.convert.FromSame.from
    dsimp only [mapCoreResult]
    simp only [bind_tc_ok]
    exact RevLiftOkWith.ok rfl trivial

theorem pa_cm31_eq_eq_rs (a b : ProverAspis.aspis_core.field.CM31) :
    ProverAspis.aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq a b =
      AspisX1.aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq (trCM31 a) (trCM31 b) := by
  unfold ProverAspis.aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
    AspisX1.aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq; rfl

theorem pa_qm31_eq_eq_rs (a b : ProverAspis.aspis_core.field.QM31) :
    ProverAspis.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b =
      AspisX1.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq (trQM31 a) (trQM31 b) := by
  unfold ProverAspis.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
    AspisX1.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
  simp only [trQM31, pa_cm31_eq_eq_rs]

theorem pa_qm31_ne_eq_rs (a b : ProverAspis.aspis_core.field.QM31) :
    core.cmp.PartialEq.ne.trait_default
        ProverAspis.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b =
      core.cmp.PartialEq.ne.trait_default
        AspisX1.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 (trQM31 a) (trQM31 b) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp only [pa_qm31_eq_eq_rs]

theorem pa_scp_eq_eq_rs (a b : ProverAspis.aspis_core.circle.SecureCirclePoint) :
    ProverAspis.aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq a b =
      AspisX1.aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
        (trSecureCirclePoint a) (trSecureCirclePoint b) := by
  unfold ProverAspis.aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
    AspisX1.aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
  simp only [trSecureCirclePoint, pa_qm31_eq_eq_rs]

theorem circle_validated_row25_pa {H : Type}
    (d : ProverAspis.aspis_core.digest.Digest32 H)
    (t : ProverAspis.r1_wire.SemanticTranscript H) (framed : Slice U8) :
    ProverAspis.r1_wire.SemanticTranscript.circle_validated d t { row := 25#u8, framed := framed } =
    (do
      let (r, self1) ← ProverAspis.r1_wire.SemanticTranscript.sample_block_validated d t 25#u8 framed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let scp ← ProverAspis.sampler.circle_sample val .First
        ok (.Ok scp, self1)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ProverAspis.aspis_core.circle.SecureCirclePoint (core.convert.FromSame ProverAspis.r1_wire.Error) residual
        ok (r1, self1)) := by
  unfold ProverAspis.r1_wire.SemanticTranscript.circle_validated
    ProverAspis.r1_wire.ValidatedRecord.impl.row
    ProverAspis.r1_wire.ValidatedRecord.impl.framed
  simp only [bind_ok]
  rfl

theorem circle_validated_row26_pa {H : Type}
    (d : ProverAspis.aspis_core.digest.Digest32 H)
    (t : ProverAspis.r1_wire.SemanticTranscript H) (framed : Slice U8) :
    ProverAspis.r1_wire.SemanticTranscript.circle_validated d t { row := 26#u8, framed := framed } =
    (do
      let (r, self1) ← ProverAspis.r1_wire.SemanticTranscript.sample_block_validated d t 26#u8 framed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let scp ← ProverAspis.sampler.circle_sample val .Second
        ok (.Ok scp, self1)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ProverAspis.aspis_core.circle.SecureCirclePoint (core.convert.FromSame ProverAspis.r1_wire.Error) residual
        ok (r1, self1)) := by
  unfold ProverAspis.r1_wire.SemanticTranscript.circle_validated
    ProverAspis.r1_wire.ValidatedRecord.impl.row
    ProverAspis.r1_wire.ValidatedRecord.impl.framed
  simp only [bind_ok]
  rfl

theorem circle_validated_row25_x1 {H : Type}
    (d : AspisX1.aspis_core.digest.Digest32 H)
    (t : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H) (framed : Slice U8) :
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated d t { row := 25#u8, framed := framed } =
    (do
      let (r, self1) ← AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated d t 25#u8 framed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let scp ← AspisX1.aspis_r1_cost_probe.sampler.circle_sample val .First
        ok (.Ok scp, self1)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AspisX1.aspis_core.circle.SecureCirclePoint (core.convert.FromSame AspisX1.aspis_r1_cost_probe.r1_wire.Error) residual
        ok (r1, self1)) := by
  unfold AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated
    AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row
    AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed
  simp only [bind_ok]
  rfl

theorem circle_validated_row26_x1 {H : Type}
    (d : AspisX1.aspis_core.digest.Digest32 H)
    (t : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H) (framed : Slice U8) :
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated d t { row := 26#u8, framed := framed } =
    (do
      let (r, self1) ← AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated d t 26#u8 framed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let scp ← AspisX1.aspis_r1_cost_probe.sampler.circle_sample val .Second
        ok (.Ok scp, self1)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AspisX1.aspis_core.circle.SecureCirclePoint (core.convert.FromSame AspisX1.aspis_r1_cost_probe.r1_wire.Error) residual
        ok (r1, self1)) := by
  unfold AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated
    AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row
    AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed
  simp only [bind_ok]
  rfl


/-! ## 3. Reverse Field & Circle Helpers (`circle_sample`, `Prefix.parse`, `ValidRecordFields`) -/

theorem pa_m31_neg_rev (a : U32) (ha : PVQM31.CanonM31 a) :
    RevLiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.neg a)
      (AspisX1.aspis_core.field.M31.neg a) := by
  unfold ProverAspis.aspis_core.field.M31.neg AspisX1.aspis_core.field.M31.neg
  have hP : ProverAspis.aspis_core.field.P = AspisX1.aspis_core.field.P := pa_P_eq_x1
  have hPval : ProverAspis.aspis_core.field.P.val = 2147483647 := by
    unfold ProverAspis.aspis_core.field.P; decide
  rw [← hP]
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok rfl (by show (0#u32).val < 2147483647; decide)
  · intro hne
    intro b hb
    simp only [Aeneas.Std.lift, bind_ok] at hb ⊢
    have hb_eq := ok_inj_l hb; subst hb_eq
    refine ⟨_, rfl, rfl, ?_⟩
    show (U32.wrapping_sub ProverAspis.aspis_core.field.P a).val < 2147483647
    have ha_pos : 0 < a.val := by
      by_contra h0
      have ha0 : a = 0#u32 := UScalar.eq_of_val_eq (by simp; omega)
      exact hne ha0
    have hsub : (U32.wrapping_sub ProverAspis.aspis_core.field.P a).val = 2147483647 - a.val := by
      unfold U32.wrapping_sub
      rw [UScalar.wrapping_sub_val_eq, hPval]
      have h1 : a.val < 2147483647 := ha
      have hsz : UScalar.size UScalarTy.U32 = 2 ^ 32 := by rw [UScalar.size]; rfl
      rw [hsz]; omega
    omega

private theorem pa_m31_reduce_u64_rev (x : U64) :
    RevLiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.reduce_u64 x)
      (AspisX1.aspis_core.field.M31.reduce_u64 x) := by
  have heq : AspisX1.aspis_core.field.M31.reduce_u64 x =
      ProverAspis.aspis_core.field.M31.reduce_u64 x := by
    unfold ProverAspis.aspis_core.field.M31.reduce_u64 AspisX1.aspis_core.field.M31.reduce_u64
      ProverAspis.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    simp only [pa_P_eq_x1]
  intro b hb
  rw [heq] at hb
  refine ⟨b, hb, rfl, ?_⟩
  have hx1 : AspisX1.aspis_core.field.reduce_u64 x = ok b := by
    have h0 := heq.trans hb
    unfold AspisX1.aspis_core.field.M31.reduce_u64 at h0
    obtain ⟨i, hi, hbi⟩ := ok_of_bind_ok_l h0
    have := ok_inj_l hbi; subst this; exact hi
  obtain ⟨z, hz, cz, _⟩ := AspisRefine.reduce_u64_refines x
  have hbz : b = z := ok_inj_l (hx1.symm.trans hz)
  exact hbz ▸ cz

private theorem pa_m31_inv_rev (a : U32) (ha : PVQM31.CanonM31 a) :
    RevLiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.inv a)
      (AspisX1.aspis_core.field.M31.inv a) := by
  intro b hb
  have hne : a.val ≠ 0 := by
    intro h0
    have ha0 : a = 0#u32 := UScalar.eq_of_val_eq (by simpa using h0)
    subst ha0
    unfold AspisX1.aspis_core.field.M31.inv at hb
    simp [massert] at hb
  have heq : ProverAspis.aspis_core.field.M31.inv a = AspisX1.aspis_core.field.M31.inv a :=
    eq_aspis_core_field_M31_inv a
  have hne_abs : AspisRefine.absM31 a ≠ 0 := by
    intro habs
    apply hne
    have hmod : a.val % 2147483647 = 0 := by
      have hdvd := (ZMod.natCast_eq_zero_iff a.val 2147483647).mp habs
      exact Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.mod_eq_of_lt ha] at hmod; exact hmod
  obtain ⟨z, hz, cz, _⟩ := AspisRefine.m31_inv_refines a ha hne_abs
  have hbz : b = z := ok_inj_l (hb.symm.trans hz)
  exact ⟨b, heq.trans hb, rfl, hbz ▸ cz⟩

private theorem pa_cm31_neg_rev (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.neg x)
      (AspisX1.aspis_core.field.CM31.neg (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.neg AspisX1.aspis_core.field.CM31.neg
  apply RevLiftOkWith.bind (pa_m31_neg_rev x.a hx.1); intro m hm
  apply RevLiftOkWith.bind (pa_m31_neg_rev x.b hx.2); intro m1 hm1
  exact RevLiftOkWith.ok rfl ⟨hm, hm1⟩

private theorem pa_cm31_square_rev (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.square x)
      (AspisX1.aspis_core.field.CM31.square (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.square AspisX1.aspis_core.field.CM31.square
  rw [← pa_P_eq_x1]; simp only [trCM31, Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.bind (pa_m31_reduce_u64_rev _); intro m hm
  apply RevLiftOkWith.bind (m31_mul_rev x.a x.b hx.1 hx.2); intro m1 hm1
  apply RevLiftOkWith.bind (m31_double_rev m1 hm1); intro m2 hm2
  exact RevLiftOkWith.ok rfl ⟨hm, hm2⟩

private theorem pa_cm31_mul_rev (x y : ProverAspis.aspis_core.field.CM31)
    (hx : PVQM31.CanonCM31 x) (hy : PVQM31.CanonCM31 y) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.mul x y)
      (AspisX1.aspis_core.field.CM31.mul (trCM31 x) (trCM31 y)) := by
  unfold ProverAspis.aspis_core.field.CM31.mul AspisX1.aspis_core.field.CM31.mul
  simp only [trCM31, Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.bind (m31_mul_rev x.a y.a hx.1 hy.1); intro m0 hm0
  apply RevLiftOkWith.bind (m31_mul_rev x.b y.b hx.2 hy.2); intro m1 hm1
  apply RevLiftOkWith.bind (pa_m31_reduce_u64_rev _); intro m2 hm2
  apply RevLiftOkWith.bind (m31_sub_rev m0 m1 hm0 hm1); intro m hm
  apply RevLiftOkWith.bind (m31_sub_rev m2 m0 hm2 hm0); intro m3 hm3
  apply RevLiftOkWith.bind (m31_sub_rev m3 m1 hm3 hm1); intro m4 hm4
  exact RevLiftOkWith.ok rfl ⟨hm, hm4⟩

private theorem pa_cm31_inv_rev (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.CM31.inv x)
      (AspisX1.aspis_core.field.CM31.inv (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.inv AspisX1.aspis_core.field.CM31.inv
  simp only [trCM31]
  apply RevLiftOkWith.bind (m31_mul_rev x.a x.a hx.1 hx.1); intro m hm
  apply RevLiftOkWith.bind (m31_mul_rev x.b x.b hx.2 hx.2); intro m1 hm1
  apply RevLiftOkWith.bind (m31_add_rev m m1 hm hm1); intro m2 hm2
  apply RevLiftOkWith.bind (pa_m31_inv_rev m2 hm2); intro invn hinvn
  apply RevLiftOkWith.bind (m31_mul_rev x.a invn hx.1 hinvn); intro m3 hm3
  apply RevLiftOkWith.bind (pa_m31_neg_rev x.b hx.2); intro m4 hm4
  apply RevLiftOkWith.bind (m31_mul_rev m4 invn hm4 hinvn); intro m5 hm5
  exact RevLiftOkWith.ok rfl ⟨hm3, hm5⟩

private theorem pa_mul_by_r_rev (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.mul_by_r x)
      (AspisX1.aspis_core.field.mul_by_r (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.mul_by_r AspisX1.aspis_core.field.mul_by_r
  simp only [trCM31]
  apply RevLiftOkWith.bind (m31_double_rev x.a hx.1); intro m hm
  apply RevLiftOkWith.bind (m31_sub_rev m x.b hm hx.2); intro m1 hm1
  apply RevLiftOkWith.bind (m31_double_rev x.b hx.2); intro m2 hm2
  apply RevLiftOkWith.bind (m31_add_rev x.a m2 hx.1 hm2); intro m3 hm3
  exact RevLiftOkWith.ok rfl ⟨hm1, hm3⟩

private theorem pa_qm31_try_inv_rev (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    RevLiftOk (ProverAspis.aspis_core.field.QM31.try_inv x)
      (AspisX1.aspis_core.field.QM31.try_inv (trQM31 x)) := by
  unfold ProverAspis.aspis_core.field.QM31.try_inv AspisX1.aspis_core.field.QM31.try_inv
  have hiz : ProverAspis.aspis_core.field.QM31.is_zero x =
      AspisX1.aspis_core.field.QM31.is_zero (trQM31 x) := by
    unfold ProverAspis.aspis_core.field.QM31.is_zero AspisX1.aspis_core.field.QM31.is_zero
      ProverAspis.aspis_core.field.CM31.is_zero AspisX1.aspis_core.field.CM31.is_zero; rfl
  rw [← hiz]
  apply RevLiftOkWith.bind_eq; intro b
  cases b with
  | true => exact RevLiftOkWith.ok rfl trivial
  | false =>
    simp only [trQM31]
    apply RevLiftOkWith.bind (pa_cm31_square_rev x.c0 hx.1); intro c hc
    apply RevLiftOkWith.bind (pa_cm31_square_rev x.c1 hx.2); intro c1 hc1
    apply RevLiftOkWith.bind (pa_mul_by_r_rev c1 hc1); intro c2 hc2
    apply RevLiftOkWith.bind (cm31_sub_rev c c2 hc hc2); intro norm hnorm
    apply RevLiftOkWith.bind (pa_cm31_inv_rev norm hnorm); intro invn hinvn
    apply RevLiftOkWith.bind (pa_cm31_mul_rev x.c0 invn hx.1 hinvn); intro c3 hc3
    apply RevLiftOkWith.bind (pa_cm31_neg_rev x.c1 hx.2); intro c4 hc4
    apply RevLiftOkWith.bind (pa_cm31_mul_rev c4 invn hc4 hinvn); intro c5 hc5
    exact RevLiftOkWith.ok rfl ⟨hc3, hc5⟩

private theorem pa_secure_circle_point_rev (p : ProverAspis.aspis_core.field.QM31)
    (hp : PVQM31.CanonQM31 p) :
    RevLiftOk (ProverAspis.aspis_core.circle.secure_circle_point_from_parameter p)
      (AspisX1.aspis_core.circle.secure_circle_point_from_parameter (trQM31 p)) := by
  unfold ProverAspis.aspis_core.circle.secure_circle_point_from_parameter
    AspisX1.aspis_core.circle.secure_circle_point_from_parameter
  apply RevLiftOkWith.bind (qm31_square_rev p hp); intro sq hsq
  dsimp only [HasTr.tr]; rw [← trQM31_one_rs]
  apply RevLiftOkWith.bind (qm31_add_rev ProverAspis.aspis_core.field.QM31.ONE sq canon_qm31_one hsq)
  intro q hq
  apply RevLiftOkWith.bind (pa_qm31_try_inv_rev q hq); intro o ho
  cases o with
  | none => exact RevLiftOkWith.ok rfl trivial
  | some v =>
    apply RevLiftOkWith.bind (qm31_sub_rev ProverAspis.aspis_core.field.QM31.ONE sq canon_qm31_one hsq)
    intro q1 hq1
    apply RevLiftOkWith.bind (qm31_mul_rev q1 v hq1 ho); intro q2 hq2
    apply RevLiftOkWith.bind (qm31_add_rev p p hp hp); intro q3 hq3
    apply RevLiftOkWith.bind (qm31_mul_rev q3 v hq3 ho); intro q4 hq4
    exact RevLiftOkWith.ok rfl ⟨hq2, hq4⟩

private theorem pa_secure_ood_circle_point_rev (p : ProverAspis.aspis_core.field.QM31)
    (hp : PVQM31.CanonQM31 p) :
    RevLiftOk (ProverAspis.aspis_core.circle.secure_ood_circle_point_from_parameter p)
      (AspisX1.aspis_core.circle.secure_ood_circle_point_from_parameter (trQM31 p)) := by
  unfold ProverAspis.aspis_core.circle.secure_ood_circle_point_from_parameter
    AspisX1.aspis_core.circle.secure_ood_circle_point_from_parameter
  apply RevLiftOkWith.bind (pa_secure_circle_point_rev p hp); intro r hr
  apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf hcf
  cases cf with
  | Break res => exact RevLiftOk.from_residual res
  | Continue val =>
    dsimp only [HasTr.tr, trSecureCirclePoint, trQM31]
    have hzero : AspisX1.aspis_core.field.CM31.ZERO = trCM31 ProverAspis.aspis_core.field.CM31.ZERO := by
      unfold AspisX1.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ZERO; rfl
    rw [hzero, ← pa_cm31_eq_eq_rs]
    apply RevLiftOkWith.bind_eq; intro b
    cases b with
    | true => exact RevLiftOkWith.ok rfl trivial
    | false => exact RevLiftOkWith.ok rfl hcf

private theorem pa_circle_fallback_point_rev (sample : Usize) :
    RevLiftOk (ProverAspis.aspis_core.transcript.circle_fallback_point sample)
      (AspisX1.aspis_core.transcript.circle_fallback_point sample) := by
  unfold ProverAspis.aspis_core.transcript.circle_fallback_point
    AspisX1.aspis_core.transcript.circle_fallback_point
  apply RevLiftOkWith.bind_eq; intro i
  have htr : AspisX1.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS =
      mapArray trQM31 ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS := by
    apply array_eq_of_val_eq_l
    unfold AspisX1.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS
      ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS
      AspisX1.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ZERO
      AspisX1.aspis_core.field.CM31.ONE ProverAspis.aspis_core.field.CM31.ONE
    simp [mapArray_val, Array.make, trQM31, trCM31]
  have hcan : HasCanon.canon ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS := by
    intro q hq
    have hval : ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS.val =
        [ { c0 := { a := 0#u32, b := 0#u32 }, c1 := { a := 1#u32, b := 0#u32 } }
        , { c0 := { a := 1#u32, b := 0#u32 }, c1 := { a := 1#u32, b := 0#u32 } } ] := by
      unfold ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS
        ProverAspis.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ONE; rfl
    change q ∈ ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS.val at hq
    rw [hval] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
      exact ⟨⟨by show _ < 2147483647; decide, by show _ < 2147483647; decide⟩,
             ⟨by show _ < 2147483647; decide, by show _ < 2147483647; decide⟩⟩
  rw [htr]
  apply RevLiftOkWith.bind (RevLiftOk.array_index_usize
    ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS i hcan)
  intro param hparam
  apply RevLiftOkWith.bind (pa_secure_ood_circle_point_rev param hparam); intro r hr
  cases r with
  | Ok pt => exact RevLiftOkWith.ok rfl hr
  | Err _ =>
    exact RevLiftOkWith.ok
      (by simp [HasTr.tr, trSecureCirclePoint, trQM31_one_rs, trQM31_zero_l])
      ⟨canon_qm31_one, canon_qm31_zero⟩

theorem pa_circle_sample_rev
    (block : Array U8 32#usize) (row : ProverAspis.aspis_core.r0_transcript.CircleRow) :
    RevLiftOk (ProverAspis.sampler.circle_sample block row)
      (AspisX1.aspis_r1_cost_probe.sampler.circle_sample block (trCircleRow row)) := by
  unfold ProverAspis.sampler.circle_sample AspisX1.aspis_r1_cost_probe.sampler.circle_sample
  apply RevLiftOkWith.bind (sampler_qm31_sample_rev block); intro q hq
  apply RevLiftOkWith.bind (pa_secure_ood_circle_point_rev q hq); intro r hr
  cases r with
  | Ok pt => exact RevLiftOkWith.ok rfl hr
  | Err _ =>
    cases row <;> (simp only [trCircleRow, bind_ok]; exact pa_circle_fallback_point_rev _)


/-! ## 4. Reverse `r1_wire.Prefix.parse`, `ValidRecordFields`, and `decode_k` -/

/-- Every 32-byte chunk in a validated record payload decodes as a canonical `WideExact` with
zero `c1` (established by `r1_wire.validate_record_fields` inside `Prefix.parse`). -/
def ValidRecordFields (payload : Slice U8) : Prop :=
  ∀ j : Nat, 32 * (j + 1) ≤ payload.val.length →
    ∃ w : ProverAspis.aspis_core.field.wide_exact.WideExact,
      ProverAspis.aspis_core.field.wide_exact.WideExact.from_le_bytes
        (Slice.from (payload.val.slice (32 * j) (32 * j + 32))
          (by have hlen := payload.property; rw [List.slice_length]; omega)) = ok (some w) ∧
      w.c1 = ProverAspis.aspis_core.field.QM31.ZERO ∧ CanonWide w

/-- Every row `≥ 14` in a parsed `Prefix` satisfies `ValidRecordFields` on its payload. -/
def ValidPrefixRecords (p : ProverAspis.r1_wire.Prefix) : Prop :=
  ∀ (row : U8) (vr : ProverAspis.r1_wire.ValidatedRecord),
    (14#u8 : U8) ≤ row →
    ProverAspis.r1_wire.Prefix.validated_record p row = ok (.Ok vr) →
    ∃ s : Slice U8,
      ProverAspis.r1_wire.ValidatedRecord.payload vr = ok s ∧
      ValidRecordFields s

private theorem eq_r1_wire_row_shape_rs :
    ProverAspis.r1_wire.row_shape = AspisX1.aspis_r1_cost_probe.r1_wire.row_shape := by
  funext r
  unfold ProverAspis.r1_wire.row_shape AspisX1.aspis_r1_cost_probe.r1_wire.row_shape
    ProverAspis.r1_wire.CLAIMS AspisX1.aspis_r1_cost_probe.r1_wire.CLAIMS
    ProverAspis.r1_wire.LANES AspisX1.aspis_r1_cost_probe.r1_wire.LANES
    ProverAspis.r1_wire.POINTS AspisX1.aspis_r1_cost_probe.r1_wire.POINTS
  rfl

private theorem pa_validate_record_fields_rev (row : U8) (payload : Slice U8) :
    RevLiftOk (ProverAspis.r1_wire.validate_record_fields row payload)
      (AspisX1.aspis_r1_cost_probe.r1_wire.validate_record_fields row payload) := by
  unfold ProverAspis.r1_wire.validate_record_fields
    AspisX1.aspis_r1_cost_probe.r1_wire.validate_record_fields
  apply RevLiftOkWith.bind_eq; intro ce
  apply RevLiftOkWith.bind_eq; intro iter
  unfold ProverAspis.r1_wire.validate_record_fields_loop
    AspisX1.aspis_r1_cost_probe.r1_wire.validate_record_fields_loop
  exact RevLiftOkWith.loop (trS := id) (trR := HasTr.tr)
    (PS := fun _ => True) (PR := HasCanon.canon)
    (fun it _ => by
      unfold ProverAspis.r1_wire.validate_record_fields_loop.body
        AspisX1.aspis_r1_cost_probe.r1_wire.validate_record_fields_loop.body
      apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
      cases o with
      | none => exact RevLiftOkWith.ok rfl trivial
      | some p =>
        rcases p with ⟨_, bytes⟩
        apply RevLiftOkWith.bind (wide_from_le_bytes_rev bytes); intro o1 _
        cases o1 with
        | none => exact RevLiftOkWith.ok rfl trivial
        | some v =>
          dsimp only [HasTr.tr, Option.map]
          have hc1 : ProverAspis.aspis_core.field.wide_exact.WideExact.impl.c1 v = ok v.c1 := rfl
          have hc1x : AspisX1.aspis_core.field.wide_exact.WideExact.impl.c1 (trWideExact v) = ok (trQM31 v.c1) := rfl
          rw [hc1, hc1x, bind_ok, bind_ok, ← trQM31_zero_l, ← pa_qm31_ne_eq_rs]
          apply RevLiftOkWith.bind_eq; intro b
          cases b <;> exact RevLiftOkWith.ok rfl trivial)
    iter trivial

private theorem toChunksExact_slice_mem_rs (l : List U8) (j : Nat) (hj : 32 * (j + 1) ≤ l.length) :
    l.slice (32 * j) (32 * j + 32) ∈ (List.toChunksExact 32 (by decide) l).1 := by
  induction j generalizing l with
  | zero =>
    unfold List.toChunksExact
    have hnot : ¬ (l.length < 32) := by omega
    simp only [hnot, ↓reduceDIte, List.mem_cons]
    left; simp [List.slice]
  | succ j ih =>
    unfold List.toChunksExact
    have hnot : ¬ (l.length < 32) := by omega
    simp only [hnot, ↓reduceDIte, List.mem_cons]
    right
    have hlen_drop : 32 * (j + 1) ≤ (l.drop 32).length := by simp [List.length_drop]; omega
    have hmem := ih (l.drop 32) hlen_drop
    have hseq : (l.drop 32).slice (32 * j) (32 * j + 32) = l.slice (32 * (j + 1)) (32 * (j + 1) + 32) := by
      simp only [List.slice, List.drop_drop]
      have h1 : 32 + 32 * j = 32 * (j + 1) := by omega
      have h2 : 32 * j + 32 - 32 * j = 32 := by omega
      have h3 : 32 * (j + 1) + 32 - 32 * (j + 1) = 32 := by omega
      rw [h1, h2, h3]
    exact hseq ▸ hmem

private theorem validRecordFields_of_pa_validate (row : U8) (payload : Slice U8)
    (h : ProverAspis.r1_wire.validate_record_fields row payload = ok (.Ok ())) :
    ValidRecordFields payload := by
  unfold ProverAspis.r1_wire.validate_record_fields at h
  obtain ⟨ce, hce, h⟩ := ok_of_bind_ok_l h
  obtain ⟨iter, hiter, h⟩ := ok_of_bind_ok_l h
  have hchunks : ∀ c ∈ (List.toChunksExact 32 (by decide) payload.val).1,
      ∃ s ∈ ce.chunks, s.val = c := by
    unfold core.slice.Slice.chunks_exact at hce
    have h32 : (32#usize : Usize).val > 0 := by decide
    simp only [h32, ↓reduceDIte] at hce
    have heq := ok_inj_l hce; subst heq
    intro c hc
    refine ⟨Slice.from c (by have := List.toChunksExact_chunk_length h32 payload.val c hc; scalar_tac), ?_, Slice.from_val _ _⟩
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨c, hc, rfl⟩
  have hiter_chunks : iter.iter.chunks = ce.chunks := by
    unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter
    have heq := ok_inj_l hiter; subst heq; rfl
  have hinv : ∀ (cs : List (Slice U8))
      (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8)),
      it.iter.chunks = cs →
      ProverAspis.r1_wire.validate_record_fields_loop it row = ok (.Ok ()) →
      ∀ s ∈ cs,
        ∃ w : ProverAspis.aspis_core.field.wide_exact.WideExact,
          ProverAspis.aspis_core.field.wide_exact.WideExact.from_le_bytes s = ok (some w) ∧
          w.c1 = ProverAspis.aspis_core.field.QM31.ZERO ∧ CanonWide w := by
    intro cs; induction cs with
    | nil => intro _ _ _ s hs; cases hs
    | cons hd tl ih =>
      intro it hcs hloop s hs
      unfold ProverAspis.r1_wire.validate_record_fields_loop at hloop
      rw [loop.eq_1] at hloop
      obtain ⟨cf, hstep, hloop⟩ := ok_of_bind_ok_l hloop
      unfold ProverAspis.r1_wire.validate_record_fields_loop.body at hstep
      obtain ⟨⟨opt, it1⟩, hnext, hstep⟩ := ok_of_bind_ok_l hstep
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
      obtain ⟨⟨copt, ce1⟩, hcnext, hnext⟩ := ok_of_bind_ok_l hnext
      unfold core.iter.traits.iterator.IteratorChunksExact core.slice.iter.IteratorChunksExact.next at hcnext
      dsimp only at hcnext
      rw [hcs] at hcnext
      have hcopt : copt = some hd ∧ ce1 = { chunks := tl, remainder := it.iter.remainder } := by
        have heq := ok_inj_l hcnext; exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
      rcases hcopt with ⟨rfl, rfl⟩
      obtain ⟨cnt1, hcnt1, hnext⟩ := ok_of_bind_ok_l hnext
      have hit1 : opt = some (it.count, hd) ∧ it1 = { iter := { chunks := tl, remainder := it.iter.remainder }, count := cnt1 } := by
        have heq := ok_inj_l hnext; exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
      rcases hit1 with ⟨rfl, rfl⟩
      obtain ⟨ow, how, hstep⟩ := ok_of_bind_ok_l hstep
      cases ow with
      | none =>
        have hcf := ok_inj_l hstep; subst hcf; dsimp only at hloop; cases ok_inj_l hloop
      | some w =>
        dsimp only at hstep
        have hcan_w : CanonWide w := (wide_from_le_bytes_lift hd (some w) how).2
        have hc1 : ProverAspis.aspis_core.field.wide_exact.WideExact.impl.c1 w = ok w.c1 := rfl
        rw [hc1, bind_ok] at hstep
        obtain ⟨bne, hbne, hstep⟩ := ok_of_bind_ok_l hstep
        cases bne with
        | true =>
          have hcf := ok_inj_l hstep; subst hcf; dsimp only at hloop; cases ok_inj_l hloop
        | false =>
          have hcf : cf = .cont { iter := { chunks := tl, remainder := it.iter.remainder }, count := cnt1 } :=
            (ok_inj_l hstep).symm
          subst hcf; dsimp only at hloop
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hstl
          · have hw_c1 : w.c1 = ProverAspis.aspis_core.field.QM31.ZERO := by
              rcases w with ⟨_, ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩⟩
              unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
                ProverAspis.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31
                ProverAspis.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
                ProverAspis.aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
                ProverAspis.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
                ProverAspis.aspis_core.field.QM31.ZERO at hbne
              simp only [bind_ok] at hbne
              by_cases ha1 : a1 = 0#u32 <;> by_cases hb1 : b1 = 0#u32 <;>
                by_cases hc1' : c1 = 0#u32 <;> by_cases hd1 : d1 = 0#u32
              · subst ha1; subst hb1; subst hc1'; subst hd1
                unfold ProverAspis.aspis_core.field.QM31.ZERO; rfl
              all_goals simp [ha1, hb1, hc1', hd1, bind_ok] at hbne
            exact ⟨w, how, hw_c1, hcan_w⟩
          · exact ih _ rfl hloop s hstl
  intro j hj
  obtain ⟨s, hs_mem, hs_val⟩ := hchunks _ (toChunksExact_slice_mem_rs payload.val j hj)
  obtain ⟨w, hw, hc1, hcan⟩ := hinv ce.chunks iter hiter_chunks h s hs_mem
  have hseq : Slice.from (payload.val.slice (32 * j) (32 * j + 32))
      (by have hlen := payload.property; rw [List.slice_length]; omega) = s := by
    apply Slice.ext; simp [Slice.from_val, hs_val]
  exact ⟨w, hseq.symm ▸ hw, hc1, hcan⟩

private theorem pa_parse_record_rev (row : U8) (record : Slice U8) :
    RevLiftOk (ProverAspis.r1_wire.parse_record row record)
      (AspisX1.aspis_r1_cost_probe.r1_wire.parse_record row record) := by
  unfold ProverAspis.r1_wire.parse_record AspisX1.aspis_r1_cost_probe.r1_wire.parse_record
  rw [← eq_r1_wire_row_shape_rs]
  apply RevLiftOkWith.bind_eq; intro o
  cases o with
  | none => exact RevLiftOkWith.ok rfl trivial
  | some v =>
    rcases v with ⟨tag, size⟩
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.ite
    · intro _; exact RevLiftOkWith.ok rfl trivial
    · intro _
      apply RevLiftOkWith.bind_eq; intro i2
      apply RevLiftOkWith.ite
      · intro _; exact RevLiftOkWith.ok rfl trivial
      · intro _
        apply RevLiftOkWith.bind_eq; intro i3
        apply RevLiftOkWith.bind_eq; intro i4
        apply RevLiftOkWith.bind_eq; intro i5
        apply RevLiftOkWith.bind_eq; intro i6
        apply RevLiftOkWith.ite
        · intro _; exact RevLiftOkWith.ok rfl trivial
        · intro _
          apply RevLiftOkWith.bind_eq; intro payload
          apply RevLiftOkWith.ite
          · intro _
            apply RevLiftOkWith.bind (pa_validate_record_fields_rev row payload); intro r hr
            apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf _
            cases cf with
            | Continue _ => exact RevLiftOkWith.ok (by simp [HasTr.tr, mapCoreResult, mapSlice_id_rs]) (fun _ _ => trivial)
            | Break res => exact RevLiftOk.from_residual res
          · intro _; exact RevLiftOkWith.ok (by simp [HasTr.tr, mapCoreResult, mapSlice_id_rs]) (fun _ _ => trivial)

private theorem validRecordFields_of_parse_record_ok (row : U8) (record pay : Slice U8)
    (hge14 : (14#u8 : U8) ≤ row)
    (h : ProverAspis.r1_wire.parse_record row record = ok (.Ok pay)) :
    ∀ s : Slice U8,
      ProverAspis.r1_wire.ValidatedRecord.payload { row := row, framed := record } = ok s →
      ValidRecordFields s := by
  unfold ProverAspis.r1_wire.parse_record at h
  obtain ⟨o, _, h⟩ := ok_of_bind_ok_l h
  cases o with
  | none => cases ok_inj_l h
  | some v =>
    rcases v with ⟨tag, size⟩
    simp only [Aeneas.Std.lift, bind_ok] at h
    change (if (record.len != Usize.wrapping_add 5#usize size) = true then _ else _) = _ at h
    split_ifs at h
    · cases ok_inj_l h
    · obtain ⟨i2, _, h⟩ := ok_of_bind_ok_l h
      split_ifs at h
      · cases ok_inj_l h
      · obtain ⟨i3, _, h⟩ := ok_of_bind_ok_l h
        obtain ⟨i4, _, h⟩ := ok_of_bind_ok_l h
        obtain ⟨i5, _, h⟩ := ok_of_bind_ok_l h
        obtain ⟨i6, _, h⟩ := ok_of_bind_ok_l h
        split_ifs at h
        · cases ok_inj_l h
        · obtain ⟨payload, hpay, h⟩ := ok_of_bind_ok_l h
          obtain ⟨r, hr, h⟩ := ok_of_bind_ok_l h
          cases r with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at h
          | Ok _ =>
            have hv := validRecordFields_of_pa_validate row payload hr
            intro s hs
            unfold ProverAspis.r1_wire.ValidatedRecord.payload at hs
            have hpay_eq : s = payload := ok_inj_l (hs.symm.trans hpay)
            exact hpay_eq ▸ hv

private theorem pa_parse_record_at_rev (bytes : Slice U8) (row : U8) (offset : Usize) :
    RevLiftOk (ProverAspis.r1_wire.parse_record_at bytes row offset)
      (AspisX1.aspis_r1_cost_probe.r1_wire.parse_record_at bytes row offset) := by
  unfold ProverAspis.r1_wire.parse_record_at AspisX1.aspis_r1_cost_probe.r1_wire.parse_record_at
  rw [← eq_r1_wire_row_shape_rs]
  apply RevLiftOkWith.bind_eq; intro o
  apply RevLiftOkWith.bind_eq; intro ⟨tag, i⟩
  simp only [Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.bind_eq; intro o1
  cases o1 with
  | none => exact RevLiftOkWith.ok rfl trivial
  | some v =>
    apply RevLiftOkWith.bind (pa_parse_record_rev row v); intro r hr
    apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf _
    cases cf with
    | Continue _ => exact RevLiftOkWith.ok (by simp [HasTr.tr, mapCoreResult, mapSlice_id_rs]) ⟨fun _ _ => trivial, trivial⟩
    | Break res => exact RevLiftOk.from_residual res

theorem pa_prefix_parse_rev (bytes : Slice U8) :
    RevLiftOk (ProverAspis.r1_wire.Prefix.parse bytes)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.parse bytes) := by
  unfold ProverAspis.r1_wire.Prefix.parse AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.parse
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok rfl trivial
  · intro _
    apply RevLiftOkWith.bind_eq; intro s
    apply RevLiftOkWith.bind_eq; intro r
    cases r with
    | Err _ => exact RevLiftOkWith.ok rfl trivial
    | Ok root =>
      have hstep : ∀ {row : U8} {off : Usize}
          {k1 : Slice U8 → Usize → Result (core.result.Result ProverAspis.r1_wire.Prefix ProverAspis.r1_wire.Error)}
          {k2 : Slice U8 → Usize → Result (core.result.Result AspisX1.aspis_r1_cost_probe.r1_wire.Prefix AspisX1.aspis_r1_cost_probe.r1_wire.Error)},
          (∀ rec off', RevLiftOk (k1 rec off') (k2 rec off')) →
          RevLiftOk
            (do
              let r ← ProverAspis.r1_wire.parse_record_at bytes row off
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | .Continue p => let (rec, off') := p; k1 rec off'
              | .Break res =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ProverAspis.r1_wire.Prefix (core.convert.FromSame ProverAspis.r1_wire.Error) res)
            (do
              let r ← AspisX1.aspis_r1_cost_probe.r1_wire.parse_record_at bytes row off
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | .Continue p => let (rec, off') := p; k2 rec off'
              | .Break res =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  AspisX1.aspis_r1_cost_probe.r1_wire.Prefix (core.convert.FromSame AspisX1.aspis_r1_cost_probe.r1_wire.Error) res) := by
        intro row off k1 k2 hk
        apply RevLiftOkWith.bind (pa_parse_record_at_rev bytes row off); intro r hr
        apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf _
        cases cf with
        | Break res => exact RevLiftOk.from_residual res
        | Continue p =>
          rcases p with ⟨rec, off'⟩
          dsimp only [HasTr.tr, mapOpsCF]; rw [mapSlice_id_rs]
          exact hk rec off'
      apply hstep; intro s0 o0
      apply hstep; intro s1 o1
      apply hstep; intro s2 o2
      apply hstep; intro s3 o3
      apply hstep; intro s4 o4
      apply hstep; intro s5 o5
      apply hstep; intro s6 o6
      apply hstep; intro s7 o7
      apply hstep; intro s8 o8
      apply hstep; intro s9 o9
      apply hstep; intro s10 o10
      apply hstep; intro s11 o11
      apply hstep; intro s12 o12
      apply hstep; intro s13 o13
      apply hstep; intro s14 o14
      apply hstep; intro s15 o15
      apply hstep; intro s16 o16
      apply hstep; intro s17 o17
      apply hstep; intro s18 o18
      apply hstep; intro s19 o19
      apply hstep; intro s20 o20
      apply hstep; intro s21 o21
      apply hstep; intro s22 o22
      apply hstep; intro s23 o23
      apply hstep; intro s24 o24
      apply hstep; intro s25 o25
      apply hstep; intro s26 o26
      apply RevLiftOkWith.ite
      · intro _; exact RevLiftOkWith.ok rfl trivial
      · intro _; exact RevLiftOkWith.ok (by simp [HasTr.tr, mapCoreResult, trPrefix]) trivial

/-- Every row `≥ 14` in a `ProverAspis.r1_wire.Prefix` parsed by `Prefix.parse` has validated fields. -/
theorem validPrefixRecords_of_pa_prefix_parse (bytes : Slice U8) (p : ProverAspis.r1_wire.Prefix)
    (hp : ProverAspis.r1_wire.Prefix.parse bytes = ok (.Ok p)) :
    ValidPrefixRecords p := by
  -- Extract `∃ pay, parse_record row rec_i = ok (.Ok pay)` for each row i = 0..26 in `p.records`.
  have hrec_at : ∀ (row : U8) (off : Usize) (rec : Slice U8) (off' : Usize),
      ProverAspis.r1_wire.parse_record_at bytes row off = ok (.Ok (rec, off')) →
      ∃ pay, ProverAspis.r1_wire.parse_record row rec = ok (.Ok pay) := by
    intro row off rec off' h
    unfold ProverAspis.r1_wire.parse_record_at at h
    obtain ⟨o, _, h⟩ := ok_of_bind_ok_l h
    obtain ⟨⟨_, _⟩, _, h⟩ := ok_of_bind_ok_l h
    simp only [Aeneas.Std.lift, bind_ok] at h
    obtain ⟨o1, _, h⟩ := ok_of_bind_ok_l h
    cases o1 with
    | none => cases ok_inj_l h
    | some v =>
      obtain ⟨r, hr, h⟩ := ok_of_bind_ok_l h
      cases r with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at h
      | Ok pay =>
        rw [branch_ok_bind_rs] at h; dsimp only at h
        have hv : v = rec := by have h1 := ok_inj_l h; injection h1 with h1; exact congrArg Prod.fst h1
        exact ⟨pay, hv ▸ hr⟩
  unfold ProverAspis.r1_wire.Prefix.parse at hp
  dsimp at hp
  split_ifs at hp
  · cases ok_inj_l hp
  · obtain ⟨s, _, hp⟩ := ok_of_bind_ok_l hp
    obtain ⟨rroot, _, hp⟩ := ok_of_bind_ok_l hp
    cases rroot with
    | Err _ => cases ok_inj_l hp
    | Ok root =>
      dsimp only at hp
      -- Step through all 27 records (0..26) sequentially to bind `p.records` and the parse facts for rows 14..26.
      have hstep : ∀ {row : U8} {off : Usize}
          {k : Slice U8 → Usize → Result (core.result.Result ProverAspis.r1_wire.Prefix ProverAspis.r1_wire.Error)},
          (do
            let r ← ProverAspis.r1_wire.parse_record_at bytes row off
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | .Continue pair => let (s, o) := pair; k s o
            | .Break res =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ProverAspis.r1_wire.Prefix (core.convert.FromSame ProverAspis.r1_wire.Error) res) = ok (.Ok p) →
          ∃ s o, (∃ pay, ProverAspis.r1_wire.parse_record row s = ok (.Ok pay)) ∧ k s o = ok (.Ok p) := by
        intro row off k h
        obtain ⟨r, hr, h⟩ := ok_of_bind_ok_l h
        cases r with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at h
        | Ok pair =>
          rcases pair with ⟨s1, o1⟩
          rw [branch_ok_bind_rs] at h; dsimp only at h
          exact ⟨s1, o1, hrec_at row off s1 o1 hr, h⟩
      obtain ⟨s0, o0, _, hp⟩ := hstep hp
      obtain ⟨s1, o1, _, hp⟩ := hstep hp
      obtain ⟨s2, o2, _, hp⟩ := hstep hp
      obtain ⟨s3, o3, _, hp⟩ := hstep hp
      obtain ⟨s4, o4, _, hp⟩ := hstep hp
      obtain ⟨s5, o5, _, hp⟩ := hstep hp
      obtain ⟨s6, o6, _, hp⟩ := hstep hp
      obtain ⟨s7, o7, _, hp⟩ := hstep hp
      obtain ⟨s8, o8, _, hp⟩ := hstep hp
      obtain ⟨s9, o9, _, hp⟩ := hstep hp
      obtain ⟨s10, o10, _, hp⟩ := hstep hp
      obtain ⟨s11, o11, _, hp⟩ := hstep hp
      obtain ⟨s12, o12, _, hp⟩ := hstep hp
      obtain ⟨s13, o13, _, hp⟩ := hstep hp
      obtain ⟨s14, o14, hs14, hp⟩ := hstep hp
      obtain ⟨s15, o15, hs15, hp⟩ := hstep hp
      obtain ⟨s16, o16, hs16, hp⟩ := hstep hp
      obtain ⟨s17, o17, hs17, hp⟩ := hstep hp
      obtain ⟨s18, o18, hs18, hp⟩ := hstep hp
      obtain ⟨s19, o19, hs19, hp⟩ := hstep hp
      obtain ⟨s20, o20, hs20, hp⟩ := hstep hp
      obtain ⟨s21, o21, hs21, hp⟩ := hstep hp
      obtain ⟨s22, o22, hs22, hp⟩ := hstep hp
      obtain ⟨s23, o23, hs23, hp⟩ := hstep hp
      obtain ⟨s24, o24, hs24, hp⟩ := hstep hp
      obtain ⟨s25, o25, hs25, hp⟩ := hstep hp
      obtain ⟨s26, o26, hs26, hp⟩ := hstep hp
      split_ifs at hp
      · cases ok_inj_l hp
      · have hp_eq :
          ({ c1_root := root,
             records := Array.make 27#usize
               [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
                s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26] } : ProverAspis.r1_wire.Prefix) = p := by
          have h1 := ok_inj_l hp; injection h1
        subst hp_eq
        intro row vr hge14 hvr
        unfold ProverAspis.r1_wire.Prefix.validated_record at hvr
        obtain ⟨rrec, hrec, hvr⟩ := ok_of_bind_ok_l hvr
        cases rrec with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hvr
        | Ok rec =>
          rw [branch_ok_bind_rs] at hvr; dsimp only at hvr
          have hvreq : ({ row := row, framed := rec } : ProverAspis.r1_wire.ValidatedRecord) = vr := by
            have h1 := ok_inj_l hvr; injection h1
          subst hvreq
          unfold ProverAspis.r1_wire.Prefix.record at hrec
          simp only [Aeneas.Std.lift, bind_ok] at hrec
          split_ifs at hrec with h27
          · cases ok_inj_l hrec
          · obtain ⟨rec', hrec', hrec_eq⟩ := ok_of_bind_ok_l hrec
            have hrr : rec' = rec := by have := ok_inj_l hrec_eq; injection this
            subst hrr
            have hrow_lo : 14 ≤ row.val := hge14
            have hrow_hi : row.val < 27 := by
              have : ¬ (row ≥ 27#u8) := h27
              change ¬ (27 ≤ row.val) at this; omega
            have hpr_ex : ∃ pay, ProverAspis.r1_wire.parse_record row rec' = ok (.Ok pay) := by
              have hidx : rec' = (Array.make 27#usize
                  [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
                   s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26]).val[row.val]'(by simp; omega) := by
                have hspec := Array.index_usize_spec (Array.make 27#usize
                  [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
                   s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26])
                  (UScalar.cast UScalarTy.Usize row) (by
                    rw [UScalar.cast_val_eq]
                    have := PlatformWord.two_pow_32_le_two_pow_usize_numBits
                    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega)
                rw [hrec'] at hspec
                have hcast : (UScalar.cast UScalarTy.Usize row).val = row.val := by
                  rw [UScalar.cast_val_eq]
                  have := PlatformWord.two_pow_32_le_two_pow_usize_numBits
                  exact Nat.mod_eq_of_lt (by omega)
                simpa only [hcast] using (WP.spec_ok rec').mp hspec
              have hrow_cases : row = 14#u8 ∨ row = 15#u8 ∨ row = 16#u8 ∨ row = 17#u8 ∨ row = 18#u8 ∨
                  row = 19#u8 ∨ row = 20#u8 ∨ row = 21#u8 ∨ row = 22#u8 ∨ row = 23#u8 ∨
                  row = 24#u8 ∨ row = 25#u8 ∨ row = 26#u8 := by
                rcases (show row.val = 14 ∨ row.val = 15 ∨ row.val = 16 ∨ row.val = 17 ∨ row.val = 18 ∨
                    row.val = 19 ∨ row.val = 20 ∨ row.val = 21 ∨ row.val = 22 ∨ row.val = 23 ∨
                    row.val = 24 ∨ row.val = 25 ∨ row.val = 26 by omega) with
                  h | h | h | h | h | h | h | h | h | h | h | h | h
                · exact Or.inl (UScalar.eq_of_val_eq h)
                · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h))
                · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq h))))))))))))
              rcases hrow_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
                simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero] at hidx
                subst hidx; assumption)
            obtain ⟨pay0, hpr⟩ := hpr_ex
            have hpay_ex : ∃ pay, ProverAspis.r1_wire.ValidatedRecord.payload { row := row, framed := rec' } = ok pay := by
              unfold ProverAspis.r1_wire.parse_record at hpr
              obtain ⟨o, _, hpr⟩ := ok_of_bind_ok_l hpr
              cases o with
              | none => cases ok_inj_l hpr
              | some v =>
                rcases v with ⟨_, _⟩; simp only [Aeneas.Std.lift, bind_ok] at hpr
                change (if (_ != _) = true then _ else _) = _ at hpr
                split_ifs at hpr
                · cases ok_inj_l hpr
                · obtain ⟨_, _, hpr⟩ := ok_of_bind_ok_l hpr
                  split_ifs at hpr
                  · cases ok_inj_l hpr
                  · obtain ⟨_, _, hpr⟩ := ok_of_bind_ok_l hpr
                    obtain ⟨_, _, hpr⟩ := ok_of_bind_ok_l hpr
                    obtain ⟨_, _, hpr⟩ := ok_of_bind_ok_l hpr
                    obtain ⟨_, _, hpr⟩ := ok_of_bind_ok_l hpr
                    split_ifs at hpr
                    · cases ok_inj_l hpr
                    · obtain ⟨pay, hpay, _⟩ := ok_of_bind_ok_l hpr
                      exact ⟨pay, hpay⟩
            obtain ⟨pay, hpay⟩ := hpay_ex
            exact ⟨pay, hpay, validRecordFields_of_parse_record_ok row rec' pay0 hge14 hpr pay hpay⟩

private theorem pa_prefix_record_rev (p : ProverAspis.r1_wire.Prefix) (row : U8) :
    RevLiftOk (ProverAspis.r1_wire.Prefix.record p row)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.record (trPrefix p) row) := by
  unfold ProverAspis.r1_wire.Prefix.record AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.record
  simp only [trPrefix, Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok rfl trivial
  · intro _; apply RevLiftOkWith.bind_eq; intro s
    exact RevLiftOkWith.ok (by simp [HasTr.tr, mapCoreResult, mapSlice_id_rs]) (fun _ _ => trivial)

theorem pa_prefix_payload_rev (p : ProverAspis.r1_wire.Prefix) (row : U8) :
    RevLiftOk (ProverAspis.r1_wire.Prefix.payload p row)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.payload (trPrefix p) row) := by
  unfold ProverAspis.r1_wire.Prefix.payload AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.payload
  apply RevLiftOkWith.bind (pa_prefix_record_rev p row); intro r hr
  apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf _
  cases cf with
  | Break res => dsimp only [HasTr.tr, mapOpsCF]; exact RevLiftOk.from_residual res
  | Continue val =>
    dsimp only [HasTr.tr, mapOpsCF]; rw [mapSlice_id_rs]
    apply RevLiftOkWith.bind_eq; intro s
    exact RevLiftOkWith.ok (by simp [HasTr.tr, mapCoreResult, mapSlice_id_rs]) (fun _ _ => trivial)

theorem pa_prefix_validated_record_rev (p : ProverAspis.r1_wire.Prefix) (row : U8) :
    RevLiftOk (ProverAspis.r1_wire.Prefix.validated_record p row)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) row) := by
  unfold ProverAspis.r1_wire.Prefix.validated_record
    AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record
  apply RevLiftOkWith.bind (pa_prefix_record_rev p row); intro r hr
  apply RevLiftOkWith.bind (RevLiftOk.try_branch r hr); intro cf _
  cases cf with
  | Break res => exact RevLiftOk.from_residual res
  | Continue _ => exact RevLiftOkWith.ok (by simp [HasTr.tr, mapCoreResult, trValidatedRecord, mapSlice_id_rs]) trivial

private theorem qm31_from_le_bytes_of_wide_rs (chunk : Slice U8) (s16 : Slice U8)
    (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (hw : ProverAspis.aspis_core.field.wide_exact.WideExact.from_le_bytes chunk = ok (some w))
    (hs16 : s16.val = chunk.val.slice 0 16) :
    ProverAspis.aspis_core.field.QM31.from_le_bytes s16 = ok (some w.c0) := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.from_le_bytes at hw
  dsimp at hw
  split_ifs at hw with hne
  · cases ok_inj_l hw
  · have hlen32 : chunk.val.length = 32 := by
      have hne' : chunk.val.length = ProverAspis.aspis_core.field.wide_exact.WideExact.BYTE_LEN.val := by
        simpa [bne_iff_ne, Slice.len_val] using hne
      rw [hne']; unfold ProverAspis.aspis_core.field.wide_exact.WideExact.BYTE_LEN; decide
    have hs16_len : s16.val.length = 16 := by rw [hs16, List.slice_length]; omega
    have hget : ∀ (k : Usize) (hk : k.val < 32),
        Slice.index_usize chunk k = ok (chunk.val[k.val]'(by omega)) := by
      intro k hk; simp [Slice.index_usize, show k.val < chunk.val.length by omega]
    simp only [hget 0#usize (by decide), hget 1#usize (by decide), hget 2#usize (by decide), hget 3#usize (by decide),
      hget 4#usize (by decide), hget 5#usize (by decide), hget 6#usize (by decide), hget 7#usize (by decide),
      hget 8#usize (by decide), hget 9#usize (by decide), hget 10#usize (by decide), hget 11#usize (by decide),
      hget 12#usize (by decide), hget 13#usize (by decide), hget 14#usize (by decide), hget 15#usize (by decide),
      hget 16#usize (by decide), hget 17#usize (by decide), hget 18#usize (by decide), hget 19#usize (by decide),
      hget 20#usize (by decide), hget 21#usize (by decide), hget 22#usize (by decide), hget 23#usize (by decide),
      hget 24#usize (by decide), hget 25#usize (by decide), hget 26#usize (by decide), hget 27#usize (by decide),
      hget 28#usize (by decide), hget 29#usize (by decide), hget 30#usize (by decide), hget 31#usize (by decide),
      Aeneas.Std.lift, bind_ok] at hw
    unfold ProverAspis.aspis_core.field.wide_exact.WideExact.from_limbs at hw
    simp [Array.index_usize, Array.make, bind_ok] at hw
    split_ifs at hw with h0 h1 h2 h3 h4 h5 h6 h7
    any_goals cases ok_inj_l hw
    -- Helper: slicing 4 bytes out of an 8-byte slice at `a..b` produces `[chunk[base+0], ..., chunk[base+3]]`.
    have hsub : ∀ (s : Slice U8) (a b : Usize), a.val ≤ b.val → b.val ≤ s.val.length →
        ∃ sub : Slice U8,
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := a, «end» := b } = ok sub ∧
          sub.val = s.val.slice a.val b.val := by
      intro s a b hab hbs
      obtain ⟨sub, hsub, hv, _⟩ := wp_to_ok_l
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := a, «end» := b } s
          (by exact hab) (by exact hbs))
      exact ⟨sub, hsub, hv⟩
    have h4eq : ∀ (sub : Slice U8) (base : Nat) (hbase : base + 4 ≤ 32),
        sub.val = chunk.val.slice base (base + 4) →
        core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 sub =
          ok (.Ok (Array.make 4#usize [chunk.val[base]'(by omega), chunk.val[base+1]'(by omega),
            chunk.val[base+2]'(by omega), chunk.val[base+3]'(by omega)])) := by
      intro sub base hbase hv
      have hlen_sl : (chunk.val.slice base (base + 4)).length = 4 := by
        rw [List.slice_length, hlen32]; omega
      obtain ⟨res, hres, hpost⟩ := wp_to_ok_l
        (core.array.TryFromArrayCopySlice.try_from.step 4#usize core.marker.CopyU8 sub)
      cases res with
      | Err _ =>
        have hne4 : sub.val.length ≠ 4 := hpost
        rw [hv, hlen_sl] at hne4; exact (hne4 rfl).elim
      | Ok arr =>
        rw [hres]; refine congrArg (fun a => ok (core.result.Result.Ok a)) ?_
        apply array_eq_of_val_eq_l
        rw [hpost.1, hv]; simp only [Array.make, Array.from_val]
        apply List.ext_getElem (by rw [hlen_sl]; rfl)
        intro j hj1 _
        have hj4 : j < 4 := by rw [hlen_sl] at hj1; exact hj1
        simp only [List.slice, List.getElem_take, List.getElem_drop]
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
    have hslice_comp : ∀ (l : List U8) (a b c d : Nat), c ≤ d → d ≤ b - a →
        (l.slice a b).slice c d = l.slice (a + c) (a + d) := by
      intro l a b c d hcd hdb
      simp only [List.slice, List.drop_take, List.drop_drop, List.take_take]
      congr 1; omega
    obtain ⟨s08, hs08, hs08v⟩ := hsub s16 0#usize 8#usize (by decide) (by rw [hs16_len]; decide)
    obtain ⟨s816, hs816, hs816v⟩ := hsub s16 8#usize 16#usize (by decide) (by rw [hs16_len]; decide)
    have hs08v' : s08.val = chunk.val.slice 0 8 := by
      rw [hs08v, hs16]; change (chunk.val.slice 0 16).slice 0 8 = _; exact hslice_comp _ 0 16 0 8 (by decide) (by decide)
    have hs816v' : s816.val = chunk.val.slice 8 16 := by
      rw [hs816v, hs16]; change (chunk.val.slice 0 16).slice 8 16 = _; exact hslice_comp _ 0 16 8 16 (by decide) (by decide)
    have hs08_len : s08.val.length = 8 := by rw [hs08v', List.slice_length, hlen32]; omega
    have hs816_len : s816.val.length = 8 := by rw [hs816v', List.slice_length, hlen32]; omega
    obtain ⟨s04, hs04, hs04v⟩ := hsub s08 0#usize 4#usize (by decide) (by rw [hs08_len]; decide)
    obtain ⟨s48, hs48, hs48v⟩ := hsub s08 4#usize 8#usize (by decide) (by rw [hs08_len]; decide)
    obtain ⟨s812, hs812, hs812v⟩ := hsub s816 0#usize 4#usize (by decide) (by rw [hs816_len]; decide)
    obtain ⟨s1216, hs1216, hs1216v⟩ := hsub s816 4#usize 8#usize (by decide) (by rw [hs816_len]; decide)
    have hs04v' : s04.val = chunk.val.slice 0 4 := by
      rw [hs04v, hs08v']; change (chunk.val.slice 0 8).slice 0 4 = _; exact hslice_comp _ 0 8 0 4 (by decide) (by decide)
    have hs48v' : s48.val = chunk.val.slice 4 8 := by
      rw [hs48v, hs08v']; change (chunk.val.slice 0 8).slice 4 8 = _; exact hslice_comp _ 0 8 4 8 (by decide) (by decide)
    have hs812v' : s812.val = chunk.val.slice 8 12 := by
      rw [hs812v, hs816v']; change (chunk.val.slice 8 16).slice 0 4 = _; exact hslice_comp _ 8 16 0 4 (by decide) (by decide)
    have hs1216v' : s1216.val = chunk.val.slice 12 16 := by
      rw [hs1216v, hs816v']; change (chunk.val.slice 8 16).slice 4 8 = _; exact hslice_comp _ 8 16 4 8 (by decide) (by decide)
    have hnotge : ∀ (x : U32), ¬ (PVSourcePort.Reduce.m31Modulus ≤ x.val) → ¬ (x ≥ ProverAspis.aspis_core.field.P) := by
      intro x hx hge
      have hPval : ProverAspis.aspis_core.field.P.val = PVSourcePort.Reduce.m31Modulus := by
        unfold ProverAspis.aspis_core.field.P PVSourcePort.Reduce.m31Modulus; decide
      have : ProverAspis.aspis_core.field.P.val ≤ x.val := hge
      rw [hPval] at this; exact hx this
    have h0' := hnotge _ h0
    have h1' := hnotge _ h1
    have h2' := hnotge _ h2
    have h3' := hnotge _ h3
    unfold ProverAspis.aspis_core.field.QM31.from_le_bytes
      ProverAspis.aspis_core.field.CM31.from_le_bytes
      ProverAspis.aspis_core.field.M31.from_le_bytes
    rw [hs08, bind_ok, hs04, bind_ok, h4eq s04 0 (by decide) hs04v', bind_ok]
    simp only [Nat.reduceAdd, Array.make, Aeneas.Std.lift, bind_ok, h0', ↓reduceIte]
    rw [hs48, bind_ok, h4eq s48 4 (by decide) hs48v', bind_ok]
    simp only [Nat.reduceAdd, Array.make, Aeneas.Std.lift, bind_ok, h1', ↓reduceIte]
    rw [hs816, bind_ok, hs812, bind_ok, h4eq s812 8 (by decide) hs812v', bind_ok]
    simp only [Nat.reduceAdd, Array.make, Aeneas.Std.lift, bind_ok, h2', ↓reduceIte]
    rw [hs1216, bind_ok, h4eq s1216 12 (by decide) hs1216v', bind_ok]
    simp only [Nat.reduceAdd, Array.make, Aeneas.Std.lift, bind_ok, h3', ↓reduceIte]

/-- Reverse `ValidatedRecord.decode_k` (X1 → PA): given `ValidRecordFields` on `vr.payload`
(supplied by `Prefix.parse`), if X1's `decode_k` succeeds with `arr_x1`, then PA's `decode_k`
succeeds with `arr_pa` such that `mapArray trQM31 arr_pa = arr_x1` and `HasCanon.canon arr_pa`. -/
theorem x1_decode_k_ok_implies_pa
    (N : Usize) (vr : ProverAspis.r1_wire.ValidatedRecord) (offset_values : Usize)
    (arr_x1 : Array AspisX1.aspis_core.field.QM31 N)
    (h32N : 32 * N.val < 2 ^ 32)
    (hvalid : ∀ s, ProverAspis.r1_wire.ValidatedRecord.payload vr = ok s → ValidRecordFields s)
    (hx1 : AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k N
      (trValidatedRecord vr) offset_values = ok (.Ok arr_x1)) :
    ∃ arr_pa : Array ProverAspis.aspis_core.field.QM31 N,
      ProverAspis.r1_wire.ValidatedRecord.decode_k N vr offset_values = ok (.Ok arr_pa) ∧
      mapArray trQM31 arr_pa = arr_x1 ∧
      HasCanon.canon arr_pa := by
  -- Prove PA succeeds with SOME `arr_pa`, then conclude via `pa_decode_k_ok_implies_x1`!
  have hpa_ex : ∃ arr_pa, ProverAspis.r1_wire.ValidatedRecord.decode_k N vr offset_values = ok (.Ok arr_pa) := by
    unfold AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k at hx1
    unfold ProverAspis.r1_wire.ValidatedRecord.decode_k
    by_cases hrow : vr.row < 14#u8
    · have hrow' : (trValidatedRecord vr).row < 14#u8 := hrow
      simp only [hrow', ↓reduceIte] at hx1; cases ok_inj_l hx1
    · have hrow' : ¬ ((trValidatedRecord vr).row < 14#u8) := hrow
      simp only [hrow, hrow', ↓reduceIte, Aeneas.Std.lift, bind_ok] at hx1 ⊢
      cases ho : Usize.checked_mul offset_values 32#usize with
      | none => simp only [ho] at hx1; cases ok_inj_l hx1
      | some v =>
        simp only [ho] at hx1 ⊢
        have hv_val : v.val = offset_values.val * 32 := by
          have hspec := Usize.checked_mul_bv_spec offset_values 32#usize
          rw [ho] at hspec; simpa using hspec.2.1
        cases ho1 : Usize.checked_mul N 32#usize with
        | none => simp only [ho1] at hx1; cases ok_inj_l hx1
        | some v1 =>
          simp only [ho1] at hx1 ⊢
          have hv1_val : v1.val = 32 * N.val := by
            have hspec := Usize.checked_mul_bv_spec N 32#usize
            rw [ho1] at hspec; have h32 : (32#usize : Usize).val = 32 := rfl
            have := hspec.2.1; rw [h32] at this; omega
          cases ho2 : Usize.checked_add v v1 with
          | none => simp only [ho2] at hx1; cases ok_inj_l hx1
          | some v2 =>
            simp only [ho2] at hx1 ⊢
            have hv2_val : v2.val = v.val + v1.val := by
              have hspec := Usize.checked_add_bv_spec v v1
              rw [ho2] at hspec; exact hspec.2.1
            have hpay_eq : ProverAspis.r1_wire.ValidatedRecord.payload vr =
                AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.payload (trValidatedRecord vr) := by
              unfold ProverAspis.r1_wire.ValidatedRecord.payload
                AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.payload trValidatedRecord; rfl
            rw [← hpay_eq] at hx1
            obtain ⟨s, hpay, hx1⟩ := ok_of_bind_ok_l hx1
            rw [hpay, bind_ok]
            obtain ⟨o3, hget, hx1⟩ := ok_of_bind_ok_l hx1
            rw [hget, bind_ok]
            cases o3 with
            | none => cases ok_inj_l hx1
            | some v3 =>
              dsimp only at hx1 ⊢
              have hv3_bounds : v.val ≤ v2.val ∧ v2.val ≤ s.val.length ∧
                  v3.val = s.val.slice v.val v2.val := by
                by_cases hc : v.val ≤ v2.val ∧ v2.val ≤ s.val.length
                · obtain ⟨sub', hsub', hsub'v, _⟩ := wp_to_ok_l
                    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := v, «end» := v2 } s
                      (by change v.val ≤ v2.val; exact hc.1) (by change v2.val ≤ s.val.length; exact hc.2))
                  unfold core.slice.Slice.get core.slice.index.SliceIndexRangeUsizeSlice
                    core.slice.index.SliceIndexRangeUsizeSlice.get at hget
                  dsimp only at hget
                  have hc' : v ≤ v2 ∧ v2.val ≤ s.length := hc
                  simp only [hc', ↓reduceIte] at hget
                  have hv3' : v3 = sub' := by
                    unfold core.slice.index.SliceIndexRangeUsizeSlice.index at hsub'
                    dsimp only at hsub'; simp only [hc', ↓reduceIte] at hsub'
                    exact (Option.some.inj (ok_inj_l hget)).symm.trans (ok_inj_l hsub')
                  exact ⟨hc.1, hc.2, hv3' ▸ hsub'v⟩
                · unfold core.slice.Slice.get core.slice.index.SliceIndexRangeUsizeSlice
                    core.slice.index.SliceIndexRangeUsizeSlice.get at hget
                  dsimp only at hget
                  have hc' : ¬ (v ≤ v2 ∧ v2.val ≤ s.length) := hc
                  simp only [hc', ↓reduceIte] at hget; cases ok_inj_l hget
              have hv3_len : v3.val.length = 32 * N.val := by
                rw [hv3_bounds.2.2, List.slice_length]; omega
              have hv_fields := hvalid s hpay
              unfold ProverAspis.r1_wire.decode_checked_k_bytes
              -- Induct on remaining iterations `rem = N.val - i.val` of `decode_checked_k_bytes_loop`.
              have hloop : ∀ (rem : Nat) (i : Usize)
                  (acc : Array ProverAspis.aspis_core.field.QM31 N),
                  i.val + rem = N.val →
                  ∃ out, ProverAspis.r1_wire.decode_checked_k_bytes_loop v3 vr.row offset_values acc i none =
                    ok (out, none) := by
                intro rem; induction rem with
                | zero =>
                  intro i acc hi
                  refine ⟨acc, ?_⟩
                  unfold ProverAspis.r1_wire.decode_checked_k_bytes_loop
                  rw [loop.eq_1]
                  have hge : ¬ (i < N) := by intro hlt; change i.val < N.val at hlt; omega
                  simp [ProverAspis.r1_wire.decode_checked_k_bytes_loop.body, hge]
                | succ rem ih =>
                  intro i acc hi
                  have hilt : i < N := by change i.val < N.val; omega
                  have h32i_lt : 32 * i.val + 32 ≤ 32 * N.val := by omega
                  have hsz := hsz_usize_rs
                  have hst_val : (Usize.wrapping_mul 32#usize i).val = 32 * i.val := by
                    unfold Usize.wrapping_mul; rw [UScalar.wrapping_mul_val_eq]
                    have h32 : (32#usize : Usize).val = 32 := rfl; rw [h32]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hen16_val : (Usize.wrapping_add (Usize.wrapping_mul 32#usize i) 16#usize).val = 32 * i.val + 16 := by
                    unfold Usize.wrapping_add; rw [UScalar.wrapping_add_val_eq, hst_val]
                    have h16 : (16#usize : Usize).val = 16 := rfl; rw [h16]
                    exact Nat.mod_eq_of_lt (by omega)
                  obtain ⟨s16, hs16, hs16_val⟩ := wp_to_ok_l
                    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                      { start := Usize.wrapping_mul 32#usize i,
                        «end» := Usize.wrapping_add (Usize.wrapping_mul 32#usize i) 16#usize } v3
                      (by change (Usize.wrapping_mul 32#usize i).val ≤ _; rw [hst_val, hen16_val]; omega)
                      (by change (Usize.wrapping_add _ _).val ≤ v3.val.length; rw [hen16_val, hv3_len]; omega))
                  let chunk : Slice U8 :=
                    Slice.from (s.val.slice (32 * (offset_values.val + i.val)) (32 * (offset_values.val + i.val) + 32))
                      (by have hlen := s.property; rw [List.slice_length]; omega)
                  obtain ⟨w, hw, _, _⟩ := hv_fields (offset_values.val + i.val) (by omega)
                  have hs16_chunk : s16.val = chunk.val.slice 0 16 := by
                    rw [hs16_val.1, hst_val, hen16_val, hv3_bounds.2.2]
                    dsimp only [chunk]; rw [Slice.from_val]
                    simp only [List.slice, List.drop_take, List.drop_drop, List.take_take]
                    have h1 : v.val + 32 * i.val = 32 * (offset_values.val + i.val) + 0 := by omega
                    have h2 : min (32 * i.val + 16 - 32 * i.val) (v2.val - v.val - 32 * i.val) =
                        min (16 - 0) (32 * (offset_values.val + i.val) + 32 - 32 * (offset_values.val + i.val) - 0) := by omega
                    rw [h1, h2]
                  have hqm31 : ProverAspis.aspis_core.field.QM31.from_le_bytes s16 = ok (some w.c0) :=
                    qm31_from_le_bytes_of_wide_rs chunk s16 w hw hs16_chunk
                  have hchecked : ProverAspis.r1_wire.checked_k_at v3 i = ok (some w.c0) := by
                    unfold ProverAspis.r1_wire.checked_k_at
                    simp only [Aeneas.Std.lift, bind_ok]
                    change Aeneas.Std.bind (core.slice.index.SliceIndexRangeUsizeSlice.index _ v3) _ = _
                    rw [hs16, bind_ok, hqm31]
                  obtain ⟨acc1, hupd, _⟩ := wp_to_ok_l (Array.update_spec acc i w.c0 (by simpa using hilt))
                  have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
                    unfold Usize.wrapping_add; rw [UScalar.wrapping_add_val_eq]
                    have h1 : (1#usize : Usize).val = 1 := rfl; rw [h1]
                    exact Nat.mod_eq_of_lt (by omega)
                  obtain ⟨out, hout⟩ := ih (Usize.wrapping_add i 1#usize) acc1 (by omega)
                  refine ⟨out, ?_⟩
                  unfold ProverAspis.r1_wire.decode_checked_k_bytes_loop
                  rw [loop.eq_1]
                  have hbody : ProverAspis.r1_wire.decode_checked_k_bytes_loop.body
                      v3 vr.row offset_values acc i none = ok (.cont (acc1, Usize.wrapping_add i 1#usize, none)) := by
                    unfold ProverAspis.r1_wire.decode_checked_k_bytes_loop.body
                    simp only [hilt, ↓reduceIte, core.option.Option.is_none, hchecked, hupd, Aeneas.Std.lift, bind_ok]
                    rfl
                  simp only [hbody, bind_ok]; exact hout
              obtain ⟨out, hout⟩ := hloop N.val 0#usize (Array.repeat N ProverAspis.aspis_core.field.QM31.ZERO) (by simp)
              refine ⟨out, ?_⟩
              change (do
                let (out1, failed) ← ProverAspis.r1_wire.decode_checked_k_bytes_loop v3 vr.row offset_values
                  (Array.repeat N ProverAspis.aspis_core.field.QM31.ZERO) 0#usize none
                match failed with
                | none => ok (core.result.Result.Ok out1)
                | some e => ok (core.result.Result.Err e)) = ok (.Ok out)
              rw [hout, bind_ok]
              rfl
  obtain ⟨arr_pa, hpa⟩ := hpa_ex
  obtain ⟨hx1', hidx⟩ := pa_decode_k_ok_implies_x1 N vr offset_values arr_pa h32N hpa
  have heq : mapArray trQM31 arr_pa = arr_x1 := by
    have h := ok_inj_l (hx1'.symm.trans hx1); injection h
  have hcan : HasCanon.canon arr_pa := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hidx j (by simpa using hj)
  exact ⟨arr_pa, hpa, heq, hcan⟩


/-! ## 5. Reverse `public_bytes`, `public_transcript`, `r1_wire.begin`, `semantic_rounds`, `claims` -/

private theorem pa_public_semantic_rev
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) :
    RevLiftOkWith trSemanticPublic (fun _ => True)
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub)
      (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (trPublic pub)) := by
  cases pub <;> (
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public
    exact RevLiftOkWith.ok rfl trivial)

private theorem pa_validate_fee_rev (amount : U32) (payout : Array U8 32#usize) :
    RevLiftOkWith
      (fun r : core.result.Result Unit ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PaymentStatementFormatError =>
        match r with
        | .Ok u => core.result.Result.Ok u
        | .Err _ => core.result.Result.Err AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PaymentStatementFormatError.InvalidFee)
      (fun _ => True)
      (ProverAspis.aspis_statement.pool_v1.payment_relation.validate_fee amount payout)
      (AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee amount payout) := by
  unfold ProverAspis.aspis_statement.pool_v1.payment_relation.validate_fee
    AspisX1.aspis_statement.pool_v1.payment_relation.validate_fee
  have hVL : ProverAspis.aspis_statement.spend.VALUE_LIMIT = AspisX1.aspis_statement.spend.VALUE_LIMIT := by
    unfold ProverAspis.aspis_statement.spend.VALUE_LIMIT AspisX1.aspis_statement.spend.VALUE_LIMIT; rfl
  rw [← hVL]
  apply RevLiftOkWith.bind_eq; intro i
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok rfl trivial
  · intro _; apply RevLiftOkWith.bind_eq; intro b
    apply RevLiftOkWith.ite <;> (intro _; exact RevLiftOkWith.ok rfl trivial)

private theorem pa_public_bytes_fields_rev (out : alloc.vec.Vec U8) (values : Slice U32) :
    RevLiftOkWith (fun p => (mapCoreResult id trPrefixR0Error p.1, p.2)) (fun _ => True)
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out values)
      (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out values) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields
  apply RevLiftOkWith.bind_eq; intro iter
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop
  exact RevLiftOkWith.loop (trS := id)
    (trR := fun p : (core.result.Result Unit ProverAspis.aspis_core.state_only_prefix.r0.Error) × alloc.vec.Vec U8 =>
      (mapCoreResult id trPrefixR0Error p.1, p.2))
    (PS := fun _ => True) (PR := fun _ => True)
    (fun ⟨it, o⟩ _ => by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body
      rw [← pa_P_eq_x1]
      apply RevLiftOkWith.bind_eq; intro ⟨opt, it1⟩
      cases opt with
      | none => exact RevLiftOkWith.ok rfl trivial
      | some val =>
        apply RevLiftOkWith.ite
        · intro _; exact RevLiftOkWith.ok rfl trivial
        · intro _; simp only [Aeneas.Std.lift, bind_ok]
          apply RevLiftOkWith.bind_eq; intro o1
          exact RevLiftOkWith.ok rfl trivial)
    (iter, out) trivial

private theorem pa_public_bytes_frontier_rev (out : alloc.vec.Vec U8)
    (values : Array (Array U32 8#usize) 20#usize) :
    RevLiftOkWith (fun p => (mapCoreResult id trPrefixR0Error p.1, p.2)) (fun _ => True)
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier out values)
      (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier out values) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier
  simp only [Aeneas.Std.lift, bind_ok]
  repeat
    first
    | (apply RevLiftOkWith.bind_eq; intro _)
    | (apply RevLiftOkWith.bind (pa_public_bytes_fields_rev _ _); rintro ⟨_, _⟩ _)
    | (apply revLiftOkWith_try_branch_cases id trPrefixR0Error (fun _ => True);
       · cases ‹core.result.Result Unit ProverAspis.aspis_core.state_only_prefix.r0.Error› <;> trivial
       · intro res; dsimp only
         apply RevLiftOkWith.bind (revLiftOkWith_from_residual id trPrefixR0Error (fun _ => True) res); intro _ _
         exact RevLiftOkWith.ok rfl trivial
       intro _ _; dsimp only)
    | (exact RevLiftOkWith.ok rfl trivial)

theorem pa_public_bytes_rev
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) :
    RevLiftOk (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub)
      (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes (trPublic pub)) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
  apply RevLiftOkWith.bind (pa_public_semantic_rev pub); intro p _
  simp only [trSemanticPublic, trLatePublic, trLiveSnapshot, trAfterstate]
  apply RevLiftOkWith.bind (pa_validate_fee_rev p.fee_amount p.fee_payout_token_account); intro r _
  have hmap : RevLiftOk
      (core.result.Result.map_err
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError
        r ())
      (core.result.Result.map_err
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError
        (match r with
          | .Ok u => core.result.Result.Ok u
          | .Err _ => core.result.Result.Err AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1PaymentStatementFormatError.InvalidFee) ()) := by
    cases r <;> (
      simp only [core.result.Result.map_err,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError.call_once,
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError,
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError.call_once,
        bind_ok, bind_tc_ok]
      exact RevLiftOkWith.ok rfl trivial)
  apply RevLiftOkWith.bind hmap; intro r1 hr1
  apply RevLiftOkWith.bind (RevLiftOk.try_branch r1 hr1); intro cf _
  cases cf with
  | Break res => dsimp only [HasTr.tr, mapOpsCF]; exact RevLiftOk.from_residual res
  | Continue _ =>
    dsimp only [HasTr.tr, mapOpsCF]
    cases p.variant <;> cases p.recipient <;> cases p.withdrawal_amount <;> cases p.destination <;> (
      simp only [trCompiledVariant, Aeneas.Std.lift, bind_ok]
      try rw [← pa_P_eq_x1]
      repeat
        first
        | (apply RevLiftOkWith.bind (pa_public_bytes_fields_rev _ _); rintro ⟨_, _⟩ _)
        | (apply RevLiftOkWith.bind (pa_public_bytes_frontier_rev _ _); rintro ⟨_, _⟩ _)
        | (apply revLiftOkWith_try_branch_cases id trPrefixR0Error (fun _ => True);
           · cases ‹core.result.Result Unit ProverAspis.aspis_core.state_only_prefix.r0.Error› <;> trivial
           · intro res; dsimp only
             intro out hout
             obtain ⟨a, ha, htr, _⟩ := revLiftOkWith_from_residual (mapVec id) trPrefixR0Error (fun _ => True) res out hout
             exact ⟨a, ha, by cases a <;> simpa [HasTr.tr, mapCoreResult, mapVec_id_rs] using htr,
               by cases a <;> simp [HasCanon.canon]⟩
           intro _ _; dsimp only)
        | (apply RevLiftOkWith.bind_eq; intro _)
        | (apply RevLiftOkWith.ite <;> intro _)
        | (exact RevLiftOkWith.ok (by simp [HasTr.tr, mapCoreResult, mapVec_id_rs]) (fun _ _ => trivial)))

private theorem pa_sem_transcript_new_rev
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (pub_bytes : Slice U8) (c1_root : Array U8 32#usize) :
    RevLiftOkWith (mapCoreResult (trSemanticTranscript h2) trR1WireError)
      (fun r => match r with | .Ok t => t.hash = h1 | .Err _ => True)
      (ProverAspis.r1_wire.SemanticTranscript.new d1 h1 pub_bytes c1_root)
      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.new d2 h2 pub_bytes c1_root) := by
  unfold ProverAspis.r1_wire.SemanticTranscript.new
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.new
  have hdom : ProverAspis.r1_wire.DOMAIN = AspisX1.aspis_r1_cost_probe.r1_wire.DOMAIN := by
    unfold ProverAspis.r1_wire.DOMAIN AspisX1.aspis_r1_cost_probe.r1_wire.DOMAIN; rfl
  rw [← hdom]
  apply RevLiftOkWith.bind_eq; intro r
  intro res hres
  cases r with
  | Err e =>
    simp only [core.result.Result.map_err,
      ProverAspis.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
      ProverAspis.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
      AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
      AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_ok, bind_tc_ok] at hres ⊢
    have h := ok_inj_l hres; subst h; exact ⟨_, rfl, rfl, trivial⟩
  | Ok val =>
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      Aeneas.Std.lift, bind_ok] at hres ⊢
    obtain ⟨a1, ha1, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq] at ha1
    rw [ha1, bind_ok]
    have h := ok_inj_l hres; subst h
    exact ⟨_, rfl, rfl, rfl⟩

theorem pa_public_transcript_rev
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1_root : Array U8 32#usize) :
    RevLiftOkWith (mapCoreResult (trSemanticTranscript h2) trR1WireError)
      (fun r => match r with | .Ok t => t.hash = h1 | .Err _ => True)
      (ProverAspis.r1_semantic.public_transcript d1 pub h1 c1_root)
      (AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript d2 (trPublic pub) h2 c1_root) := by
  unfold ProverAspis.r1_semantic.public_transcript
    AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript
  apply RevLiftOkWith.bind (pa_public_bytes_rev pub); intro r _
  have hmap : RevLiftOk
      (core.result.Result.map_err
        (ProverAspis.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError d1) r ())
      (core.result.Result.map_err
        (AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError d2) (HasTr.tr r) ()) := by
    cases r <;> (
      simp only [HasTr.tr, mapCoreResult, core.result.Result.map_err,
        ProverAspis.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
        ProverAspis.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
        AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        bind_ok, bind_tc_ok]
      exact RevLiftOkWith.ok rfl (by simp [HasCanon.canon]))
  apply RevLiftOkWith.bind hmap; intro r1 hr1
  apply RevLiftOkWith.bind (RevLiftOk.try_branch r1 hr1); intro cf _
  cases cf with
  | Break res =>
    dsimp only [HasTr.tr, mapOpsCF]
    intro out hout
    cases res with
    | Ok n => nomatch n
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, HasTr.tr, mapCoreResult, bind_tc_ok] at hout ⊢
      have := ok_inj_l hout; subst this
      exact ⟨_, rfl, rfl, trivial⟩
  | Continue val =>
    dsimp only [HasTr.tr, mapOpsCF]; rw [mapVec_id_rs]
    exact pa_sem_transcript_new_rev hd (alloc.vec.Vec.deref val) c1_root

theorem pa_sample_block_validated_rev
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (row : U8) (framed : Slice U8) :
    RevLiftOkWith (fun p => (mapCoreResult id trR1WireError p.1, trSemanticTranscript h2 p.2))
      (fun p => p.2.hash = h1)
      (ProverAspis.r1_wire.SemanticTranscript.sample_block_validated d1 t row framed)
      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated d2
        (trSemanticTranscript h2 t) row framed) := by
  unfold ProverAspis.r1_wire.SemanticTranscript.sample_block_validated
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated
  simp only [trSemanticTranscript, Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok rfl ht
  · intro _; rw [ht]
    intro res hres
    obtain ⟨ab, hab, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq] at hab; rw [hab, bind_ok]
    obtain ⟨bl, hbl, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq] at hbl; rw [hbl, bind_ok]
    obtain ⟨st, hst, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq] at hst; rw [hst, bind_ok]
    have h := ok_inj_l hres; subst h
    exact ⟨_, rfl, rfl, rfl⟩

theorem pa_semantic_validated_rev
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (rec : ProverAspis.r1_wire.ValidatedRecord) :
    RevLiftOkWith (fun p => (mapCoreResult trQM31 trR1WireError p.1, trSemanticTranscript h2 p.2))
      (fun p => HasCanon.canon p.1 ∧ p.2.hash = h1)
      (ProverAspis.r1_wire.SemanticTranscript.semantic_validated d1 t rec)
      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated d2
        (trSemanticTranscript h2 t) (trValidatedRecord rec)) := by
  unfold ProverAspis.r1_wire.SemanticTranscript.semantic_validated
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated
  have hrow : ProverAspis.r1_wire.ValidatedRecord.impl.row rec = ok rec.row := rfl
  have hrowx : AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row (trValidatedRecord rec) = ok rec.row := rfl
  have hfr : ProverAspis.r1_wire.ValidatedRecord.impl.framed rec = ok rec.framed := rfl
  have hfrx : AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed (trValidatedRecord rec) = ok rec.framed := rfl
  rw [hrow, hrowx, bind_ok, bind_ok]
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok rfl ⟨trivial, ht⟩
  · intro _; rw [hfr, hfrx, bind_ok, bind_ok]
    apply RevLiftOkWith.bind (pa_sample_block_validated_rev hd t ht rec.row rec.framed)
    intro ⟨r, t1⟩ ht1
    apply revLiftOkWith_try_branch_cases id trR1WireError (fun _ => True) (by cases r <;> trivial)
    · intro res; dsimp only
      apply RevLiftOkWith.bind (revLiftOkWith_from_residual trQM31 trR1WireError PVQM31.CanonQM31 res)
      intro r1 hr1; exact RevLiftOkWith.ok rfl ⟨hr1, ht1⟩
    · intro val _; dsimp only
      apply RevLiftOkWith.bind (sampler_qm31_sample_rev val); intro q hq
      exact RevLiftOkWith.ok rfl ⟨hq, ht1⟩

theorem pa_circle_validated_rev
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (rec : ProverAspis.r1_wire.ValidatedRecord)
    (hrow2526 : rec.row = 25#u8 ∨ rec.row = 26#u8)
    (z_x1 : AspisX1.aspis_core.circle.SecureCirclePoint)
    (t'_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2)
    (hx1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated d2
      (trSemanticTranscript h2 t) (trValidatedRecord rec) = ok (.Ok z_x1, t'_x1)) :
    ∃ z_pa t'_pa,
      ProverAspis.r1_wire.SemanticTranscript.circle_validated d1 t rec = ok (.Ok z_pa, t'_pa) ∧
      trSecureCirclePoint z_pa = z_x1 ∧ trSemanticTranscript h2 t'_pa = t'_x1 ∧
      HasCanon.canon z_pa ∧ t'_pa.hash = h1 := by
  rcases rec with ⟨row, framed⟩
  dsimp only at hrow2526
  rcases hrow2526 with rfl | rfl
  · dsimp only [trValidatedRecord] at hx1
    rw [circle_validated_row25_x1] at hx1
    rw [circle_validated_row25_pa]
    obtain ⟨⟨r_x1, t1_x1⟩, hr_x1, hx1⟩ := ok_of_bind_ok_l hx1
    obtain ⟨⟨r_pa, t1_pa⟩, hr_pa, htr_r, ht1_h⟩ :=
      pa_sample_block_validated_rev hd t ht 25#u8 framed (r_x1, t1_x1) hr_x1
    have htr1 : mapCoreResult id trR1WireError r_pa = r_x1 := congrArg Prod.fst htr_r
    have htr2 : trSemanticTranscript h2 t1_pa = t1_x1 := congrArg Prod.snd htr_r
    subst htr1; subst htr2
    rw [hr_pa, bind_ok]
    cases r_pa with
    | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hx1
    | Ok blk =>
      dsimp only [mapCoreResult] at hx1
      rw [let_prod_branch_ok_rs] at hx1 ⊢; dsimp only at hx1 ⊢
      obtain ⟨scp_x1, hscp_x1, hx1⟩ := ok_of_bind_ok_l hx1
      obtain ⟨scp_pa, hscp_pa, hscp_tr, hscp_c⟩ :=
        pa_circle_sample_rev blk .First scp_x1 hscp_x1
      rw [hscp_pa, bind_ok]
      have heq := ok_inj_l hx1
      have h1' : scp_x1 = z_x1 := by injection heq with h1 _; injection h1
      have h2' : trSemanticTranscript h2 t1_pa = t'_x1 := by injection heq
      exact ⟨scp_pa, t1_pa, rfl, hscp_tr.trans h1', h2', hscp_c, ht1_h⟩
  · dsimp only [trValidatedRecord] at hx1
    rw [circle_validated_row26_x1] at hx1
    rw [circle_validated_row26_pa]
    obtain ⟨⟨r_x1, t1_x1⟩, hr_x1, hx1⟩ := ok_of_bind_ok_l hx1
    obtain ⟨⟨r_pa, t1_pa⟩, hr_pa, htr_r, ht1_h⟩ :=
      pa_sample_block_validated_rev hd t ht 26#u8 framed (r_x1, t1_x1) hr_x1
    have htr1 : mapCoreResult id trR1WireError r_pa = r_x1 := congrArg Prod.fst htr_r
    have htr2 : trSemanticTranscript h2 t1_pa = t1_x1 := congrArg Prod.snd htr_r
    subst htr1; subst htr2
    rw [hr_pa, bind_ok]
    cases r_pa with
    | Err _ => simp [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at hx1
    | Ok blk =>
      dsimp only [mapCoreResult] at hx1
      rw [let_prod_branch_ok_rs] at hx1 ⊢; dsimp only at hx1 ⊢
      obtain ⟨scp_x1, hscp_x1, hx1⟩ := ok_of_bind_ok_l hx1
      obtain ⟨scp_pa, hscp_pa, hscp_tr, hscp_c⟩ :=
        pa_circle_sample_rev blk .Second scp_x1 hscp_x1
      rw [hscp_pa, bind_ok]
      have heq := ok_inj_l hx1
      have h1' : scp_x1 = z_x1 := by injection heq with h1 _; injection h1
      have h2' : trSemanticTranscript h2 t1_pa = t'_x1 := by injection heq
      exact ⟨scp_pa, t1_pa, rfl, hscp_tr.trans h1', h2', hscp_c, ht1_h⟩

theorem pa_r1_wire_begin_rev
    {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (p : ProverAspis.r1_wire.Prefix)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1) :
    RevLiftOkWith (fun pair => (mapCoreResult trChallenges trR1WireError pair.1, trSemanticTranscript h2 pair.2))
      (fun pair => HasCanon.canon pair.1 ∧ pair.2.hash = h1)
      (ProverAspis.r1_wire.begin d1 p t)
      (AspisX1.aspis_r1_cost_probe.r1_wire.begin d2 (trPrefix p) (trSemanticTranscript h2 t)) := by
  unfold ProverAspis.r1_wire.begin AspisX1.aspis_r1_cost_probe.r1_wire.begin
  have hrep10 : Array.repeat 10#usize AspisX1.aspis_core.field.QM31.ZERO =
      mapArray trQM31 (Array.repeat 10#usize ProverAspis.aspis_core.field.QM31.ZERO) := by
    rw [mapArray_repeat, trQM31_zero_l]
  have hrep10_c : HasCanon.canon (Array.repeat 10#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
    canon_array_repeat canon_qm31_zero
  have hset_c : ∀ {a : Array ProverAspis.aspis_core.field.QM31 10#usize} {i : Usize} {x : ProverAspis.aspis_core.field.QM31},
      HasCanon.canon a → PVQM31.CanonQM31 x → HasCanon.canon (a.set i x) := by
    intro a i x ha hx y hy
    have hval : (a.set i x).val = a.val.set i.val x := by simp
    change y ∈ (a.set i x).val at hy; rw [hval] at hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    simp only [List.getElem_set]; split; exact hx; exact ha _ (List.getElem_mem _)
  have hmap_set : ∀ {a : Array ProverAspis.aspis_core.field.QM31 10#usize} {i : Usize} {x : ProverAspis.aspis_core.field.QM31},
      (mapArray trQM31 a).set i (trQM31 x) = mapArray trQM31 (a.set i x) := by
    intro a i x; apply array_eq_of_val_eq_l; simp [mapArray_val, List.map_set]
  let trB : (core.result.Result ProverAspis.aspis_core.state_only_prefix.r0.Challenges ProverAspis.r1_wire.Error) ×
      ProverAspis.r1_wire.SemanticTranscript H1 →
      (core.result.Result AspisX1.aspis_core.state_only_prefix.r0.Challenges AspisX1.aspis_r1_cost_probe.r1_wire.Error) ×
      AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2 :=
    fun pair => (mapCoreResult trChallenges trR1WireError pair.1, trSemanticTranscript h2 pair.2)
  let PB : (core.result.Result ProverAspis.aspis_core.state_only_prefix.r0.Challenges ProverAspis.r1_wire.Error) ×
      ProverAspis.r1_wire.SemanticTranscript H1 → Prop :=
    fun pair => HasCanon.canon pair.1 ∧ pair.2.hash = h1
  have hrow : ∀ {row : U8} {t_i : ProverAspis.r1_wire.SemanticTranscript H1}
      {k1 : ProverAspis.aspis_core.field.QM31 → ProverAspis.r1_wire.SemanticTranscript H1 →
        Result ((core.result.Result ProverAspis.aspis_core.state_only_prefix.r0.Challenges ProverAspis.r1_wire.Error) × ProverAspis.r1_wire.SemanticTranscript H1)}
      {k2 : AspisX1.aspis_core.field.QM31 → AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2 →
        Result ((core.result.Result AspisX1.aspis_core.state_only_prefix.r0.Challenges AspisX1.aspis_r1_cost_probe.r1_wire.Error) × AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2)},
      t_i.hash = h1 →
      (∀ v t', PVQM31.CanonQM31 v → t'.hash = h1 →
        RevLiftOkWith trB PB (k1 v t') (k2 (trQM31 v) (trSemanticTranscript h2 t'))) →
      RevLiftOkWith trB PB
        (do
          let r ← ProverAspis.r1_wire.Prefix.validated_record p row
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue vr =>
            let (r1, t') ← ProverAspis.r1_wire.SemanticTranscript.semantic_validated d1 t_i vr
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val => k1 val t'
            | .Break res =>
              let r_err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ProverAspis.aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame ProverAspis.r1_wire.Error) res
              ok (r_err, t')
          | .Break res =>
            let r_err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ProverAspis.aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame ProverAspis.r1_wire.Error) res
            ok (r_err, t_i))
        (do
          let r ← AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) row
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue vr =>
            let (r1, t') ← AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated d2 (trSemanticTranscript h2 t_i) vr
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val => k2 val t'
            | .Break res =>
              let r_err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                AspisX1.aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame AspisX1.aspis_r1_cost_probe.r1_wire.Error) res
              ok (r_err, t')
          | .Break res =>
            let r_err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              AspisX1.aspis_core.state_only_prefix.r0.Challenges (core.convert.FromSame AspisX1.aspis_r1_cost_probe.r1_wire.Error) res
            ok (r_err, trSemanticTranscript h2 t_i)) := by
    intro row t_i k1 k2 hti hk
    apply RevLiftOkWith.bind (pa_prefix_validated_record_rev p row); intro r _
    dsimp only [HasTr.tr]
    apply revLiftOkWith_try_branch_cases trValidatedRecord trR1WireError (fun _ => True) (by cases r <;> trivial)
    · intro res; dsimp only
      apply RevLiftOkWith.bind (revLiftOkWith_from_residual trChallenges trR1WireError CanonChallenges res)
      intro r_err hr_err; exact RevLiftOkWith.ok rfl ⟨by cases r_err <;> exact hr_err, hti⟩
    · intro vr _; dsimp only
      apply RevLiftOkWith.bind (pa_semantic_validated_rev hd t_i hti vr); rintro ⟨r1, t'⟩ ⟨hr1, ht'⟩
      dsimp only
      apply revLiftOkWith_try_branch_cases trQM31 trR1WireError PVQM31.CanonQM31 hr1
      · intro res; dsimp only
        apply RevLiftOkWith.bind (revLiftOkWith_from_residual trChallenges trR1WireError CanonChallenges res)
        intro r_err hr_err; exact RevLiftOkWith.ok rfl ⟨by cases r_err <;> exact hr_err, ht'⟩
      · intro val hval; dsimp only; exact hk val t' hval ht'
  have hmut : ∀ {a : Array ProverAspis.aspis_core.field.QM31 10#usize} {k : Usize}
      (hk : k.val < 10)
      {k1 : ProverAspis.aspis_core.field.QM31 → (ProverAspis.aspis_core.field.QM31 → Array ProverAspis.aspis_core.field.QM31 10#usize) →
        Result ((core.result.Result ProverAspis.aspis_core.state_only_prefix.r0.Challenges ProverAspis.r1_wire.Error) × ProverAspis.r1_wire.SemanticTranscript H1)}
      {k2 : AspisX1.aspis_core.field.QM31 → (AspisX1.aspis_core.field.QM31 → Array AspisX1.aspis_core.field.QM31 10#usize) →
        Result ((core.result.Result AspisX1.aspis_core.state_only_prefix.r0.Challenges AspisX1.aspis_r1_cost_probe.r1_wire.Error) × AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2)},
      RevLiftOkWith trB PB
        (k1 (a.val[k.val]'(by rw [a.property]; simp; omega)) (a.set k))
        (k2 ((mapArray trQM31 a).val[k.val]'(by rw [(mapArray trQM31 a).property]; simp; omega)) ((mapArray trQM31 a).set k)) →
      RevLiftOkWith trB PB
        (do let (x, back) ← Array.index_mut_usize a k; k1 x back)
        (do let (x, back) ← Array.index_mut_usize (mapArray trQM31 a) k; k2 x back) := by
    intro a k hk k1 k2 hcont
    have hm1 : Array.index_mut_usize a k = ok (a.val[k.val]'(by rw [a.property]; simp; omega), a.set k) := by
      obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l (Array.index_mut_usize_spec a k (by simp; omega))
      rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
    have hm2 : Array.index_mut_usize (mapArray trQM31 a) k =
        ok ((mapArray trQM31 a).val[k.val]'(by rw [(mapArray trQM31 a).property]; simp; omega), (mapArray trQM31 a).set k) := by
      obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l (Array.index_mut_usize_spec (mapArray trQM31 a) k (by simp; omega))
      rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
    rw [hm1, hm2, bind_ok, bind_ok]; exact hcont
  refine hrow ht (fun v0 t1 hv0 ht1 => ?_)
  refine hrow ht1 (fun v1 t2 hv1 ht2 => ?_)
  refine hrow ht2 (fun v2 t3 hv2 ht3 => ?_)
  rw [hrep10]
  refine hrow ht3 (fun v3 t4 hv3 ht4 => ?_)
  apply hmut (by decide)
  refine hrow ht4 (fun v4 t5 hv4 ht5 => ?_)
  rw [hmap_set]; apply hmut (by decide)
  refine hrow ht5 (fun v5 t6 hv5 ht6 => ?_)
  rw [hmap_set]; apply hmut (by decide)
  refine hrow ht6 (fun v6 t7 hv6 ht7 => ?_)
  rw [hmap_set]; apply hmut (by decide)
  refine hrow ht7 (fun v7 t8 hv7 ht8 => ?_)
  rw [hmap_set]; apply hmut (by decide)
  refine hrow ht8 (fun v8 t9 hv8 ht9 => ?_)
  rw [hmap_set]; apply hmut (by decide)
  refine hrow ht9 (fun v9 t10 hv9 ht10 => ?_)
  rw [hmap_set]; apply hmut (by decide)
  refine hrow ht10 (fun v10 t11 hv10 ht11 => ?_)
  rw [hmap_set]; apply hmut (by decide)
  refine hrow ht11 (fun v11 t12 hv11 ht12 => ?_)
  rw [hmap_set]; apply hmut (by decide)
  refine hrow ht12 (fun v12 t13 hv12 ht13 => ?_)
  rw [hmap_set]; apply hmut (by decide)
  refine hrow ht13 (fun v13 t14 hv13 ht14 => ?_)
  rw [hmap_set]
  refine hrow ht14 (fun v14 t15 hv14 ht15 => ?_)
  exact RevLiftOkWith.ok rfl
    ⟨⟨hv0, hv1, hv2,
      hset_c (hset_c (hset_c (hset_c (hset_c (hset_c (hset_c (hset_c (hset_c (hset_c hrep10_c
        hv3) hv4) hv5) hv6) hv7) hv8) hv9) hv10) hv11) hv12,
      hv13, hv14⟩, ht15⟩

end CpVerif.Reverse
end
