import CpVerifReverseSemantic
import CpVerifReverseWeights
import CpLinkVerifyPrepare

/-! # Stage 3 Closed Forward & Reverse Bridge (`verifier.candidate.one_tx.prepare_packed`)

Provides both directions for Stage 3 (`prepare_packed`) with **`hTerminal` 100% discharged**:

1. `BufTryReserveOkPA`: `ProverAspis` counterpart of `BufTryReserveOkX1` (`n ≤ 14759`).
2. `pa_prepare_packed_ok_implies_x1_closed` (PA → X1, zero `hTerminal`):
   discharges `r1_semantic.verify_unobserved` via
   `CpVerif.Reverse.pa_r1_semantic_verify_unobserved_ok_implies_x1_closed`.
3. Reverse bridges for `expand_values`, `expand_semantic`, `wide_view`, `sampler.*`,
   `Transcript.{new, scalar, queries}`, `weights.field`, `second_alpha`,
   `prepared_claim_{dot, sum}`, `prepared_claim`, `Prepared.new`, and
   `x1_prepare_packed_ok_implies_pa` (X1 → PA, zero `hTerminal`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpVerif.Reverse

open Aeneas Aeneas.Std Result ControlFlow
open PTOP.R2L.S8 CpLink.VerifyBridge CpVerif CpVerif.TerminalBridge

/-! ## 1. PA Buffer Allocation Contract & Local Utilities -/

/-- `ProverAspis` counterpart of `BufTryReserveOkX1`: heap buffer allocation
(`n ≤ 14759`, matching `LOGICAL_SEMANTIC + LOGICAL_Y1 = 13831 + 928`) succeeds without OOM. -/
def BufTryReserveOkPA : Prop :=
  ∀ (v : alloc.vec.Vec U8) (n : Usize), n.val ≤ 14759 →
    ∃ v', _root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v')

private theorem pa_heap_filled_u8_ok
    (hResPA : PATryReserveExactContents)
    (hBufPA : BufTryReserveOkPA)
    (n : Usize) (hn : n.val ≤ 14759) (value : U8) :
    ∃ out : alloc.vec.Vec U8,
      ProverAspis.aspis_core.r0.heap.filled core.marker.CopyU8 n value = ok (.Ok out) ∧
      out.val = List.replicate n.val value := by
  unfold ProverAspis.aspis_core.r0.heap.filled
  obtain ⟨v', hv'⟩ := hBufPA (alloc.vec.Vec.new U8) n hn
  have heq := hResPA (alloc.vec.Vec.new U8) n (.Ok ()) v' hv'
  subst heq
  rw [hv', bind_ok]
  have hcl : core.marker.CopyU8.cloneInst.clone value = ok value := rfl
  simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.resize, alloc.vec.Vec.new, hcl, List.resize]

private theorem x1_heap_filled_u8_val
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (n : Usize) (value : U8) (out : alloc.vec.Vec U8)
    (h : AspisX1.aspis_core.r0.heap.filled core.marker.CopyU8 n value = ok (.Ok out)) :
    out.val = List.replicate n.val value := by
  unfold AspisX1.aspis_core.r0.heap.filled at h
  obtain ⟨⟨r, v'⟩, hr, h⟩ := ok_of_bind_ok_l h
  have heq := hResX1 alloc.alloc.Global (alloc.vec.Vec.new U8) n r v' hr
  subst heq
  cases r with
  | Err _ =>
      simp [core.result.Result.map_err,
        AspisX1.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
  | Ok _ =>
      have hcl : core.marker.CopyU8.cloneInst.clone value = ok value := rfl
      simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        alloc.vec.Vec.resize, alloc.vec.Vec.new, hcl, List.resize] at h
      subst h
      simp!

private theorem x1_heap_filled_u8_ok_rp
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hBufX1 : BufTryReserveOkX1)
    (n : Usize) (hn : n.val ≤ 14759) (value : U8) :
    ∃ out : alloc.vec.Vec U8,
      AspisX1.aspis_core.r0.heap.filled core.marker.CopyU8 n value = ok (.Ok out) ∧
      out.val = List.replicate n.val value := by
  unfold AspisX1.aspis_core.r0.heap.filled
  obtain ⟨v', hv'⟩ := hBufX1 (alloc.vec.Vec.new U8) n hn
  have heq := hResX1 alloc.alloc.Global (alloc.vec.Vec.new U8) n (.Ok ()) v' hv'
  subst heq
  rw [hv', bind_ok]
  have hcl : core.marker.CopyU8.cloneInst.clone value = ok value := rfl
  simp! [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.resize, alloc.vec.Vec.new, hcl, List.resize]

private theorem branch_ok_bind_rp {α ε γ : Type _} (v : α)
    (k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → Result γ) :
    Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok v : core.result.Result α ε)) k =
    k (core.ops.control_flow.ControlFlow.Continue v) := by
  change Aeneas.Std.bind (ok _) k = _; rw [bind_ok]

private theorem let_prod_branch_ok_rp {α β ε γ : Type _} (v : α) (t : β)
    (k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → β → Result γ) :
    (do
      let (r, s) := ((core.result.Result.Ok v : core.result.Result α ε), t)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      k cf s) = k (core.ops.control_flow.ControlFlow.Continue v) t := by
  change Aeneas.Std.bind (ok _) _ = _; rw [bind_ok]

private theorem let_prod2_rp {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) := (a, b); f x y) = f a b := rfl

private theorem let_prod3_rp {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

private theorem mapSlice_id_rp {α : Type _} (s : Slice α) : mapSlice id s = s :=
  Slice.ext _ _ (by simp [mapSlice_val])

private theorem eq_compact_LOGICAL_Y1_rp :
    ProverAspis.compact.LOGICAL_Y1 = AspisX1.aspis_r1_cost_probe.compact.LOGICAL_Y1 := by
  unfold ProverAspis.compact.LOGICAL_Y1 AspisX1.aspis_r1_cost_probe.compact.LOGICAL_Y1; rfl

private theorem eq_compact_row_rp (row : U8) :
    ProverAspis.compact.compact_row row = AspisX1.aspis_r1_cost_probe.compact.compact_row row := rfl

private theorem eq_r1_wire_row_shape_rp (row : U8) :
    ProverAspis.r1_wire.row_shape row = AspisX1.aspis_r1_cost_probe.r1_wire.row_shape row := by
  unfold ProverAspis.r1_wire.row_shape AspisX1.aspis_r1_cost_probe.r1_wire.row_shape
  have hP : ProverAspis.r1_wire.POINTS = AspisX1.aspis_r1_cost_probe.r1_wire.POINTS := by
    unfold ProverAspis.r1_wire.POINTS AspisX1.aspis_r1_cost_probe.r1_wire.POINTS; rfl
  have hL : ProverAspis.r1_wire.LANES = AspisX1.aspis_r1_cost_probe.r1_wire.LANES := by
    unfold ProverAspis.r1_wire.LANES AspisX1.aspis_r1_cost_probe.r1_wire.LANES; rfl
  have hC : ProverAspis.r1_wire.CLAIMS = AspisX1.aspis_r1_cost_probe.r1_wire.CLAIMS := by
    unfold ProverAspis.r1_wire.CLAIMS AspisX1.aspis_r1_cost_probe.r1_wire.CLAIMS; rw [hP, hL]
  rw [hC, hL]; rfl

private theorem eq_Variant_folds_rp (v : ProverAspis.transport.Variant) :
    ProverAspis.transport.Variant.folds v =
    AspisX1.aspis_r1_cost_probe.transport.Variant.folds (trVariant v) := by
  cases v <;> (
    unfold ProverAspis.transport.Variant.folds
      AspisX1.aspis_r1_cost_probe.transport.Variant.folds
      ProverAspis.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      AspisX1.aspis_r1_cost_probe.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
      trVariant
    simp only [bind_ok]
    try rfl
    try (rw [ite_eq_right (by decide), ite_eq_right (by decide)]))

private theorem usize_mul_29_32_rp : (29#usize : Usize) * (32#usize : Usize) = ok 928#usize := by
  have h29 : (29#usize : Usize).val = 29 := by simp
  have h32 : (32#usize : Usize).val = 32 := by simp
  have h928 : (928#usize : Usize).val = 928 := by simp
  change UScalar.mul 29#usize 32#usize = ok 928#usize
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  have hcb : UScalar.check_bounds UScalarTy.Usize ((29#usize : Usize).val * (32#usize : Usize).val) = true := by
    rw [h29, h32]
    rcases PlatformWord.numBits_eq with hnb | hnb <;>
      simp [UScalar.check_bounds, UScalar.cMax, UScalarTy.numBits, hnb]
  rw [dite_eq_left hcb]
  apply congrArg ok; apply UScalar.eq_of_val_eq
  rw [h928, UScalar.ofNatCore_val_eq, h29, h32]

private theorem pa_compact_LOGICAL_Y1_val_rp :
    ProverAspis.compact.LOGICAL_Y1 = ok 928#usize := by
  unfold ProverAspis.compact.LOGICAL_Y1; exact usize_mul_29_32_rp

private theorem pa_compact_LOGICAL_SEMANTIC_val_rp :
    ProverAspis.compact.LOGICAL_SEMANTIC = ok 13831#usize := by
  unfold ProverAspis.compact.LOGICAL_SEMANTIC ProverAspis.verifier.SEMANTIC_BYTES
  rw [usize_mul_29_32_rp, bind_ok]
  have h1 : (12903#usize : Usize).val = 12903 := by simp
  have h2 : (928#usize : Usize).val = 928 := by simp
  have h3 : (13831#usize : Usize).val = 13831 := by simp
  change UScalar.add 12903#usize 928#usize = ok 13831#usize
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hcb : UScalar.check_bounds UScalarTy.Usize ((12903#usize : Usize).val + (928#usize : Usize).val) = true := by
    rw [h1, h2]
    rcases PlatformWord.numBits_eq with hnb | hnb <;>
      simp [UScalar.check_bounds, UScalar.cMax, UScalarTy.numBits, hnb]
  rw [dite_eq_left hcb]
  apply congrArg ok; apply UScalar.eq_of_val_eq
  rw [h3, UScalar.ofNatCore_val_eq, h1, h2]

/-! ## 2. Closed Forward Stage 3 (`prepare_packed`, `hTerminal` Discharged) -/

/-- **Closed Forward Stage 3 (`prepare_packed`, `hTerminal` 100% Discharged)**:
If `ProverAspis.verifier.candidate.one_tx.prepare_packed` returns `ok (.Ok val, g1)` (with
`Hook.NONE`), then `AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed`
returns `ok (.Ok (trPrepared val), mapArray trWideExact g1)`, with `CanonPrepared val` and
`HasCanon.canon g1`, with ZERO `hTerminal` hypothesis. -/
theorem pa_prepare_packed_ok_implies_x1_closed {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hResPA : PATryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufX1 : BufTryReserveOkX1)
    (hBoxX1 : X1BoxClaims3Ok)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (val : ProverAspis.verifier.Prepared)
    (g1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (hpa : ProverAspis.verifier.candidate.one_tx.prepare_packed d1 pub proof h1
      ProverAspis.verifier.candidate.one_tx.Hook.NONE g = ok (.Ok val, g1)) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed d2 (trPublic pub) proof h2
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE (mapArray trWideExact g) =
      ok (.Ok (trPrepared val), mapArray trWideExact g1) ∧
    CanonPrepared val ∧ HasCanon.canon g1 := by
  unfold ProverAspis.verifier.candidate.one_tx.prepare_packed at hpa
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed
  rw [← eq_compact_LOGICAL_SEMANTIC, ← eq_compact_LOGICAL_Y1_rp]
  obtain ⟨i, hi, hpa⟩ := ok_of_bind_ok_l hpa; rw [hi, bind_ok]
  obtain ⟨i1, hi1, hpa⟩ := ok_of_bind_ok_l hpa; rw [hi1, bind_ok]
  simp only [Aeneas.Std.lift, bind_ok] at hpa ⊢
  have hi_eq : i = 13831#usize := ok_inj_l (hi.symm.trans pa_compact_LOGICAL_SEMANTIC_val_rp)
  have hi1_eq : i1 = 928#usize := ok_inj_l (hi1.symm.trans pa_compact_LOGICAL_Y1_val_rp)
  have hi2_val : (Std.Usize.wrapping_add i i1).val = 14759 := by
    rw [hi_eq, hi1_eq]
    unfold Std.Usize.wrapping_add
    have hsz := PlatformWord.usize_size_ge
    rw [UScalar.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simp; omega)]; simp
  obtain ⟨r, hr, hpa⟩ := ok_of_bind_ok_l hpa
  cases r with
  | Err _ =>
      simp [core.result.Result.map_err,
        ProverAspis.verifier.candidate.one_tx.prepare_packed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hpa
  | Ok buf_pa =>
      have hbuf_pa_val : buf_pa.val = List.replicate (Std.Usize.wrapping_add i i1).val 0#u8 :=
        pa_heap_filled_val hResPA core.marker.CopyU8 _ 0#u8 buf_pa rfl hr
      obtain ⟨buf_x1, hbuf_x1, hbuf_x1_val⟩ :=
        x1_heap_filled_u8_ok_rp hResX1 hBufX1 (Std.Usize.wrapping_add i i1)
          (by omega) 0#u8
      have hbuf_eq : buf_x1 = buf_pa := by
        cases buf_x1 with | mk s1 =>
        cases buf_pa with | mk s2 =>
        congr 1
        exact Slice.ext s1 s2 (by simpa [alloc.vec.Vec.val] using hbuf_x1_val.trans hbuf_pa_val.symm)
      subst hbuf_eq
      rw [hbuf_x1, bind_ok]
      simp only [core.result.Result.map_err, bind_ok] at hpa ⊢
      rw [branch_ok_bind_rp] at hpa ⊢
      change Aeneas.Std.bind (core.slice.Slice.split_at_mut (alloc.vec.Vec.deref_mut buf_x1).1 i) _ = _ at hpa
      change Aeneas.Std.bind (core.slice.Slice.split_at_mut (alloc.vec.Vec.deref_mut buf_x1).1 i) _ = _ ∧ _
      obtain ⟨⟨⟨semantic, y1⟩, split_back⟩, hsp, hpa⟩ := ok_of_bind_ok_l hpa
      rw [hsp, bind_ok]
      rw [let_prod2_rp, let_prod2_rp] at hpa ⊢
      rw [← eq_compact_OFF_Y1, ← eq_compact_OFF_SEMANTIC]
      obtain ⟨i3, hi3, hpa⟩ := ok_of_bind_ok_l hpa; rw [hi3, bind_ok]
      obtain ⟨s1, hs1, hpa⟩ := ok_of_bind_ok_l hpa; rw [hs1, bind_ok]
      obtain ⟨⟨r2, semantic1⟩, hr2, hpa⟩ := ok_of_bind_ok_l hpa
      cases r2 with
      | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            ProverAspis.verifier.Error.Insts.CoreConvertFromCodecError.from] at hpa
      | Ok u2 =>
          have hr2_x1 : AspisX1.aspis_r1_cost_probe.compact.expand_semantic s1 semantic =
              ok (.Ok u2, semantic1) := by
            have := (pa_expand_semantic_eq_x1 s1 semantic (.Ok u2, semantic1) hr2).1
            simpa [HasTr.tr, mapCoreResult, mapSlice_id_rp] using this
          rw [hr2_x1, bind_ok]
          rw [let_prod_branch_ok_rp] at hpa ⊢; dsimp only at hpa ⊢
          rw [← eq_compact_OFF_INACTIVE]
          obtain ⟨i4, hi4, hpa⟩ := ok_of_bind_ok_l hpa; rw [hi4, bind_ok]
          obtain ⟨s2, hs2, hpa⟩ := ok_of_bind_ok_l hpa; rw [hs2, bind_ok]
          obtain ⟨⟨r3, y11⟩, hr3, hpa⟩ := ok_of_bind_ok_l hpa
          cases r3 with
          | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                ProverAspis.verifier.Error.Insts.CoreConvertFromCodecError.from] at hpa
          | Ok u3 =>
              have hr3_x1 : AspisX1.aspis_r1_cost_probe.compact.expand_values s2 y1 =
                  ok (.Ok u3, y11) := by
                have := (pa_expand_values_eq_x1 s2 y1 (.Ok u3, y11) hr3).1
                simpa [HasTr.tr, mapCoreResult, mapSlice_id_rp] using this
              rw [hr3_x1, bind_ok]
              rw [let_prod_branch_ok_rp] at hpa ⊢; dsimp only at hpa ⊢
              obtain ⟨s4, hs4, hpa⟩ := ok_of_bind_ok_l hpa; rw [hs4, bind_ok]
              obtain ⟨s5, hs5, hpa⟩ := ok_of_bind_ok_l hpa; rw [hs5, bind_ok]
              obtain ⟨r4, hr4, hpa⟩ := ok_of_bind_ok_l hpa
              cases r4 with
              | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from] at hpa
              | Ok v =>
                  obtain ⟨hr4_x1, hv_c⟩ := pa_wide_view_lift proof s4 s5 (.Ok v) hr4
                  dsimp only [HasTr.tr, mapCoreResult] at hr4_x1
                  rw [hr4_x1, bind_ok]
                  rw [branch_ok_bind_rp] at hpa ⊢; dsimp only at hpa ⊢
                  obtain ⟨r5, hr5, hpa⟩ := ok_of_bind_ok_l hpa
                  cases r5 with
                  | Err _ =>
                      simp [core.result.Result.map_err,
                        ProverAspis.verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                        core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from] at hpa
                  | Ok sem =>
                      obtain ⟨hr5_x1, hsem_c, hsem_h⟩ :=
                        pa_r1_semantic_verify_unobserved_ok_implies_x1_closed hd hco htz
                          hResX1 hSmallX1 hBoxX1
                         
                          pub v.semantic sem hr5
                      dsimp only [trView] at hr5_x1 ⊢
                      rw [hr5_x1, bind_ok]
                      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
                        ProverAspis.verifier.candidate.one_tx.Hook.note,
                        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok] at hpa ⊢
                      exact pa_prepared_new_ok_implies_x1 hd sem hsem_c hsem_h v hv_c g val g1 hpa

/-! ## 3. Reverse Byte Unpacking (`expand_values`, `expand_semantic`, `wide_view`) -/

private theorem revLiftOkWith_try_branch_cases_rp
    {α β ε₁ ε₂ γ δ : Type _} {tr2 : γ → δ} {Q : γ → Prop}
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

private theorem revLiftOkWith_from_residual_rp {α β ε₁ ε₂ : Type _}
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

theorem pa_expand_values_rev (encoded out : Slice U8) :
    RevLiftOkWith
      (fun p : (core.result.Result Unit ProverAspis.compact.CodecError) × Slice U8 =>
        (mapCoreResult id trCodecError p.1, p.2))
      (fun _ => True)
      (ProverAspis.compact.expand_values encoded out)
      (AspisX1.aspis_r1_cost_probe.compact.expand_values encoded out) := by
  have hloop : ∀ iter s,
      ProverAspis.compact.expand_values_loop iter s =
      AspisX1.aspis_r1_cost_probe.compact.expand_values_loop iter s := by
    intro iter s
    unfold ProverAspis.compact.expand_values_loop AspisX1.aspis_r1_cost_probe.compact.expand_values_loop
    rfl
  unfold ProverAspis.compact.expand_values AspisX1.aspis_r1_cost_probe.compact.expand_values
  apply RevLiftOkWith.bind_eq; intro i1
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok rfl trivial
  · intro _; simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.ite
    · intro _; exact RevLiftOkWith.ok rfl trivial
    · intro _
      apply RevLiftOkWith.bind_eq; intro ce
      apply RevLiftOkWith.bind_eq; intro iter
      rw [← hloop]
      apply RevLiftOkWith.bind_eq; intro out1
      exact RevLiftOkWith.ok rfl trivial

theorem pa_expand_semantic_rev (encoded out : Slice U8) :
    RevLiftOkWith
      (fun p : (core.result.Result Unit ProverAspis.compact.CodecError) × Slice U8 =>
        (mapCoreResult id trCodecError p.1, p.2))
      (fun _ => True)
      (ProverAspis.compact.expand_semantic encoded out)
      (AspisX1.aspis_r1_cost_probe.compact.expand_semantic encoded out) := by
  have hbody : ∀ iter s src dst,
      RevLiftOkWith
        (mapCF2 id (fun p : (core.result.Result Unit ProverAspis.compact.CodecError) × Slice U8 =>
          (mapCoreResult id trCodecError p.1, p.2)))
        (predCF (fun _ => True) (fun _ => True))
        (ProverAspis.compact.expand_semantic_loop.body encoded iter s src dst)
        (AspisX1.aspis_r1_cost_probe.compact.expand_semantic_loop.body encoded iter s src dst) := by
    intro iter s src dst
    unfold ProverAspis.compact.expand_semantic_loop.body
      AspisX1.aspis_r1_cost_probe.compact.expand_semantic_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none =>
        rw [let_prod2_rp, let_prod2_rp]; dsimp only
        apply RevLiftOkWith.ite
        · intro _; exact RevLiftOkWith.ok rfl trivial
        · intro _
          apply RevLiftOkWith.ite
          · intro _; exact RevLiftOkWith.ok rfl trivial
          · intro _; exact RevLiftOkWith.ok rfl trivial
    | some row =>
        rw [let_prod2_rp, let_prod2_rp]; dsimp only
        rw [← eq_r1_wire_row_shape_rp]
        apply RevLiftOkWith.bind_eq; intro o1
        cases o1 with
        | none => exact RevLiftOkWith.ok rfl trivial
        | some p =>
            rcases p with ⟨tag, size⟩
            simp only [Aeneas.Std.lift, bind_ok]
            apply RevLiftOkWith.bind_eq; intro ⟨s0, back0⟩
            apply RevLiftOkWith.bind_eq; intro s1
            apply RevLiftOkWith.bind_eq; intro s2
            rw [← eq_compact_row_rp]
            apply RevLiftOkWith.bind_eq; intro b
            cases b with
            | false =>
                apply RevLiftOkWith.bind_eq; intro ⟨s3, back1⟩
                apply RevLiftOkWith.bind_eq; intro s4
                apply RevLiftOkWith.bind_eq; intro s5
                exact RevLiftOkWith.ok rfl trivial
            | true =>
                apply RevLiftOkWith.bind_eq; intro i2
                apply RevLiftOkWith.bind_eq; intro s3
                apply RevLiftOkWith.bind_eq; intro ⟨s4, back1⟩
                apply RevLiftOkWith.bind (pa_expand_values_rev s3 s4); intro ⟨r, s5⟩ _
                dsimp only
                apply revLiftOkWith_try_branch_cases_rp id trCodecError (fun _ => True) (by cases r <;> trivial)
                · intro residual
                  dsimp only
                  apply RevLiftOkWith.bind (revLiftOkWith_from_residual_rp id trCodecError (fun _ => True) residual)
                  intro r1 _
                  exact RevLiftOkWith.ok rfl trivial
                · intro _ _; dsimp only; exact RevLiftOkWith.ok rfl trivial
  have hloop : ∀ iter s src dst,
      RevLiftOkWith
        (fun p : (core.result.Result Unit ProverAspis.compact.CodecError) × Slice U8 =>
          (mapCoreResult id trCodecError p.1, p.2))
        (fun _ => True)
        (ProverAspis.compact.expand_semantic_loop iter encoded s src dst)
        (AspisX1.aspis_r1_cost_probe.compact.expand_semantic_loop iter encoded s src dst) := by
    intro iter s src dst
    unfold ProverAspis.compact.expand_semantic_loop AspisX1.aspis_r1_cost_probe.compact.expand_semantic_loop
    exact RevLiftOkWith.loop (trS := id)
      (trR := fun p : (core.result.Result Unit ProverAspis.compact.CodecError) × Slice U8 =>
        (mapCoreResult id trCodecError p.1, p.2))
      (PS := fun _ => True) (PR := fun _ => True)
      (fun st _ => by rcases st with ⟨it, sl, sr, ds⟩; exact hbody it sl sr ds) (iter, s, src, dst) trivial
  unfold ProverAspis.compact.expand_semantic AspisX1.aspis_r1_cost_probe.compact.expand_semantic
  rw [← eq_compact_COMPACT_SEMANTIC, ← eq_compact_LOGICAL_SEMANTIC]
  apply RevLiftOkWith.bind_eq; intro i1
  apply RevLiftOkWith.ite
  · intro _; exact RevLiftOkWith.ok rfl trivial
  · intro _
    apply RevLiftOkWith.bind_eq; intro i3
    apply RevLiftOkWith.ite
    · intro _; exact RevLiftOkWith.ok rfl trivial
    · intro _
      apply RevLiftOkWith.bind_eq; intro ⟨s, back⟩
      apply RevLiftOkWith.bind_eq; intro s1
      apply RevLiftOkWith.bind_eq; intro s2
      have hSR : ProverAspis.compact.SEMANTIC_ROWS = AspisX1.aspis_r1_cost_probe.compact.SEMANTIC_ROWS := by
        unfold ProverAspis.compact.SEMANTIC_ROWS AspisX1.aspis_r1_cost_probe.compact.SEMANTIC_ROWS; rfl
      rw [← hSR]
      exact hloop _ _ _ _

theorem pa_wide_view_rev (proof semantic y1 : Slice U8) :
    RevLiftOk (ProverAspis.verifier.candidate.wide_view proof semantic y1)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.wide_view proof semantic y1) := by
  unfold ProverAspis.verifier.candidate.wide_view
    AspisX1.aspis_r1_cost_probe.verifier.candidate.wide_view
  rw [← eq_compact_OFF_INACTIVE, ← eq_compact_OFF_ROUND0, ← eq_compact_OFF_FOLDED_ROOT,
      ← eq_compact_OFF_ROUND1, ← eq_compact_OFF_FINAL, ← eq_compact_OFF_OPENINGS]
  apply RevLiftOkWith.bind_eq; intro i
  apply RevLiftOkWith.bind_eq; intro i1
  apply RevLiftOkWith.bind_eq; intro s
  apply RevLiftOkWith.bind (wide_from_le_bytes_rev s); intro o ho
  cases o with
  | none => exact RevLiftOkWith.ok rfl trivial
  | some v =>
      apply RevLiftOkWith.bind_eq; intro i2
      apply RevLiftOkWith.bind_eq; intro s1
      apply RevLiftOkWith.bind_eq; intro i3
      apply RevLiftOkWith.bind_eq; intro s2
      apply RevLiftOkWith.bind_eq; intro r
      apply RevLiftOkWith.bind_eq; intro a
      apply RevLiftOkWith.bind_eq; intro i4
      apply RevLiftOkWith.bind_eq; intro s3
      apply RevLiftOkWith.bind_eq; intro i5
      apply RevLiftOkWith.bind_eq; intro s4
      have hnq : AspisX1.aspis_r1_cost_probe.verifier.candidate.NO_QUERY_BYTES =
          ProverAspis.verifier.candidate.NO_QUERY_BYTES := by
        unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.NO_QUERY_BYTES
          ProverAspis.verifier.candidate.NO_QUERY_BYTES; rfl
      exact RevLiftOkWith.ok (by simp [HasTr.tr, mapCoreResult, trView, trVariant, hnq]) ho

/-! ## 4. Reverse Sampler, Transcript, Queries, and Prepared Claim -/

private theorem pa_wide_canonical_qm31_canon_rp (q r : ProverAspis.aspis_core.field.QM31)
    (h : ProverAspis.aspis_core.field.wide_exact.canonical_qm31 q = ok r) :
    PVQM31.CanonQM31 r := by
  unfold ProverAspis.aspis_core.field.wide_exact.canonical_qm31
    ProverAspis.aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call at h
  have hmod : ∀ (x y : U32),
      (do let i ← x % ProverAspis.aspis_core.field.P; ok i) = ok y → PVQM31.CanonM31 y := by
    intro x y hm
    obtain ⟨i, hi, hret⟩ := ok_of_bind_ok_l hm
    have hiy := ok_inj_l hret; subst hiy
    have hP : ProverAspis.aspis_core.field.P.val = 2147483647 := by
      unfold ProverAspis.aspis_core.field.P; decide
    have hspec : i.val = x.val % ProverAspis.aspis_core.field.P.val := by
      change UScalar.rem x ProverAspis.aspis_core.field.P = ok i at hi
      unfold UScalar.rem at hi
      rw [ite_eq_left (by simp [hP])] at hi
      have hy := ok_inj_l hi; subst hy
      change (x.bv.umod ProverAspis.aspis_core.field.P.bv).toNat = x.bv.toNat % ProverAspis.aspis_core.field.P.bv.toNat
      exact BitVec.toNat_umod
    show i.val < 2147483647
    rw [hspec, hP]
    exact Nat.mod_lt _ (by omega)
  obtain ⟨m, hm, h⟩ := ok_of_bind_ok_l h
  obtain ⟨m1, hm1, h⟩ := ok_of_bind_ok_l h
  obtain ⟨m2, hm2, h⟩ := ok_of_bind_ok_l h
  obtain ⟨m3, hm3, h⟩ := ok_of_bind_ok_l h
  have hr := ok_inj_l h; subst hr
  exact ⟨⟨hmod _ _ hm, hmod _ _ hm1⟩, ⟨hmod _ _ hm2, hmod _ _ hm3⟩⟩

private theorem pa_wide_canonical_qm31_rev (q : ProverAspis.aspis_core.field.QM31) :
    RevLiftOk (ProverAspis.aspis_core.field.wide_exact.canonical_qm31 q)
      (AspisX1.aspis_core.field.wide_exact.canonical_qm31 (trQM31 q)) := by
  intro r_x1 hr_x1
  rw [pa_wide_canonical_qm31_eq_x1 q] at hr_x1
  obtain ⟨r_pa, hr_pa, htr⟩ := eq_ok_of_mapRes_ok hr_x1
  exact ⟨r_pa, hr_pa, htr, pa_wide_canonical_qm31_canon_rp q r_pa hr_pa⟩

private theorem pa_wide_new_rev (c0 c1 : ProverAspis.aspis_core.field.QM31) :
    RevLiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.new c0 c1)
      (AspisX1.aspis_core.field.wide_exact.WideExact.new (trQM31 c0) (trQM31 c1)) := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.new
    AspisX1.aspis_core.field.wide_exact.WideExact.new
  apply RevLiftOkWith.bind (pa_wide_canonical_qm31_rev c0); intro q0 hq0
  apply RevLiftOkWith.bind (pa_wide_canonical_qm31_rev c1); intro q1 hq1
  exact RevLiftOkWith.ok rfl ⟨hq0, hq1⟩

private theorem pa_low_base_p_digits_eq_x1_rp (block : Array U8 32#usize) :
    ProverAspis.sampler.low_base_p_digits block =
    AspisX1.aspis_r1_cost_probe.sampler.low_base_p_digits block := by
  have hloop0 : ∀ rank i,
      ProverAspis.sampler.low_base_p_digits_loop0 block rank i =
      AspisX1.aspis_r1_cost_probe.sampler.low_base_p_digits_loop0 block rank i := by
    intro rank i; rfl
  have hloop1 : ∀ rank digits i,
      ProverAspis.sampler.low_base_p_digits_loop1 rank digits i =
      AspisX1.aspis_r1_cost_probe.sampler.low_base_p_digits_loop1 rank digits i := by
    intro rank digits i
    unfold ProverAspis.sampler.low_base_p_digits_loop1
      AspisX1.aspis_r1_cost_probe.sampler.low_base_p_digits_loop1
    congr 1; funext ⟨r, d, j⟩
    unfold ProverAspis.sampler.low_base_p_digits_loop1.body
      AspisX1.aspis_r1_cost_probe.sampler.low_base_p_digits_loop1.body
    simp only [sampler_qm31_div_pass_eq]
  unfold ProverAspis.sampler.low_base_p_digits AspisX1.aspis_r1_cost_probe.sampler.low_base_p_digits
  simp only [hloop0, hloop1]

private theorem pa_add_small_base_p_eq_x1_rp (digits : Array U32 8#usize) (addend : U32) :
    ProverAspis.sampler.add_small_base_p digits addend =
    AspisX1.aspis_r1_cost_probe.sampler.add_small_base_p digits addend := by
  have hloop : ∀ d a i,
      ProverAspis.sampler.add_small_base_p_loop d a i =
      AspisX1.aspis_r1_cost_probe.sampler.add_small_base_p_loop d a i := by
    intro d a i
    unfold ProverAspis.sampler.add_small_base_p_loop
      AspisX1.aspis_r1_cost_probe.sampler.add_small_base_p_loop
    congr 1; funext ⟨d1, a1, i1⟩
    unfold ProverAspis.sampler.add_small_base_p_loop.body
      AspisX1.aspis_r1_cost_probe.sampler.add_small_base_p_loop.body
    rw [← pa_P_eq_x1]
  unfold ProverAspis.sampler.add_small_base_p AspisX1.aspis_r1_cost_probe.sampler.add_small_base_p
  rw [hloop]

theorem pa_sampler_decode8_rev (digits : Array U32 8#usize) :
    RevLiftOk (ProverAspis.sampler.decode8 digits)
      (AspisX1.aspis_r1_cost_probe.sampler.decode8 digits) := by
  unfold ProverAspis.sampler.decode8 AspisX1.aspis_r1_cost_probe.sampler.decode8
  apply RevLiftOkWith.bind_eq; intro i
  apply RevLiftOkWith.bind_eq; intro i1
  unfold ProverAspis.aspis_core.field.CM31.new AspisX1.aspis_core.field.CM31.new
  simp only [bind_ok]
  apply RevLiftOkWith.bind_eq; intro i2
  apply RevLiftOkWith.bind_eq; intro i3
  apply RevLiftOkWith.bind_eq; intro i4
  apply RevLiftOkWith.bind_eq; intro i5
  apply RevLiftOkWith.bind_eq; intro i6
  apply RevLiftOkWith.bind_eq; intro i7
  exact pa_wide_new_rev
    { c0 := { a := i, b := i1 }, c1 := { a := i2, b := i3 } }
    { c0 := { a := i4, b := i5 }, c1 := { a := i6, b := i7 } }

theorem pa_gamma_sample_rev (block : Array U8 32#usize) :
    RevLiftOk (ProverAspis.sampler.gamma_sample block)
      (AspisX1.aspis_r1_cost_probe.sampler.gamma_sample block) := by
  unfold ProverAspis.sampler.gamma_sample AspisX1.aspis_r1_cost_probe.sampler.gamma_sample
  simp only [← pa_low_base_p_digits_eq_x1_rp, ← pa_add_small_base_p_eq_x1_rp]
  apply RevLiftOkWith.bind_eq; intro ⟨digits, quotient⟩
  simp only [Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.bind_eq; intro ⟨wrapped, digits1⟩
  apply RevLiftOkWith.bind_eq; intro digits2
  exact pa_sampler_decode8_rev digits2

theorem pa_ordinary_sample_rev (block : Array U8 32#usize) :
    RevLiftOk (ProverAspis.sampler.ordinary_sample block)
      (AspisX1.aspis_r1_cost_probe.sampler.ordinary_sample block) := by
  unfold ProverAspis.sampler.ordinary_sample AspisX1.aspis_r1_cost_probe.sampler.ordinary_sample
  rw [← pa_low_base_p_digits_eq_x1_rp]
  apply RevLiftOkWith.bind_eq; intro ⟨digits, _⟩
  exact pa_sampler_decode8_rev digits

theorem pa_transcript_new_rev {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (sem_state : Array U8 32#usize) (v : ProverAspis.transport.Variant) :
    RevLiftOkWith (trTranscript h2) (fun t => t.hash = h1)
      (ProverAspis.transcript.Transcript.new d1 h1 sem_state v)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.new d2 h2 sem_state (trVariant v)) := by
  unfold ProverAspis.transcript.Transcript.new AspisX1.aspis_r1_cost_probe.transcript.Transcript.new
  simp only [Aeneas.Std.lift, bind_ok, ← eq_Variant_tag]
  apply RevLiftOkWith.bind_eq; intro i
  rw [← hd.digest_eq]
  apply RevLiftOkWith.bind_eq; intro a
  exact RevLiftOkWith.ok rfl rfl

theorem pa_transcript_scalar_rev {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8) (nonzero : Bool) :
    RevLiftOkWith (fun p => (trWideExact p.1, trTranscript h2 p.2))
      (fun p => CanonWide p.1 ∧ p.2.hash = h1)
      (ProverAspis.transcript.Transcript.scalar d1 t row payload nonzero)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar d2 (trTranscript h2 t) row payload nonzero) := by
  unfold ProverAspis.transcript.Transcript.scalar AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar
  apply RevLiftOkWith.bind (transcript_block_rev d1 d2 h1 h2 hd t ht row payload)
  intro ⟨blk, t1⟩ ht1
  have hsample : RevLiftOk
      (if nonzero = true then ProverAspis.sampler.gamma_sample blk else ProverAspis.sampler.ordinary_sample blk)
      (if nonzero = true then AspisX1.aspis_r1_cost_probe.sampler.gamma_sample blk else AspisX1.aspis_r1_cost_probe.sampler.ordinary_sample blk) := by
    cases nonzero
    · exact pa_ordinary_sample_rev blk
    · exact pa_gamma_sample_rev blk
  apply RevLiftOkWith.bind hsample
  intro out hout
  simp only [Aeneas.Std.lift, bind_ok, ProverAspis.trace.value, AspisX1.aspis_r1_cost_probe.trace.value]
  exact RevLiftOkWith.ok rfl ⟨hout, ht1⟩

private theorem pa_block_rank_rev (block : Array U8 32#usize) :
    RevLiftOk (ProverAspis.aspis_core.r0_transcript.block_rank block)
      (AspisX1.aspis_core.r0_transcript.block_rank block) := by
  unfold ProverAspis.aspis_core.r0_transcript.block_rank
    AspisX1.aspis_core.r0_transcript.block_rank
  have htr : ∀ (a : Array U8 32#usize), HasTr.tr a = a := fun a => by
    change mapArray id a = a; apply array_eq_of_val_eq_l; simp [mapArray_val]
  have hcall : ∀ (g : Array U8 32#usize) (i : Usize), HasCanon.canon g →
      RevLiftOk
        (ProverAspis.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut g i)
        (AspisX1.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut (HasTr.tr g) i) := by
    intro g i _
    unfold ProverAspis.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      AspisX1.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
    rw [htr g]
    intro p hp
    refine ⟨p, hp, ?_, trivial, fun _ _ => trivial⟩
    exact Prod.ext rfl (htr p.2)
  have hfn := RevLiftOk.array_from_fn 8#usize
    ProverAspis.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    AspisX1.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    hcall block (fun _ _ => trivial)
  rw [htr block] at hfn
  exact hfn

private theorem x1_block_rank_ok_eq (block : Array U8 32#usize) (a : Array U32 8#usize)
    (h : AspisX1.aspis_core.r0_transcript.block_rank block = ok a) :
    ProverAspis.aspis_core.r0_transcript.block_rank block = ok a := by
  obtain ⟨a_pa, ha_pa, htr_eq, _⟩ := pa_block_rank_rev block a h
  have htr : HasTr.tr a_pa = a_pa := by
    change mapArray id a_pa = a_pa; apply array_eq_of_val_eq_l; simp [mapArray_val]
  rw [htr] at htr_eq; subst htr_eq; exact ha_pa

private theorem x1_query_words_ok_eq
    (block : Array U8 32#usize) (w : Array U32 8#usize)
    (h : AspisX1.aspis_core.r0_transcript.query_words block = ok w) :
    ProverAspis.aspis_core.r0_transcript.query_words block = ok w := by
  unfold AspisX1.aspis_core.r0_transcript.query_words at h
  unfold ProverAspis.aspis_core.r0_transcript.query_words
  obtain ⟨a, ha, hmap⟩ := ok_of_bind_ok_l h
  rw [x1_block_rank_ok_eq block a ha, bind_ok]
  have hqb : ProverAspis.aspis_core.r0_transcript.QUERY_BOUND =
      AspisX1.aspis_core.r0_transcript.QUERY_BOUND := by
    unfold ProverAspis.aspis_core.r0_transcript.QUERY_BOUND
      AspisX1.aspis_core.r0_transcript.QUERY_BOUND; rfl
  have hcl : ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut =
      AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut := by
    funext c u
    unfold ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
    rw [hqb]
  have hfn : core.array.from_fn 8#usize
      ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 a =
      core.array.from_fn 8#usize
      AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 a := by
    unfold core.array.from_fn
    dsimp only [ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
      AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32]
    rw [hcl]
  rw [hfn]; exact hmap

private theorem pa_query_scan_scan_rev
    (self : ProverAspis.aspis_core.r0_transcript.QueryScan) (block : Array U8 32#usize) :
    RevLiftOk (ProverAspis.aspis_core.r0_transcript.QueryScan.scan self block)
      (AspisX1.aspis_core.r0_transcript.QueryScan.scan (trQueryScan self) block) := by
  have hqc : ProverAspis.aspis_core.r0_transcript.QUERY_COUNT =
      AspisX1.aspis_core.r0_transcript.QUERY_COUNT := by
    unfold ProverAspis.aspis_core.r0_transcript.QUERY_COUNT
      AspisX1.aspis_core.r0_transcript.QUERY_COUNT; rfl
  have hqmd : ProverAspis.aspis_core.r0_transcript.QUERY_MAX_DRAWS =
      AspisX1.aspis_core.r0_transcript.QUERY_MAX_DRAWS := by
    unfold ProverAspis.aspis_core.r0_transcript.QUERY_MAX_DRAWS
      AspisX1.aspis_core.r0_transcript.QUERY_MAX_DRAWS; rfl
  unfold ProverAspis.aspis_core.r0_transcript.QueryScan.scan
    AspisX1.aspis_core.r0_transcript.QueryScan.scan
  intro res_x1 hres_x1
  obtain ⟨words, hw, hloop⟩ := ok_of_bind_ok_l hres_x1
  rw [x1_query_words_ok_eq block words hw, bind_ok]
  have hlp : RevLiftOk
      (ProverAspis.aspis_core.r0_transcript.QueryScan.scan_loop self words 0#usize)
      (AspisX1.aspis_core.r0_transcript.QueryScan.scan_loop (trQueryScan self) words 0#usize) := by
    unfold ProverAspis.aspis_core.r0_transcript.QueryScan.scan_loop
      AspisX1.aspis_core.r0_transcript.QueryScan.scan_loop
    refine RevLiftOk.loop ?_ (self, 0#usize) ⟨trivial, trivial⟩
    intro ⟨s, i⟩ _
    unfold ProverAspis.aspis_core.r0_transcript.QueryScan.scan_loop.body
      AspisX1.aspis_core.r0_transcript.QueryScan.scan_loop.body
    dsimp only [HasTr.tr, trQueryScan]
    rw [hqc, hqmd]
    apply RevLiftOkWith.ite
    · intro _
      apply RevLiftOkWith.bind_eq; intro cand
      apply RevLiftOkWith.ite
      · intro _; exact RevLiftOkWith.ok (a := done (true, s)) rfl ⟨trivial, trivial⟩
      · intro _
        apply RevLiftOkWith.ite
        · intro _; exact RevLiftOkWith.ok (a := done (true, s)) rfl ⟨trivial, trivial⟩
        · intro _
          simp only [Aeneas.Std.lift, bind_ok]
          apply RevLiftOkWith.bind_eq; intro sl
          apply RevLiftOkWith.bind_eq; intro b
          apply RevLiftOkWith.bind_eq; intro ⟨a, i2⟩
          exact RevLiftOkWith.ok
            (a := cont (({ accepted := a, accepted_len := i2,
                           draws := Std.Usize.wrapping_add s.draws 1#usize } :
                          ProverAspis.aspis_core.r0_transcript.QueryScan),
                        Std.Usize.wrapping_add i 1#usize))
            rfl ⟨trivial, trivial⟩
    · intro _; exact RevLiftOkWith.ok (a := done (false, s)) rfl ⟨trivial, trivial⟩
  exact hlp res_x1 hloop

private theorem x1_queries_from_pairs_ok_eq
    (blocks advances : Array (Array U8 32#usize) 8#usize)
    (q : Array U32 22#usize) (st : Array U8 32#usize)
    (h : AspisX1.aspis_core.r0_transcript.queries_from_pairs blocks advances = ok (.Ok (q, st))) :
    ProverAspis.aspis_core.r0_transcript.queries_from_pairs blocks advances = ok (.Ok (q, st)) := by
  have hqc : ProverAspis.aspis_core.r0_transcript.QUERY_COUNT =
      AspisX1.aspis_core.r0_transcript.QUERY_COUNT := by
    unfold ProverAspis.aspis_core.r0_transcript.QUERY_COUNT
      AspisX1.aspis_core.r0_transcript.QUERY_COUNT; rfl
  unfold AspisX1.aspis_core.r0_transcript.queries_from_pairs at h
  unfold ProverAspis.aspis_core.r0_transcript.queries_from_pairs
  obtain ⟨scan0_x1, hscan0_x1, h⟩ := ok_of_bind_ok_l h
  obtain ⟨scan0, hscan0_pa, hscan0_tr⟩ :
      ∃ scan0, ProverAspis.aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default = ok scan0 ∧
        trQueryScan scan0 = scan0_x1 := by
    unfold AspisX1.aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default at hscan0_x1
    unfold ProverAspis.aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default
    obtain ⟨a, ha, hret⟩ := ok_of_bind_ok_l hscan0_x1
    rw [ha, bind_ok]
    have hs := ok_inj_l hret; subst hs
    exact ⟨_, rfl, rfl⟩
  subst hscan0_tr
  rw [hscan0_pa, bind_ok]
  obtain ⟨st0, hst0, h⟩ := ok_of_bind_ok_l h
  rw [hst0, bind_ok]
  obtain ⟨⟨scan1_x1, st1⟩, hloop_x1, h⟩ := ok_of_bind_ok_l h
  have hloop_rev : RevLiftOk
      (ProverAspis.aspis_core.r0_transcript.queries_from_pairs_loop
        { start := 0#usize, «end» := 8#usize } blocks advances scan0 st0)
      (AspisX1.aspis_core.r0_transcript.queries_from_pairs_loop
        { start := 0#usize, «end» := 8#usize } blocks advances (trQueryScan scan0) st0) := by
    unfold ProverAspis.aspis_core.r0_transcript.queries_from_pairs_loop
      AspisX1.aspis_core.r0_transcript.queries_from_pairs_loop
    refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 8#usize } : core.ops.range.Range Usize), scan0) ⟨trivial, trivial⟩
    intro ⟨iter, sc⟩ _
    unfold ProverAspis.aspis_core.r0_transcript.queries_from_pairs_loop.body
      AspisX1.aspis_core.r0_transcript.queries_from_pairs_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none =>
        have hst_id : mapArray id st0 = st0 := by apply array_eq_of_val_eq_l; simp [mapArray_val]
        exact RevLiftOkWith.ok (a := done (sc, st0))
          (by change done (trQueryScan sc, mapArray id st0) = done (trQueryScan sc, st0); rw [hst_id])
          ⟨trivial, fun _ _ => trivial⟩
    | some k =>
        apply RevLiftOkWith.bind_eq; intro blk
        apply RevLiftOkWith.bind (pa_query_scan_scan_rev sc blk)
        intro ⟨b, sc1⟩ _
        apply RevLiftOkWith.ite
        · intro _
          apply RevLiftOkWith.bind_eq; intro st'
          have hst_id : mapArray id st' = st' := by apply array_eq_of_val_eq_l; simp [mapArray_val]
          exact RevLiftOkWith.ok (a := done (sc1, st'))
            (by change done (trQueryScan sc1, mapArray id st') = done (trQueryScan sc1, st'); rw [hst_id])
            ⟨trivial, fun _ _ => trivial⟩
        · intro _
          exact RevLiftOkWith.ok (a := cont (iter1, sc1)) rfl ⟨trivial, trivial⟩
  obtain ⟨⟨scan1, st1_pa⟩, hloop_pa, hloop_tr, _⟩ := hloop_rev (scan1_x1, st1) hloop_x1
  have hst1_id : mapArray id st1_pa = st1_pa := by apply array_eq_of_val_eq_l; simp [mapArray_val]
  have hscan1_eq : trQueryScan scan1 = scan1_x1 := congrArg Prod.fst hloop_tr
  have hst1_eq : st1_pa = st1 := by
    have hs := congrArg Prod.snd hloop_tr
    simpa [HasTr.tr, hst1_id] using hs
  subst hscan1_eq; subst hst1_eq
  rw [hloop_pa, bind_ok, let_prod2_rp]
  obtain ⟨r, hr, h⟩ := ok_of_bind_ok_l h
  cases r with
  | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
  | Ok q' =>
      have hr_pa : ProverAspis.aspis_core.r0_transcript.QueryScan.finish scan1 = ok (.Ok q') := by
        unfold AspisX1.aspis_core.r0_transcript.QueryScan.finish trQueryScan at hr
        unfold ProverAspis.aspis_core.r0_transcript.QueryScan.finish
        dsimp only at hr
        rw [← hqc] at hr
        split at hr
        · rename_i hc
          rw [ite_eq_left hc]
          have hqeq : scan1.accepted = q' := by have := ok_inj_l hr; injection this
          rw [hqeq]
        · simp at hr
      rw [hr_pa, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h ⊢
      have hp : (q', st1_pa) = (q, st) := by have := ok_inj_l h; injection this
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      rfl

private theorem x1_wide_from_m31_ok_eq (u : U32)
    (w_x1 : AspisX1.aspis_core.field.wide_exact.WideExact)
    (h : AspisX1.aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u = ok w_x1) :
    ∃ w_pa, ProverAspis.aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u = ok w_pa ∧
      trWideExact w_pa = w_x1 := by
  unfold AspisX1.aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
    AspisX1.aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    AspisX1.aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    AspisX1.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    AspisX1.aspis_core.field.QM31.from_cm31 AspisX1.aspis_core.field.CM31.from_m31 at h
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
    ProverAspis.aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    ProverAspis.aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    ProverAspis.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    ProverAspis.aspis_core.field.QM31.from_cm31 ProverAspis.aspis_core.field.CM31.from_m31
  rw [← pa_P_eq_x1] at h
  obtain ⟨q, hq, hw⟩ := ok_of_bind_ok_l h
  obtain ⟨c, hc, hq⟩ := ok_of_bind_ok_l hq
  obtain ⟨m, hm, hc⟩ := ok_of_bind_ok_l hc
  obtain ⟨i, hi, hm⟩ := ok_of_bind_ok_l hm
  have him := ok_inj_l hm; subst him
  have hcc := ok_inj_l hc; subst hcc
  have hqq := ok_inj_l hq; subst hqq
  rw [hi, bind_ok, bind_ok, bind_ok, bind_ok]
  have htr : trQM31 { c0 := { a := i, b := ProverAspis.aspis_core.field.M31.ZERO },
                      c1 := ProverAspis.aspis_core.field.CM31.ZERO } =
      { c0 := { a := i, b := AspisX1.aspis_core.field.M31.ZERO },
        c1 := AspisX1.aspis_core.field.CM31.ZERO } := by
    unfold trQM31 trCM31 ProverAspis.aspis_core.field.CM31.ZERO AspisX1.aspis_core.field.CM31.ZERO
      ProverAspis.aspis_core.field.M31.ZERO AspisX1.aspis_core.field.M31.ZERO; rfl
  rw [← htr, pa_wide_from_qm31_eq_x1] at hw
  exact eq_ok_of_mapRes_ok hw

theorem x1_transcript_queries_ok_implies_pa {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8)
    (q : Array U32 22#usize) (t_out_x1 : AspisX1.aspis_r1_cost_probe.transcript.Transcript H2)
    (hx1 : AspisX1.aspis_r1_cost_probe.transcript.Transcript.queries d2 (trTranscript h2 t) row payload =
      ok (.Ok q, t_out_x1)) :
    ∃ t_out_pa : ProverAspis.transcript.Transcript H1,
      ProverAspis.transcript.Transcript.queries d1 t row payload = ok (.Ok q, t_out_pa) ∧
      trTranscript h2 t_out_pa = t_out_x1 ∧
      t_out_pa.hash = h1 := by
  unfold AspisX1.aspis_r1_cost_probe.transcript.Transcript.queries at hx1
  unfold ProverAspis.transcript.Transcript.queries
  obtain ⟨t1_x1, ht1_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨t1_pa, ht1_pa, ht1_tr, ht1_h⟩ := transcript_absorb_rev d1 d2 h1 h2 hd t ht row payload t1_x1 ht1_x1
  subst ht1_tr
  rw [ht1_pa, bind_ok]
  dsimp only [trTranscript] at hx1 ⊢
  rw [ht1_h]
  simp only [Aeneas.Std.lift, bind_ok, ← hd.digest_eq] at hx1 ⊢
  iterate 39 first
    | (obtain ⟨⟨_, _⟩, hx, hx1⟩ := ok_of_bind_ok_l hx1; simp only [hx, bind_ok] at ⊢; rw [let_prod2_rp] at hx1 ⊢)
    | (obtain ⟨_, hx, hx1⟩ := ok_of_bind_ok_l hx1; simp only [hx, bind_ok] at ⊢)
  obtain ⟨r, hr, hx1⟩ := ok_of_bind_ok_l hx1
  cases r with
  | Err _ =>
      simp [core.result.Result.map_err,
        AspisX1.aspis_r1_cost_probe.transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hx1
  | Ok val =>
      rcases val with ⟨q', state7⟩
      rw [x1_queries_from_pairs_ok_eq _ _ q' state7 hr, bind_ok]
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        ProverAspis.trace.value, AspisX1.aspis_r1_cost_probe.trace.value, bind_ok] at hx1 ⊢
      rw [let_prod2_rp] at hx1 ⊢
      iterate 22 (
        obtain ⟨u, hu, hx1⟩ := ok_of_bind_ok_l hx1; rw [hu, bind_ok];
        obtain ⟨we_x1, hwe_x1, hx1⟩ := ok_of_bind_ok_l hx1;
        obtain ⟨we_pa, hwe_pa, _⟩ := x1_wide_from_m31_ok_eq u we_x1 hwe_x1;
        rw [hwe_pa, bind_ok])
      have heq := ok_inj_l hx1
      have hq : q' = q := by injection heq with h1 _; injection h1
      have hto : ({ state := state7, hash := h2 } : AspisX1.aspis_r1_cost_probe.transcript.Transcript H2) = t_out_x1 := by
        injection heq
      subst hq; subst hto
      exact ⟨{ state := state7, hash := h1 }, rfl, rfl, rfl⟩

theorem pa_weights_field_rev (bytes : Slice U8) (i : Usize) :
    RevLiftOk (ProverAspis.weights.field bytes i)
      (AspisX1.aspis_r1_cost_probe.weights.field bytes i) := by
  unfold ProverAspis.weights.field AspisX1.aspis_r1_cost_probe.weights.field
  simp only [Aeneas.Std.lift, bind_ok]
  apply RevLiftOkWith.bind_eq; intro s
  apply RevLiftOkWith.bind (wide_from_le_bytes_rev s)
  intro o ho
  cases o with
  | none =>
      intro w hw
      dsimp only [HasTr.tr, Option.map] at hw
      unfold core.option.Option.unwrap at hw
      exact absurd hw (fail_ne_ok_l _ _)
  | some w0 =>
      intro w hw
      simp only [core.option.Option.unwrap, HasTr.tr, Option.map] at hw ⊢
      have heq := ok_inj_l hw; subst heq
      exact ⟨w0, rfl, rfl, ho⟩

theorem pa_second_alpha_rev {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (v : ProverAspis.verifier.View) :
    RevLiftOkWith (fun p => (trWideExact p.1, trTranscript h2 p.2))
      (fun p => CanonWide p.1 ∧ p.2.hash = h1)
      (ProverAspis.verifier.second_alpha d1 t v)
      (AspisX1.aspis_r1_cost_probe.verifier.second_alpha d2 (trTranscript h2 t) (trView v)) := by
  unfold ProverAspis.verifier.second_alpha AspisX1.aspis_r1_cost_probe.verifier.second_alpha
  dsimp only [trView]
  rw [← eq_Variant_folds_rp]
  apply RevLiftOkWith.bind_eq; intro i
  apply RevLiftOkWith.ite
  · intro _
    simp only [Aeneas.Std.lift, bind_ok]
    apply RevLiftOkWith.bind_eq; intro a
    apply RevLiftOkWith.bind_eq; intro b1
    apply RevLiftOkWith.bind_eq; intro b2
    exact pa_transcript_scalar_rev hd t ht 30#u8 (alloc.vec.Vec.deref b2) false
  · intro _
    exact RevLiftOkWith.ok (Prod.ext trWideExact_zero_w rfl) ⟨canon_wide_zero, ht⟩

private theorem x1_array_index_mapArray {α β : Type _} {N : Usize}
    (f : α → β) (a : Array α N) (i : Usize) (y : β)
    (h : Array.index_usize (mapArray f a) i = ok y) :
    ∃ x, Array.index_usize a i = ok x ∧ f x = y := by
  unfold Array.index_usize at h ⊢
  cases hget : a.val[i.val]? with
  | none =>
      have h2 : (mapArray f a)[i]? = none := by
        change (mapArray f a).val[i.val]? = none
        rw [mapArray_val, List.getElem?_map, hget]; rfl
      rw [h2] at h; exact absurd h (fail_ne_ok_l _ _)
  | some x =>
      have h2 : (mapArray f a)[i]? = some (f x) := by
        change (mapArray f a).val[i.val]? = some (f x)
        rw [mapArray_val, List.getElem?_map, hget]; rfl
      rw [h2] at h
      exact ⟨x, rfl, ok_inj_l h⟩

private theorem pa_prepared_claim_dot_rev {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h2 : H2}
    (sem : ProverAspis.r1_semantic.Verified H1)
    (y1 : Slice U8)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (point : Usize) :
    RevLiftOkWith
      (mapCoreResult trWideExact trError)
      (fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
      (ProverAspis.verifier.prepared_claim_dot d1 sem y1 g point)
      (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot d2 (trVerified h2 sem) y1
        (mapArray trWideExact g) point) := by
  unfold ProverAspis.verifier.prepared_claim_dot
    AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot
  apply RevLiftOkWith.bind pa_eby_new_rev
  intro dot0 _
  have hloop : ∀ (iter : core.ops.range.Range Usize) (s : ProverAspis.r1_semantic.Verified H1)
      (dot : ProverAspis.fast_pairing.EbyKDot),
      RevLiftOkWith
        (mapCoreResult trWideExact trError)
        (fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
        (ProverAspis.verifier.prepared_claim_dot_loop d1 iter s y1 g point dot)
        (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot_loop d2 iter (trVerified h2 s) y1
          (mapArray trWideExact g) point (trEbyKDot dot)) := by
    intro iter s dot
    unfold ProverAspis.verifier.prepared_claim_dot_loop
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot_loop
    refine RevLiftOkWith.loop
      (trS := fun p : core.ops.range.Range Usize × ProverAspis.r1_semantic.Verified H1 × ProverAspis.fast_pairing.EbyKDot =>
        (p.1, trVerified h2 p.2.1, trEbyKDot p.2.2))
      (PS := fun _ => True)
      (trR := mapCoreResult trWideExact trError)
      (PR := fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
      ?_ (iter, s, dot) trivial
    intro ⟨it, sv, dt⟩ _
    unfold ProverAspis.verifier.prepared_claim_dot_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
    cases o with
    | none =>
        apply RevLiftOkWith.bind (pa_eby_finish_rev dt)
        intro we hwe
        exact RevLiftOkWith.ok rfl hwe
    | some l =>
        have hsc : RevLiftOkWith
            (fun p : ProverAspis.r1_semantic.Verified H1 × core.ops.range.Range Usize × ProverAspis.aspis_core.field.QM31 =>
              (trVerified h2 p.1, p.2.1, trQM31 p.2.2))
            (fun _ => True)
            (if 0#usize <= point then
              if point <= 2#usize then do
                let a ← Array.index_usize sv.claims point
                let scalar1 ← Array.index_usize a l
                ok (sv, it1, scalar1)
              else do
                let (v, q) ← match point.val with
                  | 3 => do let scalar1 ← Array.index_usize sv.extra l; ok (sv, scalar1)
                  | 4 => do let scalar1 ← Array.index_usize sv.before_z1 l; ok (sv, scalar1)
                  | _ => do
                    let we ← ProverAspis.weights.field y1 l
                    let scalar1 ← ProverAspis.aspis_core.field.wide_exact.WideExact.impl.c0 we
                    ok (sv, scalar1)
                ok (v, it1, q)
            else do
              let (v, q) ← match point.val with
                | 3 => do let scalar1 ← Array.index_usize sv.extra l; ok (sv, scalar1)
                | 4 => do let scalar1 ← Array.index_usize sv.before_z1 l; ok (sv, scalar1)
                | _ => do
                  let we ← ProverAspis.weights.field y1 l
                  let scalar1 ← ProverAspis.aspis_core.field.wide_exact.WideExact.impl.c0 we
                  ok (sv, scalar1)
              ok (v, it1, q))
            (if 0#usize <= point then
              if point <= 2#usize then do
                let a ← Array.index_usize (trVerified h2 sv).claims point
                let scalar1 ← Array.index_usize a l
                ok (trVerified h2 sv, it1, scalar1)
              else do
                let (v, q) ← match point.val with
                  | 3 => do let scalar1 ← Array.index_usize (trVerified h2 sv).extra l; ok (trVerified h2 sv, scalar1)
                  | 4 => do let scalar1 ← Array.index_usize (trVerified h2 sv).before_z1 l; ok (trVerified h2 sv, scalar1)
                  | _ => do
                    let we ← AspisX1.aspis_r1_cost_probe.weights.field y1 l
                    let scalar1 ← AspisX1.aspis_core.field.wide_exact.WideExact.impl.c0 we
                    ok (trVerified h2 sv, scalar1)
                ok (v, it1, q)
            else do
              let (v, q) ← match point.val with
                | 3 => do let scalar1 ← Array.index_usize (trVerified h2 sv).extra l; ok (trVerified h2 sv, scalar1)
                | 4 => do let scalar1 ← Array.index_usize (trVerified h2 sv).before_z1 l; ok (trVerified h2 sv, scalar1)
                | _ => do
                  let we ← AspisX1.aspis_r1_cost_probe.weights.field y1 l
                  let scalar1 ← AspisX1.aspis_core.field.wide_exact.WideExact.impl.c0 we
                  ok (trVerified h2 sv, scalar1)
              ok (v, it1, q)) := by
          have hmatch : RevLiftOkWith
              (fun p : ProverAspis.r1_semantic.Verified H1 × ProverAspis.aspis_core.field.QM31 =>
                (trVerified h2 p.1, trQM31 p.2))
              (fun _ => True)
              (match point.val with
                | 3 => do let scalar1 ← Array.index_usize sv.extra l; ok (sv, scalar1)
                | 4 => do let scalar1 ← Array.index_usize sv.before_z1 l; ok (sv, scalar1)
                | _ => do
                  let we ← ProverAspis.weights.field y1 l
                  let scalar1 ← ProverAspis.aspis_core.field.wide_exact.WideExact.impl.c0 we
                  ok (sv, scalar1))
              (match point.val with
                | 3 => do let scalar1 ← Array.index_usize (trVerified h2 sv).extra l; ok (trVerified h2 sv, scalar1)
                | 4 => do let scalar1 ← Array.index_usize (trVerified h2 sv).before_z1 l; ok (trVerified h2 sv, scalar1)
                | _ => do
                  let we ← AspisX1.aspis_r1_cost_probe.weights.field y1 l
                  let scalar1 ← AspisX1.aspis_core.field.wide_exact.WideExact.impl.c0 we
                  ok (trVerified h2 sv, scalar1)) := by
            dsimp only [trVerified]
            match point.val with
            | 3 =>
                intro p hp
                obtain ⟨qx, hqx, hret⟩ := ok_of_bind_ok_l hp
                obtain ⟨q, hq, hqtr⟩ := x1_array_index_mapArray trQM31 sv.extra l qx hqx
                subst hqtr; rw [hq, bind_ok]
                have heq := ok_inj_l hret; subst heq; exact ⟨(sv, q), rfl, rfl, trivial⟩
            | 4 =>
                intro p hp
                obtain ⟨qx, hqx, hret⟩ := ok_of_bind_ok_l hp
                obtain ⟨q, hq, hqtr⟩ := x1_array_index_mapArray trQM31 sv.before_z1 l qx hqx
                subst hqtr; rw [hq, bind_ok]
                have heq := ok_inj_l hret; subst heq; exact ⟨(sv, q), rfl, rfl, trivial⟩
            | 0 | 1 | 2 | _ + 5 =>
                intro p hp
                obtain ⟨wex, hwex, hp⟩ := ok_of_bind_ok_l hp
                obtain ⟨we, hwe, hwetr, _⟩ := pa_weights_field_rev y1 l wex hwex
                dsimp only [HasTr.tr] at hwetr; subst hwetr
                rw [hwe, bind_ok]
                unfold AspisX1.aspis_core.field.wide_exact.WideExact.impl.c0 at hp
                unfold ProverAspis.aspis_core.field.wide_exact.WideExact.impl.c0
                simp only [bind_ok] at hp ⊢
                have heq := ok_inj_l hp; subst heq; exact ⟨(sv, we.c0), rfl, rfl, trivial⟩
          split_ifs
          · intro p hp
            dsimp only [trVerified] at hp
            obtain ⟨ax, hax, hp⟩ := ok_of_bind_ok_l hp
            obtain ⟨a, ha, hatr⟩ := x1_array_index_mapArray (mapArray trQM31) sv.claims point ax hax
            subst hatr
            obtain ⟨qx, hqx, hp⟩ := ok_of_bind_ok_l hp
            obtain ⟨q, hq, hqtr⟩ := x1_array_index_mapArray trQM31 a l qx hqx
            subst hqtr
            rw [ha, bind_ok, hq, bind_ok]
            have heq := ok_inj_l hp; subst heq; exact ⟨(sv, it1, q), rfl, rfl, trivial⟩
          · apply RevLiftOkWith.bind hmatch
            intro ⟨v, q⟩ _; exact RevLiftOkWith.ok rfl trivial
          · apply RevLiftOkWith.bind hmatch
            intro ⟨v, q⟩ _; exact RevLiftOkWith.ok rfl trivial
        apply RevLiftOkWith.bind hsc
        intro ⟨sv1, it2, scalar⟩ _
        intro cf_x1 hcf_x1
        rw [let_prod3_rp] at hcf_x1 ⊢
        obtain ⟨wex, hwex, hcf_x1⟩ := ok_of_bind_ok_l hcf_x1
        obtain ⟨we, hwe, hwetr⟩ := x1_array_index_mapArray trWideExact g l wex hwex
        subst hwetr
        rw [hwe, bind_ok]
        obtain ⟨⟨r_x1, dt1_x1⟩, hr_x1, hcf_x1⟩ := ok_of_bind_ok_l hcf_x1
        obtain ⟨⟨r_pa, dt1_pa⟩, hr_pa, hr_tr, _⟩ := pa_eby_push_rev dt we scalar (r_x1, dt1_x1) hr_x1
        have hr_eq : mapCoreResult id id r_pa = r_x1 := congrArg Prod.fst hr_tr
        have hdt1_eq : trEbyKDot dt1_pa = dt1_x1 := congrArg Prod.snd hr_tr
        subst hr_eq; subst hdt1_eq
        rw [hr_pa, bind_ok]
        rw [let_prod2_rp] at hcf_x1 ⊢
        cases r_pa with
        | Ok u =>
            simp only [mapCoreResult, id, core.result.Result.map_err,
              core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok] at hcf_x1 ⊢
            have heq := ok_inj_l hcf_x1; subst heq
            exact ⟨cont (it2, sv1, dt1_pa), rfl, rfl, trivial⟩
        | Err e =>
            simp only [mapCoreResult, id, core.result.Result.map_err,
              ProverAspis.verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once,
              AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok, bind_tc_ok] at hcf_x1 ⊢
            have heq := ok_inj_l hcf_x1; subst heq
            exact ⟨_, rfl, rfl, trivial⟩
  exact hloop { start := 0#usize, «end» := 29#usize } sem dot0

private theorem pa_prepared_claim_sum_rev
    (k : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize) (hk : HasCanon.canon k)
    (parts : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize) (hp : HasCanon.canon parts) :
    RevLiftOk (ProverAspis.verifier.prepared_claim_sum k parts)
      (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_sum (mapArray trWideExact k) (mapArray trWideExact parts)) := by
  unfold ProverAspis.verifier.prepared_claim_sum AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_sum
  have hloop : RevLiftOk
      (ProverAspis.verifier.prepared_claim_sum_loop { start := 0#usize, «end» := 7#usize } k parts
        ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO)
      (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_sum_loop { start := 0#usize, «end» := 7#usize }
        (mapArray trWideExact k) (mapArray trWideExact parts)
        AspisX1.aspis_core.field.wide_exact.WideExact.ZERO) := by
    unfold ProverAspis.verifier.prepared_claim_sum_loop
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_sum_loop
    have hz : HasTr.tr ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO =
        AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := trWideExact_zero_w
    rw [← hz]
    refine RevLiftOk.loop ?_ (({ start := 0#usize, «end» := 7#usize } : core.ops.range.Range Usize),
      ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) ⟨trivial, canon_wide_zero⟩
    intro ⟨iter, claim⟩ ⟨_, hcl⟩
    unfold ProverAspis.verifier.prepared_claim_sum_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_sum_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact RevLiftOkWith.ok (a := done claim) rfl hcl
    | some i =>
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize parts i hp); intro we hwe
        simp only [ProverAspis.trace.value, AspisX1.aspis_r1_cost_probe.trace.value, bind_ok]
        apply RevLiftOkWith.bind (RevLiftOk.array_index_usize k i hk); intro we1 hwe1
        apply RevLiftOkWith.bind (wide_mul_rev we1 we hwe1 hwe); intro we2 hwe2
        apply RevLiftOkWith.bind (wide_add_rev claim we2 hcl hwe2); intro claim1 hcl1
        exact RevLiftOkWith.ok (a := cont (iter1, claim1)) rfl ⟨trivial, hcl1⟩
  apply RevLiftOkWith.bind hloop
  intro claim hcl
  simp only [ProverAspis.trace.value, AspisX1.aspis_r1_cost_probe.trace.value, bind_ok]
  exact RevLiftOkWith.ok (a := claim) rfl hcl

theorem x1_prepared_claim_ok_implies_pa {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h2 : H2}
    (sem : ProverAspis.r1_semantic.Verified H1)
    (y1 : Slice U8)
    (inactive : ProverAspis.aspis_core.field.wide_exact.WideExact) (hin : CanonWide inactive)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize) (hg : HasCanon.canon g)
    (kappa : ProverAspis.aspis_core.field.wide_exact.WideExact) (hkap : CanonWide kappa)
    (w_x1 : AspisX1.aspis_core.field.wide_exact.WideExact)
    (hx1 : AspisX1.aspis_r1_cost_probe.verifier.prepared_claim d2 (trVerified h2 sem) y1
      (trWideExact inactive) (mapArray trWideExact g) (trWideExact kappa) = ok (.Ok w_x1)) :
    ∃ w_pa : ProverAspis.aspis_core.field.wide_exact.WideExact,
      ProverAspis.verifier.prepared_claim d1 sem y1 inactive g kappa = ok (.Ok w_pa) ∧
      trWideExact w_pa = w_x1 ∧ CanonWide w_pa := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.prepared_claim at hx1
  unfold ProverAspis.verifier.prepared_claim
  obtain ⟨k_x1, hk_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨k, hk_pa, hk_tr, hk_c⟩ := pa_weights_powers_rev 7#usize kappa hkap k_x1 hk_x1
  dsimp only [HasTr.tr] at hk_tr; subst hk_tr
  rw [hk_pa, bind_ok]
  dsimp only at hx1 ⊢
  obtain ⟨a0_x1, ha0_x1, hx1⟩ := ok_of_bind_ok_l hx1
  have hrep : mapArray trWideExact (Array.repeat 7#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
      Array.repeat 7#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
    rw [mapArray_repeat, trWideExact_zero_w]
  rw [← hrep] at ha0_x1
  obtain ⟨a0, ha0_pa, ha0_tr, ha0_c⟩ := RevLiftOk.array_update
    (Array.repeat 7#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) 0#usize inactive
    (canon_array_repeat canon_wide_zero) hin a0_x1 ha0_x1
  dsimp only [HasTr.tr] at ha0_tr; subst ha0_tr
  rw [ha0_pa, bind_ok]
  have hloop : ∀ (iter : core.ops.range.Range Usize)
      (parts : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize),
      HasCanon.canon parts →
      RevLiftOkWith
        (mapCoreResult trWideExact trError)
        (fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
        (ProverAspis.verifier.prepared_claim_loop d1 iter sem y1 g k parts)
        (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_loop d2 iter (trVerified h2 sem) y1
          (mapArray trWideExact g) (mapArray trWideExact k) (mapArray trWideExact parts)) := by
    intro iter parts hparts
    unfold ProverAspis.verifier.prepared_claim_loop
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_loop
    refine RevLiftOkWith.loop
      (trS := fun p : core.ops.range.Range Usize × Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize =>
        (p.1, mapArray trWideExact p.2))
      (PS := fun p => HasCanon.canon p.2)
      (trR := mapCoreResult trWideExact trError)
      (PR := fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
      ?_ (iter, parts) hparts
    intro ⟨it, ps⟩ hps
    unfold ProverAspis.verifier.prepared_claim_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_loop.body
    apply RevLiftOkWith.bind_eq; intro ⟨o, it1⟩
    cases o with
    | none =>
        rw [let_prod2_rp, let_prod2_rp]; dsimp only
        apply RevLiftOkWith.bind (pa_prepared_claim_sum_rev k hk_c ps hps)
        intro we hwe
        exact RevLiftOkWith.ok rfl hwe
    | some point =>
        rw [let_prod2_rp, let_prod2_rp]; dsimp only
        apply RevLiftOkWith.bind (pa_prepared_claim_dot_rev (h2 := h2) sem y1 g point)
        intro r_pa hr_pa
        cases r_pa with
        | Err e =>
            simp only [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok, bind_tc_ok]
            exact RevLiftOkWith.ok rfl trivial
        | Ok val =>
            simp only [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
              bind_ok, bind_tc_ok, Aeneas.Std.lift]
            apply RevLiftOkWith.bind
              (RevLiftOk.array_update ps (Std.Usize.wrapping_add point 1#usize) val hps hr_pa)
            intro a1 ha1
            exact RevLiftOkWith.ok rfl ha1
  obtain ⟨r_pa, hr_pa, hr_tr, hr_c⟩ := hloop { start := 0#usize, «end» := 6#usize } a0 ha0_c (.Ok w_x1) hx1
  cases r_pa with
  | Err _ => simp [mapCoreResult] at hr_tr
  | Ok w_pa =>
    have hw : trWideExact w_pa = w_x1 := by injection hr_tr
    exact ⟨w_pa, hr_pa, hw, hr_c⟩

/-! ## 5. Reverse `Prepared.new` and Reverse Stage 3 (`prepare_packed`, `hTerminal` Discharged) -/

theorem x1_prepared_new_ok_implies_pa {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (sem : ProverAspis.r1_semantic.Verified H1)
    (hsem_c : CanonVerified sem) (hsem_h : sem.transcript.hash = h1)
    (v : ProverAspis.verifier.View) (hv_c : CanonWide v.inactive)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (val_x1 : AspisX1.aspis_r1_cost_probe.verifier.Prepared)
    (g1_x1 : Array AspisX1.aspis_core.field.wide_exact.WideExact 29#usize)
    (hx1 : AspisX1.aspis_r1_cost_probe.verifier.Prepared.new d2 (trVerified h2 sem) (trView v) h2
      (mapArray trWideExact g) = ok (.Ok val_x1, g1_x1)) :
    ∃ (val : ProverAspis.verifier.Prepared)
      (g1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize),
      ProverAspis.verifier.Prepared.new d1 sem v h1 g = ok (.Ok val, g1) ∧
      trPrepared val = val_x1 ∧ mapArray trWideExact g1 = g1_x1 ∧
      CanonPrepared val ∧ HasCanon.canon g1 := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.Prepared.new at hx1
  unfold ProverAspis.verifier.Prepared.new
  simp only [ProverAspis.r1_wire.SemanticTranscript.impl.state,
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state,
    trVerified, trView, trSemanticTranscript, bind_ok] at hx1 ⊢
  obtain ⟨t_x1, ht_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨t, ht_pa, ht_tr, ht_h⟩ := pa_transcript_new_rev hd sem.transcript.state v.variant t_x1 ht_x1
  subst ht_tr; rw [ht_pa, bind_ok]
  obtain ⟨⟨gamma_x1, t1_x1⟩, hgam_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨⟨gamma, t1⟩, hgam_pa, hgam_tr, hgam_c, ht1_h⟩ :=
    pa_transcript_scalar_rev hd t ht_h 27#u8 v.y1 true (gamma_x1, t1_x1) hgam_x1
  have hgam_eq : trWideExact gamma = gamma_x1 := congrArg Prod.fst hgam_tr
  have ht1_eq : trTranscript h2 t1 = t1_x1 := congrArg Prod.snd hgam_tr
  subst hgam_eq; subst ht1_eq
  rw [hgam_pa, bind_ok, let_prod2_rp]
  rw [let_prod2_rp] at hx1
  obtain ⟨a1, ha1, hx1⟩ := ok_of_bind_ok_l hx1
  rw [← pa_wide_to_le_bytes_eq_x1] at ha1; rw [ha1, bind_ok]
  simp only [Aeneas.Std.lift, bind_ok] at hx1 ⊢
  obtain ⟨⟨kappa_x1, t2_x1⟩, hkap_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨⟨kappa, t2⟩, hkap_pa, hkap_tr, hkap_c, ht2_h⟩ :=
    pa_transcript_scalar_rev hd t1 ht1_h 28#u8 (Array.to_slice a1) false (kappa_x1, t2_x1) hkap_x1
  have hkap_eq : trWideExact kappa = kappa_x1 := congrArg Prod.fst hkap_tr
  have ht2_eq : trTranscript h2 t2 = t2_x1 := congrArg Prod.snd hkap_tr
  subst hkap_eq; subst ht2_eq
  rw [hkap_pa, bind_ok, let_prod2_rp]
  rw [let_prod2_rp] at hx1
  obtain ⟨⟨alpha0_x1, t3_x1⟩, ha0_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨⟨alpha0, t3⟩, ha0_pa, ha0_tr, ha0_c, ht3_h⟩ :=
    pa_transcript_scalar_rev hd t2 ht2_h 29#u8 v.round0 false (alpha0_x1, t3_x1) ha0_x1
  have ha0_eq : trWideExact alpha0 = alpha0_x1 := congrArg Prod.fst ha0_tr
  have ht3_eq : trTranscript h2 t3 = t3_x1 := congrArg Prod.snd ha0_tr
  subst ha0_eq; subst ht3_eq
  rw [ha0_pa, bind_ok, let_prod2_rp]
  rw [let_prod2_rp] at hx1
  obtain ⟨⟨we_x1, t4_x1⟩, hwe_x1, hx1⟩ := ok_of_bind_ok_l hx1
  obtain ⟨⟨we, t4⟩, hwe_pa, hwe_tr, hwe_c, ht4_h⟩ :=
    pa_second_alpha_rev hd t3 ht3_h v (we_x1, t4_x1) hwe_x1
  have hwe_eq : trWideExact we = we_x1 := congrArg Prod.fst hwe_tr
  have ht4_eq : trTranscript h2 t4 = t4_x1 := congrArg Prod.snd hwe_tr
  subst hwe_eq; subst ht4_eq
  rw [hwe_pa, bind_ok, let_prod2_rp]
  rw [let_prod2_rp] at hx1
  obtain ⟨flds, hflds, hx1⟩ := ok_of_bind_ok_l hx1
  rw [← eq_Variant_folds_rp] at hflds; rw [hflds, bind_ok]
  have hbranch : ∀ (qrow : U8),
      (do
        let (r, t5) ← AspisX1.aspis_r1_cost_probe.transcript.Transcript.queries d2 (trTranscript h2 t4) qrow v.final_message
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue q =>
          let (rho, t6) ← AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k d2 t5
            (Std.U8.wrapping_add qrow 1#u8) (Array.to_slice (Std.Array.empty Std.U8))
          let g1' ← AspisX1.aspis_r1_cost_probe.weights.powers 29#usize (trWideExact gamma)
          let r1 ← AspisX1.aspis_r1_cost_probe.verifier.prepared_claim d2 (trVerified h2 sem) v.y1
            (trWideExact v.inactive) g1' (trWideExact kappa)
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue val1 =>
            ok ((core.result.Result.Ok ({
              variant := trVariant v.variant, roots := sem.roots, gamma := trWideExact gamma,
              kappa := trWideExact kappa, alpha := Array.make 2#usize [ trWideExact alpha0, trWideExact we ],
              rho, queries := q, semantic_alpha := mapArray trQM31 sem.alpha,
              z := mapArray trSecureCirclePoint sem.z, claim := val1, state := t6.state
            } : AspisX1.aspis_r1_cost_probe.verifier.Prepared) :
              core.result.Result AspisX1.aspis_r1_cost_probe.verifier.Prepared AspisX1.aspis_r1_cost_probe.verifier.Error), g1')
          | .Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              AspisX1.aspis_r1_cost_probe.verifier.Prepared
              (core.convert.FromSame AspisX1.aspis_r1_cost_probe.verifier.Error) residual
            ok (r2, g1')
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            AspisX1.aspis_r1_cost_probe.verifier.Prepared
            (core.convert.FromSame AspisX1.aspis_r1_cost_probe.verifier.Error) residual
          ok (r1, mapArray trWideExact g)) = ok (.Ok val_x1, g1_x1) →
      ∃ (val : ProverAspis.verifier.Prepared)
        (g1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize),
        (do
          let (r, t5) ← ProverAspis.transcript.Transcript.queries d1 t4 qrow v.final_message
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue q =>
            let (rho, t6) ← ProverAspis.transcript.Transcript.scalar_k d1 t5
              (Std.U8.wrapping_add qrow 1#u8) (Array.to_slice (Std.Array.empty Std.U8))
            let g1' ← ProverAspis.weights.powers 29#usize gamma
            let r1 ← ProverAspis.verifier.prepared_claim d1 sem v.y1 v.inactive g1' kappa
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val1 =>
              ok ((core.result.Result.Ok ({
                variant := v.variant, roots := sem.roots, gamma, kappa,
                alpha := Array.make 2#usize [ alpha0, we ], rho, queries := q,
                semantic_alpha := sem.alpha, z := sem.z, claim := val1, state := t6.state
              } : ProverAspis.verifier.Prepared) : core.result.Result ProverAspis.verifier.Prepared ProverAspis.verifier.Error), g1')
            | .Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ProverAspis.verifier.Prepared (core.convert.FromSame ProverAspis.verifier.Error) residual
              ok (r2, g1')
          | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ProverAspis.verifier.Prepared (core.convert.FromSame ProverAspis.verifier.Error) residual
            ok (r1, g)) = ok (.Ok val, g1) ∧
        trPrepared val = val_x1 ∧ mapArray trWideExact g1 = g1_x1 ∧
        CanonPrepared val ∧ HasCanon.canon g1 := by
    intro qrow hb
    obtain ⟨⟨r, t5_x1⟩, hr_x1, hb⟩ := ok_of_bind_ok_l hb
    cases r with
    | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hb
    | Ok q =>
        obtain ⟨t5, hr_pa, ht5_tr, ht5_h⟩ :=
          x1_transcript_queries_ok_implies_pa hd t4 ht4_h qrow v.final_message q t5_x1 hr_x1
        subst ht5_tr
        rw [let_prod_branch_ok_rp] at hb
        obtain ⟨⟨rho_x1, t6_x1⟩, hrho_x1, hb⟩ := ok_of_bind_ok_l hb
        obtain ⟨⟨rho, t6⟩, hrho_pa, hrho_tr, hrho_c, _⟩ :=
          transcript_scalar_k_rev d1 d2 h1 h2 hd t5 ht5_h
            (Std.U8.wrapping_add qrow 1#u8) (Array.to_slice (Std.Array.empty Std.U8)) (rho_x1, t6_x1) hrho_x1
        have hrho_eq : trQM31 rho = rho_x1 := congrArg Prod.fst hrho_tr
        have ht6_eq : trTranscript h2 t6 = t6_x1 := congrArg Prod.snd hrho_tr
        subst hrho_eq; subst ht6_eq
        rw [let_prod2_rp] at hb
        obtain ⟨g1'_x1, hg1'_x1, hb⟩ := ok_of_bind_ok_l hb
        obtain ⟨g1', hg1'_pa, hg1'_tr, hg1'_c⟩ := pa_weights_powers_rev 29#usize gamma hgam_c g1'_x1 hg1'_x1
        dsimp only [HasTr.tr] at hg1'_tr; subst hg1'_tr
        obtain ⟨r1, hr1_x1, hb⟩ := ok_of_bind_ok_l hb
        cases r1 with
        | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hb
        | Ok cl_x1 =>
            obtain ⟨cl, hcl_pa, hcl_tr, hcl_c⟩ :=
              x1_prepared_claim_ok_implies_pa sem v.y1 v.inactive hv_c g1' hg1'_c kappa hkap_c cl_x1 hr1_x1
            subst hcl_tr
            rw [branch_ok_bind_rp] at hb
            have heq := ok_inj_l hb
            have hval_x1 : ({
              variant := trVariant v.variant, roots := sem.roots, gamma := trWideExact gamma,
              kappa := trWideExact kappa, alpha := Array.make 2#usize [ trWideExact alpha0, trWideExact we ],
              rho := trQM31 rho, queries := q, semantic_alpha := mapArray trQM31 sem.alpha,
              z := mapArray trSecureCirclePoint sem.z, claim := trWideExact cl, state := (trTranscript h2 t6).state
            } : AspisX1.aspis_r1_cost_probe.verifier.Prepared) = val_x1 := by
              injection heq with h1 _; injection h1
            have hg1eq : mapArray trWideExact g1' = g1_x1 := by injection heq
            subst hval_x1; subst hg1eq
            refine ⟨{
              variant := v.variant, roots := sem.roots, gamma, kappa,
              alpha := Array.make 2#usize [ alpha0, we ], rho, queries := q,
              semantic_alpha := sem.alpha, z := sem.z, claim := cl, state := t6.state
            }, g1', ?_, ?_, rfl, ?_, hg1'_c⟩
            · rw [hr_pa, bind_ok, let_prod_branch_ok_rp]
              dsimp only
              rw [hrho_pa, bind_ok, let_prod2_rp, hg1'_pa, bind_ok, hcl_pa, bind_ok, branch_ok_bind_rp]
            · unfold trPrepared trTranscript; dsimp only; congr 1
            · refine ⟨hgam_c, hkap_c, ?_, hrho_c, hsem_c.2.1, hsem_c.2.2.2.2.2, hcl_c⟩
              intro x hx
              change x ∈ (Array.make 2#usize [ alpha0, we ]).val at hx
              have hl : (Array.make 2#usize [ alpha0, we ]).val = [ alpha0, we ] := rfl
              rw [hl] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> assumption
  split_ifs at hx1 ⊢
  · exact hbranch 31#u8 hx1
  · exact hbranch 30#u8 hx1

/-- **Reverse Stage 3 (`prepare_packed`, `hTerminal` 100% Discharged)**:
If `AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed` returns
`ok (.Ok val_x1, g1_x1)` (with `Hook.NONE`), then
`ProverAspis.verifier.candidate.one_tx.prepare_packed` returns `ok (.Ok val_pa, g1_pa)`
with `trPrepared val_pa = val_x1`, `mapArray trWideExact g1_pa = g1_x1`,
`CanonPrepared val_pa`, and `HasCanon.canon g1_pa`. -/
theorem x1_prepare_packed_ok_implies_pa {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hResPA : PATryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallPA : SmallTryReserveOkPA)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (val_x1 : AspisX1.aspis_r1_cost_probe.verifier.Prepared)
    (g1_x1 : Array AspisX1.aspis_core.field.wide_exact.WideExact 29#usize)
    (hx1 : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed d2 (trPublic pub) proof h2
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.NONE (mapArray trWideExact g) =
      ok (.Ok val_x1, g1_x1)) :
    ∃ (val_pa : ProverAspis.verifier.Prepared)
      (g1_pa : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize),
      ProverAspis.verifier.candidate.one_tx.prepare_packed d1 pub proof h1
        ProverAspis.verifier.candidate.one_tx.Hook.NONE g = ok (.Ok val_pa, g1_pa) ∧
      trPrepared val_pa = val_x1 ∧ mapArray trWideExact g1_pa = g1_x1 ∧
      CanonPrepared val_pa ∧ HasCanon.canon g1_pa := by
  unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed at hx1
  unfold ProverAspis.verifier.candidate.one_tx.prepare_packed
  rw [← eq_compact_LOGICAL_SEMANTIC, ← eq_compact_LOGICAL_Y1_rp] at hx1
  obtain ⟨i, hi, hx1⟩ := ok_of_bind_ok_l hx1; rw [hi, bind_ok]
  obtain ⟨i1, hi1, hx1⟩ := ok_of_bind_ok_l hx1; rw [hi1, bind_ok]
  simp only [Aeneas.Std.lift, bind_ok] at hx1 ⊢
  have hi_eq : i = 13831#usize := ok_inj_l (hi.symm.trans pa_compact_LOGICAL_SEMANTIC_val_rp)
  have hi1_eq : i1 = 928#usize := ok_inj_l (hi1.symm.trans pa_compact_LOGICAL_Y1_val_rp)
  have hi2_val : (Std.Usize.wrapping_add i i1).val = 14759 := by
    rw [hi_eq, hi1_eq]
    unfold Std.Usize.wrapping_add
    have hsz := PlatformWord.usize_size_ge
    rw [UScalar.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simp; omega)]; simp
  obtain ⟨r, hr, hx1⟩ := ok_of_bind_ok_l hx1
  cases r with
  | Err _ =>
      simp [core.result.Result.map_err,
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hx1
  | Ok buf_x1 =>
      have hbuf_x1_val : buf_x1.val = List.replicate (Std.Usize.wrapping_add i i1).val 0#u8 :=
        x1_heap_filled_u8_val hResX1 _ 0#u8 buf_x1 hr
      obtain ⟨buf_pa, hbuf_pa, hbuf_pa_val⟩ :=
        pa_heap_filled_u8_ok hResPA hBufPA (Std.Usize.wrapping_add i i1) (by omega) 0#u8
      have hbuf_eq : buf_pa = buf_x1 := by
        cases buf_pa with | mk s1 =>
        cases buf_x1 with | mk s2 =>
        congr 1
        exact Slice.ext s1 s2 (by simpa [alloc.vec.Vec.val] using hbuf_pa_val.trans hbuf_x1_val.symm)
      subst hbuf_eq
      rw [hbuf_pa, bind_ok]
      simp only [core.result.Result.map_err, bind_ok] at hx1 ⊢
      rw [branch_ok_bind_rp] at hx1 ⊢
      change Aeneas.Std.bind (core.slice.Slice.split_at_mut (alloc.vec.Vec.deref_mut buf_pa).1 i) _ = _ at hx1
      obtain ⟨⟨⟨semantic, y1⟩, split_back⟩, hsp, hx1⟩ := ok_of_bind_ok_l hx1
      change ∃ val_pa g1_pa, Aeneas.Std.bind (core.slice.Slice.split_at_mut (alloc.vec.Vec.deref_mut buf_pa).1 i) _ = _ ∧ _
      rw [hsp, bind_ok]
      rw [let_prod2_rp, let_prod2_rp] at hx1 ⊢
      rw [← eq_compact_OFF_Y1, ← eq_compact_OFF_SEMANTIC] at hx1
      obtain ⟨i3, hi3, hx1⟩ := ok_of_bind_ok_l hx1; rw [hi3, bind_ok]
      obtain ⟨s1, hs1, hx1⟩ := ok_of_bind_ok_l hx1; rw [hs1, bind_ok]
      obtain ⟨⟨r2_x1, semantic1⟩, hr2_x1, hx1⟩ := ok_of_bind_ok_l hx1
      cases r2_x1 with
      | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            AspisX1.aspis_r1_cost_probe.verifier.Error.Insts.CoreConvertFromCodecError.from] at hx1
      | Ok u2 =>
          obtain ⟨⟨r2_pa, semantic1_pa⟩, hr2_pa, hr2_tr, _⟩ :=
            pa_expand_semantic_rev s1 semantic (.Ok u2, semantic1) hr2_x1
          have hr2_ok : r2_pa = .Ok u2 := by
            have h1 := congrArg Prod.fst hr2_tr
            cases r2_pa with
            | Ok u => cases u; cases u2; rfl
            | Err _ => simp [mapCoreResult] at h1
          have hsem1_eq : semantic1_pa = semantic1 := congrArg Prod.snd hr2_tr
          subst hr2_ok; subst hsem1_eq
          rw [hr2_pa, bind_ok]
          rw [let_prod_branch_ok_rp] at hx1 ⊢; dsimp only at hx1 ⊢
          rw [← eq_compact_OFF_INACTIVE] at hx1
          obtain ⟨i4, hi4, hx1⟩ := ok_of_bind_ok_l hx1; rw [hi4, bind_ok]
          obtain ⟨s2, hs2, hx1⟩ := ok_of_bind_ok_l hx1; rw [hs2, bind_ok]
          obtain ⟨⟨r3_x1, y11⟩, hr3_x1, hx1⟩ := ok_of_bind_ok_l hx1
          cases r3_x1 with
          | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                AspisX1.aspis_r1_cost_probe.verifier.Error.Insts.CoreConvertFromCodecError.from] at hx1
          | Ok u3 =>
              obtain ⟨⟨r3_pa, y11_pa⟩, hr3_pa, hr3_tr, _⟩ :=
                pa_expand_values_rev s2 y1 (.Ok u3, y11) hr3_x1
              have hr3_ok : r3_pa = .Ok u3 := by
                have h1 := congrArg Prod.fst hr3_tr
                cases r3_pa with
                | Ok u => cases u; cases u3; rfl
                | Err _ => simp [mapCoreResult] at h1
              have hy11_eq : y11_pa = y11 := congrArg Prod.snd hr3_tr
              subst hr3_ok; subst hy11_eq
              rw [hr3_pa, bind_ok]
              rw [let_prod_branch_ok_rp] at hx1 ⊢; dsimp only at hx1 ⊢
              obtain ⟨s4, hs4, hx1⟩ := ok_of_bind_ok_l hx1; rw [hs4, bind_ok]
              obtain ⟨s5, hs5, hx1⟩ := ok_of_bind_ok_l hx1; rw [hs5, bind_ok]
              obtain ⟨r4_x1, hr4_x1, hx1⟩ := ok_of_bind_ok_l hx1
              cases r4_x1 with
              | Err _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from] at hx1
              | Ok v_x1 =>
                  obtain ⟨r4_pa, hr4_pa, hr4_tr, hr4_c⟩ := pa_wide_view_rev proof s4 s5 (.Ok v_x1) hr4_x1
                  cases r4_pa with
                  | Err _ => simp [HasTr.tr, mapCoreResult] at hr4_tr
                  | Ok v =>
                    have hv_eq : trView v = v_x1 := by
                      dsimp only [HasTr.tr, mapCoreResult] at hr4_tr; injection hr4_tr
                    subst hv_eq
                    rw [hr4_pa, bind_ok]
                    rw [branch_ok_bind_rp] at hx1 ⊢; dsimp only at hx1 ⊢
                    obtain ⟨r5_x1, hr5_x1, hx1⟩ := ok_of_bind_ok_l hx1
                    cases r5_x1 with
                    | Err _ =>
                        simp [core.result.Result.map_err,
                          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                          core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame.from] at hx1
                    | Ok sem_x1 =>
                        dsimp only [trView] at hr5_x1
                        obtain ⟨sem, hsem_pa, hsem_tr, hsem_c, hsem_h⟩ :=
                          x1_r1_semantic_verify_unobserved_ok_implies_pa hd hco htz
                            hResPA hSmallPA hBoxPA
                           
                            pub v.semantic sem_x1 hr5_x1
                        subst hsem_tr
                        rw [hsem_pa, bind_ok]
                        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
                          ProverAspis.verifier.candidate.one_tx.Hook.note,
                          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok] at hx1 ⊢
                        exact x1_prepared_new_ok_implies_pa hd sem hsem_c hsem_h v hr4_c g val_x1 g1_x1 hx1

#print axioms pa_prepare_packed_ok_implies_x1_closed
#print axioms x1_prepare_packed_ok_implies_pa

end CpVerif.Reverse
end

