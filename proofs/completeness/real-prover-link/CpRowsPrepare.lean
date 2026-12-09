import CpRowsSemantic

/-! # Stage 3 (`prepare_packed`) Using Adopted `A7-4: StdResultUnwrapOrElseCircle`

Restates both directions of `prepare_packed` from `CpVerifReversePrepare` replacing
`PAUnwrapOrElse` with the already-adopted monomorphic prover row
`A7-4: PTOP.R2L.S57.StdResultUnwrapOrElseCircle`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpRows

open Aeneas Aeneas.Std Result ControlFlow
open PTOP.R2L.S8 CpLink.VerifyBridge CpVerif CpVerif.Reverse CpVerif.TerminalBridge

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


theorem pa_prepare_packed_ok_implies_x1_adopted {H1 H2 : Type}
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
                        pa_r1_semantic_verify_unobserved_ok_implies_x1_adopted hd hco htz
                          hResX1 hSmallX1 hBoxX1
                          pub v.semantic sem hr5
                      dsimp only [trView] at hr5_x1 ⊢
                      rw [hr5_x1, bind_ok]
                      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
                        ProverAspis.verifier.candidate.one_tx.Hook.note,
                        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok] at hpa ⊢
                      exact pa_prepared_new_ok_implies_x1 hd sem hsem_c hsem_h v hv_c g val g1 hpa


theorem x1_prepare_packed_ok_implies_pa_adopted {H1 H2 : Type}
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
                          x1_r1_semantic_verify_unobserved_ok_implies_pa_adopted hd hco htz
                            hResPA hSmallPA hBoxPA
                            pub v.semantic sem_x1 hr5_x1
                        subst hsem_tr
                        rw [hsem_pa, bind_ok]
                        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
                          ProverAspis.verifier.candidate.one_tx.Hook.note,
                          AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok] at hx1 ⊢
                        exact x1_prepared_new_ok_implies_pa hd sem hsem_c hsem_h v hr4_c g val_x1 g1_x1 hx1


#print axioms pa_prepare_packed_ok_implies_x1_adopted
#print axioms x1_prepare_packed_ok_implies_pa_adopted

end CpRows
end
