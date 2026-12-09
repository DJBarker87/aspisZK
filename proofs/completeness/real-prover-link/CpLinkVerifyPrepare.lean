import PlatformWord
import CpLinkVerifySemantic
import CpLinkVerifyFinalChecks

/-! # Stage 3A-2 Cross-Emission Bridge (`verifier.candidate.one_tx.prepare_packed`)

Completes the cross-emission bridge for Stage 3 (`prepare_packed`) by lifting all remaining
token-identical helpers of `prepare_packed` beyond `CpLinkVerifySemantic`:

1. **Buffer allocation & `Array.map` contracts**: `BufTryReserveOkX1` (`n ≤ 14759` for the
   `LOGICAL_SEMANTIC + LOGICAL_Y1 = 14759`-byte logical buffer in `prepare_packed`) and
   `PAArrayMap` (matching `AspisContracts.CoreArraySliceOps.arrayMap` on the PA emission).
2. **Sampler (`sampler.*`)**: `low_base_p_digits`, `add_small_base_p`, `decode8` (producing
   unconditionally canonical `WideExact` via `WideExact.new`), `gamma_sample`, `ordinary_sample`.
3. **Wide serialization & Transcript (`WideExact.to_le_bytes`, `Transcript.new`, `Transcript.scalar`)**.
4. **Query sampling (`aspis_core.r0_transcript.*`, `Transcript.queries`)**: `block_rank`,
   `query_words`, `QueryScan.{default, scan, finish}`, `queries_from_pairs`, `Transcript.queries`.
5. **Prepared claim (`weights.field`, `verifier.{second_alpha, prepared_claim_dot, prepared_claim_sum, prepared_claim}`)**:
   reusing `pa_eby_new_lift`, `pa_eby_push_lift`, `pa_eby_finish_lift`, and `pa_weights_powers_lift`.
6. **Top-level `verifier.Prepared.new` and `verifier.candidate.one_tx.prepare_packed`**:
   returns `AspisX1.prepare_packed ... = ok (.Ok (trPrepared val), mapArray trWideExact g1) ∧ CanonPrepared val ∧ HasCanon.canon g1`,
   simultaneously satisfying both `CpLinkSafetyX1V2`'s `hPrepare` and `CpLinkVerifySecondFold`'s `HasCanon.canon g1`!

Parameterized solely by the single algebraic leaf `hTerminal` (`r0.Public.terminal_qm31`)
plus standard Rust stdlib contracts.
32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result ControlFlow
open PTOP.R2L.S8

/-! ## Section 0: Contracts, Small Helper Lemmas, & Local Translation Instances -/

/-- Heap buffer allocation (`n ≤ 14759`, matching `LOGICAL_SEMANTIC + LOGICAL_Y1 = 13831 + 928`)
succeeds without OOM in the `AspisX1` emission. -/
def BufTryReserveOkX1 : Prop :=
  ∀ (v : alloc.vec.Vec U8) (n : Usize), n.val ≤ 14759 →
    ∃ v', AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v')

private theorem x1_heap_filled_u8_ok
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

private theorem branch_ok_bind_k {α ε γ : Type _} (v : α)
    (k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → Result γ) :
    Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok v : core.result.Result α ε)) k =
    k (core.ops.control_flow.ControlFlow.Continue v) := by
  change Aeneas.Std.bind (ok _) k = _; rw [bind_ok]

private theorem let_prod_branch_ok_k {α β ε γ : Type _} (v : α) (t : β)
    (k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → β → Result γ) :
    (do
      let (r, s) := ((core.result.Result.Ok v : core.result.Result α ε), t)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      k cf s) = k (core.ops.control_flow.ControlFlow.Continue v) t := by
  change Aeneas.Std.bind (ok _) _ = _; rw [bind_ok]

private theorem trQueryScan_def_eq : True := trivial

/-- Translation for `aspis_core.r0_transcript.QueryScan` (identical fields). -/
def trQueryScan (q : ProverAspis.aspis_core.r0_transcript.QueryScan) :
    AspisX1.aspis_core.r0_transcript.QueryScan :=
  ⟨q.accepted, q.accepted_len, q.draws⟩

instance : HasTr ProverAspis.aspis_core.r0_transcript.QueryScan
    AspisX1.aspis_core.r0_transcript.QueryScan := ⟨trQueryScan⟩
instance : HasCanon ProverAspis.aspis_core.r0_transcript.QueryScan := ⟨fun _ => True⟩

private theorem eq_compact_LOGICAL_Y1_p :
    ProverAspis.compact.LOGICAL_Y1 = AspisX1.aspis_r1_cost_probe.compact.LOGICAL_Y1 := by
  unfold ProverAspis.compact.LOGICAL_Y1 AspisX1.aspis_r1_cost_probe.compact.LOGICAL_Y1; rfl

private theorem usize_mul_29_32 : (29#usize : Usize) * (32#usize : Usize) = ok 928#usize := by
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

private theorem pa_compact_LOGICAL_Y1_val :
    ProverAspis.compact.LOGICAL_Y1 = ok 928#usize := by
  unfold ProverAspis.compact.LOGICAL_Y1
  exact usize_mul_29_32

private theorem pa_compact_LOGICAL_SEMANTIC_val :
    ProverAspis.compact.LOGICAL_SEMANTIC = ok 13831#usize := by
  unfold ProverAspis.compact.LOGICAL_SEMANTIC ProverAspis.verifier.SEMANTIC_BYTES
  rw [usize_mul_29_32, bind_ok]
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

private theorem let_prod2_eq {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) := (a, b); f x y) = f a b := rfl

private theorem let_prod3_eq {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

private theorem match_some_eq {α β : Type _} (x : α) (f : β) (g : α → β) :
    (match (some x : Option α) with | none => f | some y => g y) = g x := rfl

private theorem pa_array_index_mapArray {α β : Type _} {N : Usize}
    (f : α → β) (a : Array α N) (i : Usize) (x : α)
    (h : Array.index_usize a i = ok x) :
    Array.index_usize (mapArray f a) i = ok (f x) := by
  unfold Array.index_usize at h ⊢
  cases hget : a.val[i.val]? with
  | none =>
      have h1 : a[i]? = none := hget; rw [h1] at h; exact absurd h (fail_ne_ok_l _ _)
  | some y =>
      have h1 : a[i]? = some y := hget; rw [h1] at h; have hxy := ok_inj_l h; subst hxy
      have h2 : (mapArray f a)[i]? = some (f y) := by
        change (mapArray f a).val[i.val]? = some (f y)
        rw [mapArray_val, List.getElem?_map, hget]; rfl
      rw [h2]

private theorem eq_Variant_folds (v : ProverAspis.transport.Variant) :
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

private theorem mapSlice_id {α : Type _} (s : Slice α) : mapSlice id s = s :=
  Slice.ext _ _ (by simp [mapSlice_val])

private theorem pa_wide_from_m31_ok_eq (u : U32)
    (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (h : ProverAspis.aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u = ok w) :
    AspisX1.aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 u = ok (trWideExact w) := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
    ProverAspis.aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    ProverAspis.aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    ProverAspis.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    ProverAspis.aspis_core.field.QM31.from_cm31 ProverAspis.aspis_core.field.CM31.from_m31 at h
  unfold AspisX1.aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
    AspisX1.aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    AspisX1.aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    AspisX1.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    AspisX1.aspis_core.field.QM31.from_cm31 AspisX1.aspis_core.field.CM31.from_m31
  rw [← pa_P_eq_x1]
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
  rw [← htr, pa_wide_from_qm31_eq_x1, hw, mapRes_ok]

private theorem pa_wide_canonical_qm31_canon (q r : ProverAspis.aspis_core.field.QM31)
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

private theorem pa_wide_new_lift (c0 c1 : ProverAspis.aspis_core.field.QM31) :
    LiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.new c0 c1)
      (AspisX1.aspis_core.field.wide_exact.WideExact.new (trQM31 c0) (trQM31 c1)) := by
  intro w hw
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.new at hw
  unfold AspisX1.aspis_core.field.wide_exact.WideExact.new
  obtain ⟨q0, hq0, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨q1, hq1, hw⟩ := ok_of_bind_ok_l hw
  have hweq := ok_inj_l hw; subst hweq
  rw [pa_wide_canonical_qm31_eq_x1 c0, hq0, mapRes_ok, bind_ok]
  rw [pa_wide_canonical_qm31_eq_x1 c1, hq1, mapRes_ok, bind_ok]
  exact ⟨rfl, pa_wide_canonical_qm31_canon c0 q0 hq0, pa_wide_canonical_qm31_canon c1 q1 hq1⟩

/-! ## Section 1: Sampler (`low_base_p_digits`, `add_small_base_p`, `decode8`, `gamma_sample`, `ordinary_sample`) -/

private theorem pa_low_base_p_digits_eq_x1 (block : Array U8 32#usize) :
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

private theorem pa_add_small_base_p_eq_x1 (digits : Array U32 8#usize) (addend : U32) :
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

theorem pa_sampler_decode8_lift (digits : Array U32 8#usize) :
    LiftOk (ProverAspis.sampler.decode8 digits)
      (AspisX1.aspis_r1_cost_probe.sampler.decode8 digits) := by
  unfold ProverAspis.sampler.decode8 AspisX1.aspis_r1_cost_probe.sampler.decode8
  apply LiftOkWith.bind_eq; intro i
  apply LiftOkWith.bind_eq; intro i1
  unfold ProverAspis.aspis_core.field.CM31.new AspisX1.aspis_core.field.CM31.new
  simp only [bind_ok]
  apply LiftOkWith.bind_eq; intro i2
  apply LiftOkWith.bind_eq; intro i3
  apply LiftOkWith.bind_eq; intro i4
  apply LiftOkWith.bind_eq; intro i5
  apply LiftOkWith.bind_eq; intro i6
  apply LiftOkWith.bind_eq; intro i7
  exact pa_wide_new_lift
    { c0 := { a := i, b := i1 }, c1 := { a := i2, b := i3 } }
    { c0 := { a := i4, b := i5 }, c1 := { a := i6, b := i7 } }

theorem pa_gamma_sample_lift (block : Array U8 32#usize) :
    LiftOk (ProverAspis.sampler.gamma_sample block)
      (AspisX1.aspis_r1_cost_probe.sampler.gamma_sample block) := by
  unfold ProverAspis.sampler.gamma_sample AspisX1.aspis_r1_cost_probe.sampler.gamma_sample
  simp only [← pa_low_base_p_digits_eq_x1, ← pa_add_small_base_p_eq_x1]
  apply LiftOkWith.bind_eq; intro ⟨digits, quotient⟩
  simp only [Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.bind_eq; intro ⟨wrapped, digits1⟩
  apply LiftOkWith.bind_eq; intro digits2
  exact pa_sampler_decode8_lift digits2

theorem pa_ordinary_sample_lift (block : Array U8 32#usize) :
    LiftOk (ProverAspis.sampler.ordinary_sample block)
      (AspisX1.aspis_r1_cost_probe.sampler.ordinary_sample block) := by
  unfold ProverAspis.sampler.ordinary_sample AspisX1.aspis_r1_cost_probe.sampler.ordinary_sample
  rw [← pa_low_base_p_digits_eq_x1]
  apply LiftOkWith.bind_eq; intro ⟨digits, _⟩
  exact pa_sampler_decode8_lift digits

/-! ## Section 2: `WideExact.to_le_bytes`, `Transcript.new`, and `Transcript.scalar` -/

theorem pa_wide_to_le_bytes_eq_x1 (w : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes w =
    AspisX1.aspis_core.field.wide_exact.WideExact.to_le_bytes (trWideExact w) := by
  have hlc : ProverAspis.aspis_core.field.wide_exact.WideExact.LIMB_COUNT =
      AspisX1.aspis_core.field.wide_exact.WideExact.LIMB_COUNT := by
    unfold ProverAspis.aspis_core.field.wide_exact.WideExact.LIMB_COUNT
      AspisX1.aspis_core.field.wide_exact.WideExact.LIMB_COUNT; rfl
  have hloop : ∀ limbs bytes idx,
      ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop limbs bytes idx =
      AspisX1.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop limbs bytes idx := by
    intro limbs bytes idx
    unfold ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop
      AspisX1.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop
    congr 1; funext ⟨b, i⟩
    unfold ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body
      AspisX1.aspis_core.field.wide_exact.WideExact.to_le_bytes_loop.body
    rw [hlc]
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.to_le_bytes
    AspisX1.aspis_core.field.wide_exact.WideExact.to_le_bytes
  rw [← pa_wide_to_limbs_eq_x1]
  congr 1; funext limbs
  exact hloop limbs _ 0#usize

theorem pa_transcript_new_lift {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (sem_state : Array U8 32#usize) (v : ProverAspis.transport.Variant) :
    LiftOkWith (trTranscript h2) (fun t => t.hash = h1)
      (ProverAspis.transcript.Transcript.new d1 h1 sem_state v)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.new d2 h2 sem_state (trVariant v)) := by
  unfold ProverAspis.transcript.Transcript.new AspisX1.aspis_r1_cost_probe.transcript.Transcript.new
  simp only [Aeneas.Std.lift, bind_ok, ← eq_Variant_tag]
  apply LiftOkWith.bind_eq; intro i
  rw [← hd.digest_eq]
  apply LiftOkWith.bind_eq; intro a
  intro t ht
  have heq := ok_inj_l ht; subst heq
  exact ⟨rfl, rfl⟩

theorem pa_transcript_scalar_lift {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8) (nonzero : Bool) :
    LiftOkWith (fun p => (trWideExact p.1, trTranscript h2 p.2))
      (fun p => CanonWide p.1 ∧ p.2.hash = h1)
      (ProverAspis.transcript.Transcript.scalar d1 t row payload nonzero)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar d2 (trTranscript h2 t) row payload nonzero) := by
  unfold ProverAspis.transcript.Transcript.scalar AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar
  apply LiftOkWith.bind (transcript_block_lift d1 d2 h1 h2 hd t ht row payload)
  intro ⟨blk, t1⟩ ht1
  have hsample : LiftOk
      (if nonzero = true then ProverAspis.sampler.gamma_sample blk else ProverAspis.sampler.ordinary_sample blk)
      (if nonzero = true then AspisX1.aspis_r1_cost_probe.sampler.gamma_sample blk else AspisX1.aspis_r1_cost_probe.sampler.ordinary_sample blk) := by
    cases nonzero
    · exact pa_ordinary_sample_lift blk
    · exact pa_gamma_sample_lift blk
  apply LiftOkWith.bind hsample
  intro out hout
  simp only [Aeneas.Std.lift, bind_ok, ProverAspis.trace.value, AspisX1.aspis_r1_cost_probe.trace.value]
  intro p hp
  have heq := ok_inj_l hp; subst heq
  exact ⟨rfl, hout, ht1⟩

/-! ## Section 3: Query Sampling (`r0_transcript.*` and `Transcript.queries`) -/

private theorem pa_block_rank_lift (block : Array U8 32#usize) :
    LiftOk (ProverAspis.aspis_core.r0_transcript.block_rank block)
      (AspisX1.aspis_core.r0_transcript.block_rank block) := by
  unfold ProverAspis.aspis_core.r0_transcript.block_rank
    AspisX1.aspis_core.r0_transcript.block_rank
  have htr : ∀ (a : Array U8 32#usize), HasTr.tr a = a := fun a => by
    change mapArray id a = a; apply array_eq_of_val_eq_l; simp [mapArray_val]
  have hcall : ∀ (g : Array U8 32#usize) (i : Usize), HasCanon.canon g →
      LiftOk
        (ProverAspis.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut g i)
        (AspisX1.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut (HasTr.tr g) i) := by
    intro g i _
    unfold ProverAspis.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      AspisX1.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
    rw [htr g]
    intro p hp
    refine ⟨?_, trivial, fun _ _ => trivial⟩
    have htp : HasTr.tr p = p := Prod.ext rfl (htr p.2)
    rw [htp]; exact hp
  have hfn := LiftOk.array_from_fn 8#usize
    ProverAspis.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    AspisX1.aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    hcall block (fun _ _ => trivial)
  rw [htr block] at hfn
  exact hfn

private theorem pa_block_rank_ok_eq (block : Array U8 32#usize) (a : Array U32 8#usize)
    (h : ProverAspis.aspis_core.r0_transcript.block_rank block = ok a) :
    AspisX1.aspis_core.r0_transcript.block_rank block = ok a := by
  have h1 := (pa_block_rank_lift block a h).1
  have htr : HasTr.tr a = a := by
    change mapArray id a = a; apply array_eq_of_val_eq_l; simp [mapArray_val]
  rw [htr] at h1; exact h1

private theorem pa_query_words_ok_eq
    (block : Array U8 32#usize) (w : Array U32 8#usize)
    (h : ProverAspis.aspis_core.r0_transcript.query_words block = ok w) :
    AspisX1.aspis_core.r0_transcript.query_words block = ok w := by
  unfold ProverAspis.aspis_core.r0_transcript.query_words at h
  unfold AspisX1.aspis_core.r0_transcript.query_words
  obtain ⟨a, ha, hmap⟩ := ok_of_bind_ok_l h
  rw [pa_block_rank_ok_eq block a ha, bind_ok]
  have hqb : ProverAspis.aspis_core.r0_transcript.QUERY_BOUND =
      AspisX1.aspis_core.r0_transcript.QUERY_BOUND := by
    unfold ProverAspis.aspis_core.r0_transcript.QUERY_BOUND
      AspisX1.aspis_core.r0_transcript.QUERY_BOUND; rfl
  have hinst :
      ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 =
      AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 := by
    unfold ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
      AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    congr 1
    · unfold ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU32
        AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU32
      congr 1; funext c i
      unfold ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU32.call_once
        AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU32.call_once
        ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
        AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      rw [hqb]
    · funext c i
      unfold ProverAspis.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
        AspisX1.aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      rw [hqb]
  rw [← hinst]
  exact hmap

private theorem pa_query_scan_scan_lift
    (self : ProverAspis.aspis_core.r0_transcript.QueryScan) (block : Array U8 32#usize) :
    LiftOk (ProverAspis.aspis_core.r0_transcript.QueryScan.scan self block)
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
  intro res hres
  obtain ⟨words, hw, hloop⟩ := ok_of_bind_ok_l hres
  rw [pa_query_words_ok_eq block words hw, bind_ok]
  have hlp : LiftOk
      (ProverAspis.aspis_core.r0_transcript.QueryScan.scan_loop self words 0#usize)
      (AspisX1.aspis_core.r0_transcript.QueryScan.scan_loop (trQueryScan self) words 0#usize) := by
    unfold ProverAspis.aspis_core.r0_transcript.QueryScan.scan_loop
      AspisX1.aspis_core.r0_transcript.QueryScan.scan_loop
    refine LiftOk.loop ?_ (self, 0#usize) ⟨trivial, trivial⟩
    intro ⟨s, i⟩ _
    unfold ProverAspis.aspis_core.r0_transcript.QueryScan.scan_loop.body
      AspisX1.aspis_core.r0_transcript.QueryScan.scan_loop.body
    dsimp only [HasTr.tr, trQueryScan]
    rw [hqc, hqmd]
    apply LiftOkWith.ite
    · intro _
      apply LiftOkWith.bind_eq; intro cand
      apply LiftOkWith.ite
      · intro _; exact LiftOkWith.ok (a := done (true, s)) ⟨trivial, trivial⟩
      · intro _
        apply LiftOkWith.ite
        · intro _; exact LiftOkWith.ok (a := done (true, s)) ⟨trivial, trivial⟩
        · intro _
          simp only [Aeneas.Std.lift, bind_ok]
          apply LiftOkWith.bind_eq; intro sl
          apply LiftOkWith.bind_eq; intro b
          apply LiftOkWith.bind_eq; intro ⟨a, i2⟩
          exact LiftOkWith.ok
            (a := cont (({ accepted := a, accepted_len := i2,
                           draws := Std.Usize.wrapping_add s.draws 1#usize } :
                          ProverAspis.aspis_core.r0_transcript.QueryScan),
                        Std.Usize.wrapping_add i 1#usize))
            ⟨trivial, trivial⟩
    · intro _; exact LiftOkWith.ok (a := done (false, s)) ⟨trivial, trivial⟩
  exact hlp res hloop

private theorem pa_queries_from_pairs_ok_eq
    (blocks advances : Array (Array U8 32#usize) 8#usize)
    (q : Array U32 22#usize) (st : Array U8 32#usize)
    (h : ProverAspis.aspis_core.r0_transcript.queries_from_pairs blocks advances = ok (.Ok (q, st))) :
    AspisX1.aspis_core.r0_transcript.queries_from_pairs blocks advances = ok (.Ok (q, st)) := by
  have hqc : ProverAspis.aspis_core.r0_transcript.QUERY_COUNT =
      AspisX1.aspis_core.r0_transcript.QUERY_COUNT := by
    unfold ProverAspis.aspis_core.r0_transcript.QUERY_COUNT
      AspisX1.aspis_core.r0_transcript.QUERY_COUNT; rfl
  unfold ProverAspis.aspis_core.r0_transcript.queries_from_pairs at h
  unfold AspisX1.aspis_core.r0_transcript.queries_from_pairs
  obtain ⟨scan0, hscan0, h⟩ := ok_of_bind_ok_l h
  have hscan0_x1 : AspisX1.aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default =
      ok (trQueryScan scan0) := by
    unfold ProverAspis.aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default at hscan0
    unfold AspisX1.aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default
    obtain ⟨a, ha, hret⟩ := ok_of_bind_ok_l hscan0
    rw [ha, bind_ok]
    have hs := ok_inj_l hret; subst hs; rfl
  rw [hscan0_x1, bind_ok]
  obtain ⟨st0, hst0, h⟩ := ok_of_bind_ok_l h
  rw [hst0, bind_ok]
  obtain ⟨⟨scan1, st1⟩, hloop, h⟩ := ok_of_bind_ok_l h
  have hloop_lift : LiftOk
      (ProverAspis.aspis_core.r0_transcript.queries_from_pairs_loop
        { start := 0#usize, «end» := 8#usize } blocks advances scan0 st0)
      (AspisX1.aspis_core.r0_transcript.queries_from_pairs_loop
        { start := 0#usize, «end» := 8#usize } blocks advances (trQueryScan scan0) st0) := by
    unfold ProverAspis.aspis_core.r0_transcript.queries_from_pairs_loop
      AspisX1.aspis_core.r0_transcript.queries_from_pairs_loop
    refine LiftOk.loop ?_ (({ start := 0#usize, «end» := 8#usize } : core.ops.range.Range Usize), scan0) ⟨trivial, trivial⟩
    intro ⟨iter, sc⟩ _
    unfold ProverAspis.aspis_core.r0_transcript.queries_from_pairs_loop.body
      AspisX1.aspis_core.r0_transcript.queries_from_pairs_loop.body
    apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none =>
        have hst_id : mapArray id st0 = st0 := by apply array_eq_of_val_eq_l; simp [mapArray_val]
        intro p hp
        have heq := ok_inj_l hp; subst heq
        refine ⟨?_, trivial, fun _ _ => trivial⟩
        show ok (done (trQueryScan sc, st0)) = ok (done (trQueryScan sc, mapArray id st0))
        rw [hst_id]
    | some k =>
        apply LiftOkWith.bind_eq; intro blk
        apply LiftOkWith.bind (pa_query_scan_scan_lift sc blk)
        intro ⟨b, sc1⟩ _
        apply LiftOkWith.ite
        · intro _
          apply LiftOkWith.bind_eq; intro st'
          have hst_id : mapArray id st' = st' := by apply array_eq_of_val_eq_l; simp [mapArray_val]
          intro p hp
          have heq := ok_inj_l hp; subst heq
          refine ⟨?_, trivial, fun _ _ => trivial⟩
          show ok (done (trQueryScan sc1, st')) = ok (done (trQueryScan sc1, mapArray id st'))
          rw [hst_id]
        · intro _
          exact LiftOkWith.ok (a := cont (iter1, sc1)) ⟨trivial, trivial⟩
  have hloop_x1 := (hloop_lift (scan1, st1) hloop).1
  have hst1_id : mapArray id st1 = st1 := by apply array_eq_of_val_eq_l; simp [mapArray_val]
  have hloop_x1' : AspisX1.aspis_core.r0_transcript.queries_from_pairs_loop
      { start := 0#usize, «end» := 8#usize } blocks advances (trQueryScan scan0) st0 =
      ok (trQueryScan scan1, st1) := by
    simpa [HasTr.tr, hst1_id] using hloop_x1
  rw [hloop_x1', bind_ok, let_prod2_eq]
  obtain ⟨r, hr, h⟩ := ok_of_bind_ok_l h
  cases r with
  | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
  | Ok q' =>
      have hr_x1 : AspisX1.aspis_core.r0_transcript.QueryScan.finish (trQueryScan scan1) = ok (.Ok q') := by
        unfold ProverAspis.aspis_core.r0_transcript.QueryScan.finish at hr
        unfold AspisX1.aspis_core.r0_transcript.QueryScan.finish trQueryScan
        dsimp only
        rw [← hqc]
        split at hr
        · rename_i hc
          rw [ite_eq_left hc]
          have hqeq : scan1.accepted = q' := by have := ok_inj_l hr; injection this
          rw [hqeq]
        · simp at hr
      rw [hr_x1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h ⊢
      have hp : (q', st1) = (q, st) := by have := ok_inj_l h; injection this
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      rfl

theorem pa_transcript_queries_ok_implies_x1 {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8)
    (q : Array U32 22#usize) (t_out : ProverAspis.transcript.Transcript H1)
    (hpa : ProverAspis.transcript.Transcript.queries d1 t row payload = ok (.Ok q, t_out)) :
    AspisX1.aspis_r1_cost_probe.transcript.Transcript.queries d2 (trTranscript h2 t) row payload =
      ok (.Ok q, trTranscript h2 t_out) ∧
    t_out.hash = h1 := by
  unfold ProverAspis.transcript.Transcript.queries at hpa
  unfold AspisX1.aspis_r1_cost_probe.transcript.Transcript.queries
  obtain ⟨t1, ht1, hpa⟩ := ok_of_bind_ok_l hpa
  obtain ⟨ht1_x1, ht1_h⟩ := transcript_absorb_lift d1 d2 h1 h2 hd t ht row payload t1 ht1
  rw [ht1_x1, bind_ok]
  dsimp only [trTranscript]
  rw [ht1_h] at hpa
  simp only [Aeneas.Std.lift, bind_ok, ← hd.digest_eq] at hpa ⊢
  -- Peel all 39 identical prefix binds (16 digests + 1 index_mut + 8 index + 14 updates)
  iterate 39 first
    | (obtain ⟨⟨_, _⟩, hx, hpa⟩ := ok_of_bind_ok_l hpa; simp only [hx, bind_ok] at ⊢; rw [let_prod2_eq] at hpa ⊢)
    | (obtain ⟨_, hx, hpa⟩ := ok_of_bind_ok_l hpa; simp only [hx, bind_ok] at ⊢)
  obtain ⟨r, hr, hpa⟩ := ok_of_bind_ok_l hpa
  cases r with
  | Err _ =>
      simp [core.result.Result.map_err,
        ProverAspis.transcript.Transcript.queries.closure.Insts.CoreOpsFunctionFnOnceTupleQuerySampleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hpa
  | Ok val =>
      rcases val with ⟨q', state7⟩
      rw [pa_queries_from_pairs_ok_eq _ _ q' state7 hr, bind_ok]
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        ProverAspis.trace.value, AspisX1.aspis_r1_cost_probe.trace.value, bind_ok] at hpa ⊢
      rw [let_prod2_eq] at hpa ⊢
      iterate 22 (
        obtain ⟨u, hu, hpa⟩ := ok_of_bind_ok_l hpa; rw [hu, bind_ok];
        obtain ⟨we, hwe, hpa⟩ := ok_of_bind_ok_l hpa;
        rw [pa_wide_from_m31_ok_eq u we hwe, bind_ok])
      have heq := ok_inj_l hpa
      have hq : q' = q := by injection heq with h1 _; injection h1
      have hto : ({ state := state7, hash := h1 } : ProverAspis.transcript.Transcript H1) = t_out := by
        injection heq
      subst hq; subst hto
      exact ⟨rfl, rfl⟩

/-! ## Section 4: `weights.field`, `verifier.second_alpha`, `prepared_claim*` -/

theorem pa_weights_field_lift (bytes : Slice U8) (i : Usize) :
    LiftOk (ProverAspis.weights.field bytes i)
      (AspisX1.aspis_r1_cost_probe.weights.field bytes i) := by
  unfold ProverAspis.weights.field AspisX1.aspis_r1_cost_probe.weights.field
  simp only [Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.bind_eq; intro s
  apply LiftOkWith.bind (wide_from_le_bytes_lift s)
  intro o ho
  cases o with
  | none =>
      intro w hw; simp [core.option.Option.unwrap] at hw
  | some w0 =>
      intro w hw
      simp only [core.option.Option.unwrap, HasTr.tr, Option.map] at hw ⊢
      have heq := ok_inj_l hw; subst heq
      exact ⟨rfl, ho⟩

theorem pa_second_alpha_lift {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (v : ProverAspis.verifier.View) :
    LiftOkWith (fun p => (trWideExact p.1, trTranscript h2 p.2))
      (fun p => CanonWide p.1 ∧ p.2.hash = h1)
      (ProverAspis.verifier.second_alpha d1 t v)
      (AspisX1.aspis_r1_cost_probe.verifier.second_alpha d2 (trTranscript h2 t) (trView v)) := by
  unfold ProverAspis.verifier.second_alpha AspisX1.aspis_r1_cost_probe.verifier.second_alpha
  dsimp only [trView]
  rw [← eq_Variant_folds]
  apply LiftOkWith.bind_eq; intro i
  apply LiftOkWith.ite
  · intro _
    simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.bind_eq; intro a
    apply LiftOkWith.bind_eq; intro b1
    apply LiftOkWith.bind_eq; intro b2
    exact pa_transcript_scalar_lift hd t ht 30#u8 (alloc.vec.Vec.deref b2) false
  · intro _
    intro p hp
    have heq := ok_inj_l hp; subst heq
    refine ⟨?_, canon_wide_zero, ht⟩
    apply congrArg ok
    exact Prod.ext trWideExact_zero_w.symm rfl

private theorem pa_prepared_claim_dot_lift {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h2 : H2}
    (sem : ProverAspis.r1_semantic.Verified H1)
    (y1 : Slice U8)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (point : Usize) :
    LiftOkWith
      (mapCoreResult trWideExact trError)
      (fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
      (ProverAspis.verifier.prepared_claim_dot d1 sem y1 g point)
      (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot d2 (trVerified h2 sem) y1
        (mapArray trWideExact g) point) := by
  unfold ProverAspis.verifier.prepared_claim_dot
    AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot
  apply LiftOkWith.bind pa_eby_new_lift
  intro dot0 _
  have hloop : ∀ (iter : core.ops.range.Range Usize) (s : ProverAspis.r1_semantic.Verified H1)
      (dot : ProverAspis.fast_pairing.EbyKDot),
      LiftOkWith
        (mapCoreResult trWideExact trError)
        (fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
        (ProverAspis.verifier.prepared_claim_dot_loop d1 iter s y1 g point dot)
        (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot_loop d2 iter (trVerified h2 s) y1
          (mapArray trWideExact g) point (trEbyKDot dot)) := by
    intro iter s dot
    unfold ProverAspis.verifier.prepared_claim_dot_loop
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot_loop
    refine LiftOkWith.loop
      (trS := fun p : core.ops.range.Range Usize × ProverAspis.r1_semantic.Verified H1 × ProverAspis.fast_pairing.EbyKDot =>
        (p.1, trVerified h2 p.2.1, trEbyKDot p.2.2))
      (PS := fun _ => True)
      (trR := mapCoreResult trWideExact trError)
      (PR := fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
      ?_ (iter, s, dot) trivial
    intro ⟨it, sv, dt⟩ _
    unfold ProverAspis.verifier.prepared_claim_dot_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot_loop.body
    apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
    cases o with
    | none =>
        apply LiftOkWith.bind (pa_eby_finish_lift dt)
        intro we hwe
        intro cf hcf
        have heq := ok_inj_l hcf; subst heq
        exact ⟨rfl, hwe⟩
    | some l =>
        have hsc : LiftOkWith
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
          have hmatch : LiftOkWith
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
                obtain ⟨q, hq, hret⟩ := ok_of_bind_ok_l hp
                have hqx := pa_array_index_mapArray trQM31 sv.extra l q hq
                rw [hqx, bind_ok]
                have heq := ok_inj_l hret; subst heq; exact ⟨rfl, trivial⟩
            | 4 =>
                intro p hp
                obtain ⟨q, hq, hret⟩ := ok_of_bind_ok_l hp
                have hqx := pa_array_index_mapArray trQM31 sv.before_z1 l q hq
                rw [hqx, bind_ok]
                have heq := ok_inj_l hret; subst heq; exact ⟨rfl, trivial⟩
            | 0 | 1 | 2 | _ + 5 =>
                intro p hp
                obtain ⟨we, hwe, hp⟩ := ok_of_bind_ok_l hp
                rw [(pa_weights_field_lift y1 l we hwe).1, bind_ok]
                unfold ProverAspis.aspis_core.field.wide_exact.WideExact.impl.c0 at hp
                unfold AspisX1.aspis_core.field.wide_exact.WideExact.impl.c0
                simp only [bind_ok] at hp ⊢
                have heq := ok_inj_l hp; subst heq; exact ⟨rfl, trivial⟩
          split_ifs
          · intro p hp
            obtain ⟨a, ha, hp⟩ := ok_of_bind_ok_l hp
            obtain ⟨q, hq, hp⟩ := ok_of_bind_ok_l hp
            dsimp only [trVerified]
            rw [pa_array_index_mapArray (mapArray trQM31) sv.claims point a ha, bind_ok]
            rw [pa_array_index_mapArray trQM31 a l q hq, bind_ok]
            have heq := ok_inj_l hp; subst heq; exact ⟨rfl, trivial⟩
          · apply LiftOkWith.bind hmatch
            intro ⟨v, q⟩ _; intro p hp; have heq := ok_inj_l hp; subst heq; exact ⟨rfl, trivial⟩
          · apply LiftOkWith.bind hmatch
            intro ⟨v, q⟩ _; intro p hp; have heq := ok_inj_l hp; subst heq; exact ⟨rfl, trivial⟩
        apply LiftOkWith.bind hsc
        intro ⟨sv1, it2, scalar⟩ _
        intro cf hcf
        rw [let_prod3_eq]
        obtain ⟨we, hwe, hcf⟩ := ok_of_bind_ok_l hcf
        rw [pa_array_index_mapArray trWideExact g l we hwe, bind_ok]
        obtain ⟨⟨r, dt1⟩, hr, hcf⟩ := ok_of_bind_ok_l hcf
        have hr_x1 := (pa_eby_push_lift dt we scalar (r, dt1) hr).1
        dsimp only [HasTr.tr] at hr_x1
        rw [hr_x1, bind_ok]
        rw [let_prod2_eq] at hcf ⊢
        cases r with
        | Ok u =>
            simp only [mapCoreResult, id, core.result.Result.map_err,
              core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok] at hcf ⊢
            have heq := ok_inj_l hcf; subst heq
            exact ⟨rfl, trivial⟩
        | Err e =>
            simp only [mapCoreResult, id, core.result.Result.map_err,
              ProverAspis.verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once,
              AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok, bind_tc_ok] at hcf ⊢
            have heq := ok_inj_l hcf; subst heq
            exact ⟨rfl, trivial⟩
  exact hloop { start := 0#usize, «end» := 29#usize } sem dot0

private theorem pa_prepared_claim_sum_lift
    (k : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize) (hk : HasCanon.canon k)
    (parts : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize) (hp : HasCanon.canon parts) :
    LiftOk (ProverAspis.verifier.prepared_claim_sum k parts)
      (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_sum (mapArray trWideExact k) (mapArray trWideExact parts)) := by
  unfold ProverAspis.verifier.prepared_claim_sum AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_sum
  have hloop : LiftOk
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
    refine LiftOk.loop ?_ (({ start := 0#usize, «end» := 7#usize } : core.ops.range.Range Usize),
      ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) ⟨trivial, canon_wide_zero⟩
    intro ⟨iter, claim⟩ ⟨_, hcl⟩
    unfold ProverAspis.verifier.prepared_claim_sum_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_sum_loop.body
    apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
    cases o with
    | none => exact LiftOkWith.ok (a := done claim) hcl
    | some i =>
        apply LiftOkWith.bind (LiftOk.array_index_usize parts i hp); intro we hwe
        simp only [ProverAspis.trace.value, AspisX1.aspis_r1_cost_probe.trace.value, bind_ok]
        apply LiftOkWith.bind (LiftOk.array_index_usize k i hk); intro we1 hwe1
        apply LiftOkWith.bind (wide_mul_lift we1 we hwe1 hwe); intro we2 hwe2
        apply LiftOkWith.bind (wide_add_lift claim we2 hcl hwe2); intro claim1 hcl1
        exact LiftOkWith.ok (a := cont (iter1, claim1)) ⟨trivial, hcl1⟩
  apply LiftOkWith.bind hloop
  intro claim hcl
  simp only [ProverAspis.trace.value, AspisX1.aspis_r1_cost_probe.trace.value, bind_ok]
  exact LiftOkWith.ok (a := claim) hcl

theorem pa_prepared_claim_ok_implies_x1 {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h2 : H2}
    (sem : ProverAspis.r1_semantic.Verified H1)
    (y1 : Slice U8)
    (inactive : ProverAspis.aspis_core.field.wide_exact.WideExact) (hin : CanonWide inactive)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize) (hg : HasCanon.canon g)
    (kappa : ProverAspis.aspis_core.field.wide_exact.WideExact) (hkap : CanonWide kappa)
    (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (hpa : ProverAspis.verifier.prepared_claim d1 sem y1 inactive g kappa = ok (.Ok w)) :
    AspisX1.aspis_r1_cost_probe.verifier.prepared_claim d2 (trVerified h2 sem) y1
      (trWideExact inactive) (mapArray trWideExact g) (trWideExact kappa) = ok (.Ok (trWideExact w)) ∧
    CanonWide w := by
  unfold ProverAspis.verifier.prepared_claim at hpa
  unfold AspisX1.aspis_r1_cost_probe.verifier.prepared_claim
  obtain ⟨k, hk, hpa⟩ := ok_of_bind_ok_l hpa
  obtain ⟨hk_x1, hk_c⟩ := pa_weights_powers_lift 7#usize kappa hkap k hk
  dsimp only [HasTr.tr] at hk_x1
  rw [hk_x1, bind_ok]
  dsimp only at hpa ⊢
  obtain ⟨a0, ha0, hpa⟩ := ok_of_bind_ok_l hpa
  have hrep : mapArray trWideExact (Array.repeat 7#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) =
      Array.repeat 7#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
    rw [mapArray_repeat, trWideExact_zero_w]
  obtain ⟨ha0_x1, ha0_c⟩ := LiftOk.array_update
    (Array.repeat 7#usize ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO) 0#usize inactive
    (canon_array_repeat canon_wide_zero) hin a0 ha0
  dsimp only [HasTr.tr] at ha0_x1
  rw [hrep] at ha0_x1
  rw [ha0_x1, bind_ok]
  have hloop : ∀ (iter : core.ops.range.Range Usize)
      (parts : Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize),
      HasCanon.canon parts →
      LiftOkWith
        (mapCoreResult trWideExact trError)
        (fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
        (ProverAspis.verifier.prepared_claim_loop d1 iter sem y1 g k parts)
        (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_loop d2 iter (trVerified h2 sem) y1
          (mapArray trWideExact g) (mapArray trWideExact k) (mapArray trWideExact parts)) := by
    intro iter parts hparts
    unfold ProverAspis.verifier.prepared_claim_loop
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_loop
    refine LiftOkWith.loop
      (trS := fun p : core.ops.range.Range Usize × Array ProverAspis.aspis_core.field.wide_exact.WideExact 7#usize =>
        (p.1, mapArray trWideExact p.2))
      (PS := fun p => HasCanon.canon p.2)
      (trR := mapCoreResult trWideExact trError)
      (PR := fun r => match r with | core.result.Result.Ok w => CanonWide w | core.result.Result.Err _ => True)
      ?_ (iter, parts) hparts
    intro ⟨it, ps⟩ hps
    unfold ProverAspis.verifier.prepared_claim_loop.body
      AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_loop.body
    apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
    cases o with
    | none =>
        apply LiftOkWith.bind (pa_prepared_claim_sum_lift k hk_c ps hps)
        intro we hwe
        intro cf hcf
        have heq := ok_inj_l hcf; subst heq
        exact ⟨rfl, hwe⟩
    | some point =>
        intro cf hcf
        rw [let_prod2_eq]
        change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.verifier.prepared_claim_dot d2 (trVerified h2 sem) y1
          (mapArray trWideExact g) point) _ = _ ∧ _
        obtain ⟨r, hr, hcf⟩ := ok_of_bind_ok_l hcf
        obtain ⟨hr_x1, hr_c⟩ := pa_prepared_claim_dot_lift (h2 := h2) sem y1 g point r hr
        rw [hr_x1, bind_ok]
        cases r with
        | Err e =>
            simp only [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok, bind_tc_ok] at hcf ⊢
            have heq := ok_inj_l hcf; subst heq
            exact ⟨rfl, trivial⟩
        | Ok val =>
            simp only [mapCoreResult, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
              bind_tc_ok, Aeneas.Std.lift] at hcf ⊢
            obtain ⟨a1, ha1, hcf⟩ := ok_of_bind_ok_l hcf
            obtain ⟨ha1_x1, ha1_c⟩ := LiftOk.array_update ps (Std.Usize.wrapping_add point 1#usize) val hps hr_c a1 ha1
            dsimp only [HasTr.tr] at ha1_x1
            rw [ha1_x1, bind_ok]
            have heq := ok_inj_l hcf; subst heq
            exact ⟨rfl, ha1_c⟩
  exact hloop { start := 0#usize, «end» := 6#usize } a0 ha0_c (.Ok w) hpa

/-! ## Section 5: `verifier.Prepared.new` and `verifier.candidate.one_tx.prepare_packed` -/

theorem pa_prepared_new_ok_implies_x1 {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (sem : ProverAspis.r1_semantic.Verified H1)
    (hsem_c : CanonVerified sem) (hsem_h : sem.transcript.hash = h1)
    (v : ProverAspis.verifier.View) (hv_c : CanonWide v.inactive)
    (g : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (val : ProverAspis.verifier.Prepared)
    (g1 : Array ProverAspis.aspis_core.field.wide_exact.WideExact 29#usize)
    (hpa : ProverAspis.verifier.Prepared.new d1 sem v h1 g = ok (.Ok val, g1)) :
    AspisX1.aspis_r1_cost_probe.verifier.Prepared.new d2 (trVerified h2 sem) (trView v) h2
      (mapArray trWideExact g) = ok (.Ok (trPrepared val), mapArray trWideExact g1) ∧
    CanonPrepared val ∧ HasCanon.canon g1 := by
  unfold ProverAspis.verifier.Prepared.new at hpa
  unfold AspisX1.aspis_r1_cost_probe.verifier.Prepared.new
  simp only [ProverAspis.r1_wire.SemanticTranscript.impl.state,
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state,
    trVerified, trView, trSemanticTranscript, bind_ok] at hpa ⊢
  obtain ⟨t, ht, hpa⟩ := ok_of_bind_ok_l hpa
  obtain ⟨ht_x1, ht_h⟩ := pa_transcript_new_lift hd sem.transcript.state v.variant t ht
  rw [ht_x1, bind_ok]
  obtain ⟨⟨gamma, t1⟩, hgam, hpa⟩ := ok_of_bind_ok_l hpa
  obtain ⟨hgam_x1, hgam_c, ht1_h⟩ := pa_transcript_scalar_lift hd t ht_h 27#u8 v.y1 true (gamma, t1) hgam
  dsimp only at hgam_x1
  rw [hgam_x1, bind_ok, let_prod2_eq]
  obtain ⟨a1, ha1, hpa⟩ := ok_of_bind_ok_l hpa
  rw [← pa_wide_to_le_bytes_eq_x1, ha1, bind_ok]
  simp only [Aeneas.Std.lift, bind_ok] at hpa ⊢
  obtain ⟨⟨kappa, t2⟩, hkap, hpa⟩ := ok_of_bind_ok_l hpa
  obtain ⟨hkap_x1, hkap_c, ht2_h⟩ := pa_transcript_scalar_lift hd t1 ht1_h 28#u8 (Array.to_slice a1) false (kappa, t2) hkap
  dsimp only at hkap_x1
  rw [hkap_x1, bind_ok, let_prod2_eq]
  obtain ⟨⟨alpha0, t3⟩, ha0, hpa⟩ := ok_of_bind_ok_l hpa
  obtain ⟨ha0_x1, ha0_c, ht3_h⟩ := pa_transcript_scalar_lift hd t2 ht2_h 29#u8 v.round0 false (alpha0, t3) ha0
  dsimp only at ha0_x1
  rw [ha0_x1, bind_ok, let_prod2_eq]
  obtain ⟨⟨we, t4⟩, hwe, hpa⟩ := ok_of_bind_ok_l hpa
  obtain ⟨hwe_x1, hwe_c, ht4_h⟩ := pa_second_alpha_lift hd t3 ht3_h v (we, t4) hwe
  dsimp only [trView] at hwe_x1
  rw [hwe_x1, bind_ok, let_prod2_eq]
  obtain ⟨flds, hflds, hpa⟩ := ok_of_bind_ok_l hpa
  rw [← eq_Variant_folds, hflds, bind_ok]
  have hbranch : ∀ (qrow : U8),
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
          ok (r1, g)) = ok (.Ok val, g1) →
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
          ok (r1, mapArray trWideExact g)) = ok (.Ok (trPrepared val), mapArray trWideExact g1) ∧
      CanonPrepared val ∧ HasCanon.canon g1 := by
    intro qrow hb
    obtain ⟨⟨r, t5⟩, hr, hb⟩ := ok_of_bind_ok_l hb
    cases r with
    | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hb
    | Ok q =>
        obtain ⟨hr_x1, ht5_h⟩ := pa_transcript_queries_ok_implies_x1 hd t4 ht4_h qrow v.final_message q t5 hr
        rw [hr_x1, bind_ok]
        rw [let_prod_branch_ok_k] at hb ⊢
        change Aeneas.Std.bind (ProverAspis.transcript.Transcript.scalar_k d1 t5 _ _) _ = _ at hb
        change Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k d2 (trTranscript h2 t5) _ _) _ = _ ∧ _
        obtain ⟨⟨rho, t6⟩, hrho, hb⟩ := ok_of_bind_ok_l hb
        obtain ⟨hrho_x1, hrho_c, _⟩ := transcript_scalar_k_lift d1 d2 h1 h2 hd t5 ht5_h
          (Std.U8.wrapping_add qrow 1#u8) (Array.to_slice (Std.Array.empty Std.U8)) (rho, t6) hrho
        dsimp only at hrho_x1
        rw [hrho_x1, bind_ok, let_prod2_eq]
        obtain ⟨g1', hg1', hb⟩ := ok_of_bind_ok_l hb
        obtain ⟨hg1'_x1, hg1'_c⟩ := pa_weights_powers_lift 29#usize gamma hgam_c g1' hg1'
        dsimp only [HasTr.tr] at hg1'_x1
        rw [hg1'_x1, bind_ok]
        obtain ⟨r1, hr1, hb⟩ := ok_of_bind_ok_l hb
        cases r1 with
        | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hb
        | Ok cl =>
            obtain ⟨hr1_x1, hcl_c⟩ := pa_prepared_claim_ok_implies_x1 sem v.y1 v.inactive hv_c g1' hg1'_c kappa hkap_c cl hr1
            rw [hr1_x1, bind_ok]
            rw [branch_ok_bind_k] at hb ⊢
            change ok _ = _ at hb
            change ok _ = _ ∧ _
            have heq := ok_inj_l hb
            have hval : ({
              variant := v.variant, roots := sem.roots, gamma, kappa,
              alpha := Array.make 2#usize [ alpha0, we ], rho, queries := q,
              semantic_alpha := sem.alpha, z := sem.z, claim := cl, state := t6.state
            } : ProverAspis.verifier.Prepared) = val := by
              injection heq with h1 _; injection h1
            have hg1eq : g1' = g1 := by injection heq
            subst hval; subst hg1eq
            refine ⟨?_, ?_, hg1'_c⟩
            · apply congrArg ok
              refine Prod.ext ?_ rfl
              apply congrArg core.result.Result.Ok
              unfold trPrepared trTranscript
              dsimp only
              congr 1
            · refine ⟨hgam_c, hkap_c, ?_, hrho_c, hsem_c.2.1, hsem_c.2.2.2.2.2, hcl_c⟩
              intro x hx
              change x ∈ (Array.make 2#usize [ alpha0, we ]).val at hx
              have hl : (Array.make 2#usize [ alpha0, we ]).val = [ alpha0, we ] := rfl
              rw [hl] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> assumption
  split_ifs at hpa ⊢
  · exact hbranch 31#u8 hpa
  · exact hbranch 30#u8 hpa

/-- **Stage 3 (`prepare_packed`) Cross-Emission Bridge**:
If `ProverAspis.verifier.candidate.one_tx.prepare_packed` returns `ok (.Ok val, g1)` (with
`Hook.NONE`), then `AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.prepare_packed`
returns `ok (.Ok (trPrepared val), mapArray trWideExact g1)`, with `CanonPrepared val` and
`HasCanon.canon g1`! Parameterized solely by the single algebraic leaf `hTerminal` plus
standard Rust stdlib contracts. -/
theorem pa_prepare_packed_ok_implies_x1 {H1 H2 : Type}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (hResPA : PATryReserveExactContents)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufX1 : BufTryReserveOkX1)
    (hBoxX1 : X1BoxClaims3Ok)
    (hTerminal : ∀ pub claims alpha ch out,
      HasCanon.canon claims → HasCanon.canon alpha → CanonChallenges ch →
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
        pub claims alpha ch = ok (.Ok out) →
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
        (trPublic pub) (mapArray (mapArray trQM31) claims) (mapArray trQM31 alpha) (trChallenges ch) =
        ok (.Ok (trQM31 out)) ∧
      PVQM31.CanonQM31 out)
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
  rw [← eq_compact_LOGICAL_SEMANTIC, ← eq_compact_LOGICAL_Y1_p]
  obtain ⟨i, hi, hpa⟩ := ok_of_bind_ok_l hpa; rw [hi, bind_ok]
  obtain ⟨i1, hi1, hpa⟩ := ok_of_bind_ok_l hpa; rw [hi1, bind_ok]
  simp only [Aeneas.Std.lift, bind_ok] at hpa ⊢
  have hi_eq : i = 13831#usize := ok_inj_l (hi.symm.trans pa_compact_LOGICAL_SEMANTIC_val)
  have hi1_eq : i1 = 928#usize := ok_inj_l (hi1.symm.trans pa_compact_LOGICAL_Y1_val)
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
        x1_heap_filled_u8_ok hResX1 hBufX1 (Std.Usize.wrapping_add i i1)
          (by omega) 0#u8
      have hbuf_eq : buf_x1 = buf_pa := by
        cases buf_x1 with | mk s1 =>
        cases buf_pa with | mk s2 =>
        congr 1
        exact Slice.ext s1 s2 (by simpa [alloc.vec.Vec.val] using hbuf_x1_val.trans hbuf_pa_val.symm)
      subst hbuf_eq
      rw [hbuf_x1, bind_ok]
      simp only [core.result.Result.map_err, bind_ok] at hpa ⊢
      rw [branch_ok_bind_k] at hpa ⊢
      change Aeneas.Std.bind (core.slice.Slice.split_at_mut (alloc.vec.Vec.deref_mut buf_x1).1 i) _ = _ at hpa
      change Aeneas.Std.bind (core.slice.Slice.split_at_mut (alloc.vec.Vec.deref_mut buf_x1).1 i) _ = _ ∧ _
      obtain ⟨⟨⟨semantic, y1⟩, split_back⟩, hsp, hpa⟩ := ok_of_bind_ok_l hpa
      rw [hsp, bind_ok]
      rw [let_prod2_eq, let_prod2_eq] at hpa ⊢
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
            simpa [HasTr.tr, mapCoreResult, mapSlice_id] using this
          rw [hr2_x1, bind_ok]
          rw [let_prod_branch_ok_k] at hpa ⊢; dsimp only at hpa ⊢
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
                simpa [HasTr.tr, mapCoreResult, mapSlice_id] using this
              rw [hr3_x1, bind_ok]
              rw [let_prod_branch_ok_k] at hpa ⊢; dsimp only at hpa ⊢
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
                  rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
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
                        pa_r1_semantic_verify_unobserved_ok_implies_x1 hd hResX1 hSmallX1 hBoxX1
                          hTerminal pub v.semantic sem hr5
                      dsimp only [trView] at hr5_x1 ⊢
                      rw [hr5_x1, bind_ok]
                      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
                        ProverAspis.verifier.candidate.one_tx.Hook.note,
                        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note, bind_ok] at hpa ⊢
                      exact pa_prepared_new_ok_implies_x1 hd sem hsem_c hsem_h v hv_c g val g1 hpa

#print axioms pa_prepare_packed_ok_implies_x1

end CpLink.VerifyBridge
