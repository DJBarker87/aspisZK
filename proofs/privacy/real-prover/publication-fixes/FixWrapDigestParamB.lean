import FixWrapDigestParamA

/-!
# FixWrapDigestParamB — Unconditional `Digest32` Parametricity (Part B: Defs 56–89 + Retrying)

Proves `Digest32` parametricity for `r1_wire.SemanticTranscript`, `host_sumcheck`,
`host_semantic`, `prover.Backend`, `transcript.Transcript`, `prover.prove_from_semantics`,
`prover.prove_masked_with_attempt`, `prover.prove_masked_attempt_timed_with_digest`,
and joint `(Digest32, AttemptSecretsProvider)` parametricity for
`prover.retry_attempt` and `prover.prove_masked_retrying_from_timed_with_digest`.
Zero new axioms, zero sorry.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

noncomputable section
namespace PTOP.R2L.FixWrap

open Aeneas Aeneas.Std Result ControlFlow ProverAspis

/-! ## Generic `Result` / `from_residual` / CCPO helpers -/

def mapCoreResult {α β E : Type} (f : α → β) :
    core.result.Result α E → core.result.Result β E
  | .Ok a => .Ok (f a)
  | .Err e => .Err e

@[simp] theorem mapCoreResult_ok {α β E : Type} (f : α → β) (a : α) :
    mapCoreResult (E := E) f (.Ok a) = .Ok (f a) := rfl

@[simp] theorem mapCoreResult_err {α β E : Type} (f : α → β) (e : E) :
    mapCoreResult (E := E) f (.Err e) = .Err e := rfl

private theorem unit_eq (u : Unit) : u = () := rfl

private theorem liftSemTranscript_next_row {H : Type} (h : H) (s : r1_wire.SemanticTranscript Unit) :
    (liftSemTranscript h s).next_row = s.next_row := rfl

private theorem liftSemTranscript_state {H : Type} (h : H) (s : r1_wire.SemanticTranscript Unit) :
    (liftSemTranscript h s).state = s.state := rfl

theorem from_residual_map {α β E F : Type} (f : α → β)
    (inst : core.convert.From F E) (r : core.result.Result Never E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β inst r =
    mapRes (mapCoreResult f)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst r) := by
  cases r with
  | Ok x => cases x
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    simp only [Aeneas.Std.bind_tc_eq, mapRes_bind, mapRes_ok, mapCoreResult]

@[reducible] def mapCFRes {α β γ : Type} (f : β → γ) :
    core.ops.control_flow.ControlFlow α β → core.ops.control_flow.ControlFlow α γ
  | .Continue a => .Continue (f a)
  | .Break e => .Break e

theorem branch_mapCoreResult {α β E : Type} (f : α → β) (r : core.result.Result α E) :
    core.result.Result.Insts.CoreOpsTry.branch (mapCoreResult f r) =
    mapRes (mapCFRes f) (core.result.Result.Insts.CoreOpsTry.branch r) := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, mapCoreResult, mapCFRes, mapRes_ok]

theorem map_err_mapCoreResult {α β E F O : Type}
    (fn : core.ops.function.FnOnce O E F) (f : α → β)
    (r : core.result.Result α E) (op : O) :
    core.result.Result.map_err fn (mapCoreResult f r) op =
    mapRes (mapCoreResult f) (core.result.Result.map_err fn r op) := by
  cases r <;> simp [core.result.Result.map_err, mapCoreResult, mapRes_ok, mapRes_bind, Aeneas.Std.bind_tc_eq]

theorem eq_mapRes_ok {α β : Type} {f : α → β} {a : α} {b : β} (h : b = f a) :
    ok b = mapRes f (ok a) := by
  rw [mapRes_ok, h]

theorem eq_mapRes_ite {α β : Type} {f : α → β} {c : Prop} [Decidable c]
    {t₁ e₁ : Result β} {t₂ e₂ : Result α}
    (ht : c → t₁ = mapRes f t₂) (he : ¬c → e₁ = mapRes f e₂) :
    (if c then t₁ else e₁) = mapRes f (if c then t₂ else e₂) := by
  by_cases h : c <;> simp [h, ht, he]

theorem eq_ite_same {α : Type} {c : Prop} [Decidable c] {t₁ e₁ t₂ e₂ : α}
    (ht : c → t₁ = t₂) (he : ¬c → e₁ = e₂) :
    (if c then t₁ else e₁) = (if c then t₂ else e₂) := by
  by_cases h : c <;> simp [h, ht, he]

theorem eq_mapRes_bind_cf {α β γ δ : Type} {f : γ → δ}
    {r : Result (core.ops.control_flow.ControlFlow α β)}
    {k₁ : core.ops.control_flow.ControlFlow α β → Result δ}
    {k₂ : core.ops.control_flow.ControlFlow α β → Result γ}
    (h1 : ∀ a, k₁ (.Break a) = mapRes f (k₂ (.Break a)))
    (h2 : ∀ b, k₁ (.Continue b) = mapRes f (k₂ (.Continue b))) :
    Aeneas.Std.bind r k₁ = mapRes f (Aeneas.Std.bind r k₂) := by
  rw [mapRes_bind]; exact bind_congr_cf r k₁ (fun x => mapRes f (k₂ x)) h1 h2

theorem eq_mapRes_bind {α β γ : Type} {f : β → γ}
    {r : Result α} {k₁ : α → Result γ} {k₂ : α → Result β}
    (hk : ∀ a, k₁ a = mapRes f (k₂ a)) :
    Aeneas.Std.bind r k₁ = mapRes f (Aeneas.Std.bind r k₂) := by
  rw [mapRes_bind]; exact bind_congr_right r hk

/-- True O(1)-per-step head walker: zero `rw`, zero `simp`, pure head `apply` (`rfl` ONLY at leaves!). -/
macro "mwalk" : tactic =>
  `(tactic| (
    repeat (
      focus (
        try whnf_sides
        first
        | (apply eq_mapRes_bind_cf <;> intro _)
        | (apply bind_congr_cf <;> intro _)
        | (apply eq_mapRes_bind; intro _)
        | (apply bind_congr_right; intro _)
        | (apply eq_mapRes_ite <;> intro _)
        | (apply eq_ite_same <;> intro _)
        | (apply eq_mapRes_ok; rfl)
        | rfl))))

private theorem admissible_rel_apply4 {α β γ δ ε : Type} [Lean.Order.CCPO ε]
    (a : α) (b : β) (c : γ) (d : δ) (y : ε) :
    Lean.Order.admissible (fun f : α → β → γ → δ → ε => Lean.Order.PartialOrder.rel (f a b c d) y) := by
  refine Lean.Order.admissible_apply (fun _ (g : β → γ → δ → ε) => Lean.Order.PartialOrder.rel (g b c d) y) a ?_
  refine Lean.Order.admissible_apply (fun _ (g : γ → δ → ε) => Lean.Order.PartialOrder.rel (g c d) y) b ?_
  refine Lean.Order.admissible_apply (fun _ (g : δ → ε) => Lean.Order.PartialOrder.rel (g d) y) c ?_
  refine Lean.Order.admissible_apply (fun _ (r : ε) => Lean.Order.PartialOrder.rel r y) d ?_
  intro ch hch hle
  exact (Lean.Order.CCPO.csup_spec hch y).mpr hle

/-! ## Closure Instance Independence Lemmas (zero `Digest32` dependence) -/

private theorem semTranscript_new_closure_eq {H : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit) :
    r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError dg =
    r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError dg0 := by
  rfl

private theorem backend_c1_closure_eq {H : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit) :
    prover.CommitmentsBackend.c1.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg =
    prover.CommitmentsBackend.c1.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg0 := by
  rfl

private theorem backend_c2_closure_eq {H : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit) :
    prover.CommitmentsBackend.c2.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg =
    prover.CommitmentsBackend.c2.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg0 := by
  rfl

private theorem derive_private_salt_step_closure_eq {H : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit) :
    prover.derive_private_salt_step.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError dg =
    prover.derive_private_salt_step.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError dg0 := by
  rfl

private theorem derive_private_salts_closure_eq {H : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit) :
    prover.derive_private_salts.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError dg =
    prover.derive_private_salts.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError dg0 := by
  rfl

private theorem build_helper_closure0_eq {H T1 T2 T2' : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (fn1 : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (c1 : host_semantic.Commitments T2) (c0 : host_semantic.Commitments T2') :
    host_semantic.build_with_helper_mode.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg fn1 c1 =
    host_semantic.build_with_helper_mode.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg0 fn1 c0 := by
  rfl

private theorem build_helper_closure1_eq {H T1 T2 T2' : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (fn1 : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (c1 : host_semantic.Commitments T2) (c0 : host_semantic.Commitments T2') :
    host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError dg fn1 c1 =
    host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError dg0 fn1 c0 := by
  rfl

private theorem build_helper_closure2_eq {H T1 T2 T2' : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (fn1 : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (c1 : host_semantic.Commitments T2) (c0 : host_semantic.Commitments T2') :
    host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError dg fn1 c1 =
    host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError dg0 fn1 c0 := by
  rfl

private theorem build_helper_closure3_eq {H T1 T2 T2' : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (fn1 : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (c1 : host_semantic.Commitments T2) (c0 : host_semantic.Commitments T2') :
    host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg fn1 c1 =
    host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg0 fn1 c0 := by
  rfl

private theorem build_material_closure0_eq {H T2 T2' : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (c1 : host_semantic.Commitments T2) (c0 : host_semantic.Commitments T2') :
    host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg c1 =
    host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg0 c0 := by
  rfl

private theorem build_material_closure1_eq {H T2 T2' : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (c1 : host_semantic.Commitments T2) (c0 : host_semantic.Commitments T2') :
    host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg c1 =
    host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg0 c0 := by
  rfl

private theorem prove_from_sem_closure_eq {H C : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (ac : prover.AttemptCheck C) :
    prover.prove_from_semantics.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg ac =
    prover.prove_from_semantics.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg0 ac := by
  rfl

private theorem prove_masked_attempt_closure0_eq {H C T2 : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (ac : prover.AttemptCheck C) (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) :
    prover.prove_masked_with_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError dg ac st =
    prover.prove_masked_with_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError dg0 ac st := by
  rfl

private theorem prove_masked_attempt_closure1_eq {H C T2 : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (ac : prover.AttemptCheck C) (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) :
    prover.prove_masked_with_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1Error dg ac st =
    prover.prove_masked_with_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1Error dg0 ac st := by
  rfl

private theorem prove_masked_attempt_closure2_eq {H C T2 : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (ac : prover.AttemptCheck C) (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) :
    prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg ac st =
    prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg0 ac st := by
  rfl

private theorem prove_masked_attempt_closure3_eq {H C T2 : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (ac : prover.AttemptCheck C) (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) :
    prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg ac st =
    prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg0 ac st := by
  rfl

private theorem prove_masked_attempt_closure4_eq {H C T2 : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (ac : prover.AttemptCheck C) (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) :
    prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg ac st =
    prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg0 ac st := by
  rfl

private theorem prove_masked_attempt_closure5_eq {H C T2 : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (ac : prover.AttemptCheck C) (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) :
    prover.prove_masked_with_attempt.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError dg ac st =
    prover.prove_masked_with_attempt.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError dg0 ac st := by
  rfl

private theorem prove_masked_timed_closure_eq {H S C : Type}
    (dg : aspis_core.digest.Digest32 H) (dg0 : aspis_core.digest.Digest32 Unit)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S) (ac : prover.AttemptCheck C) :
    prover.prove_masked_attempt_timed_with_digest.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg st ac =
    prover.prove_masked_attempt_timed_with_digest.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError dg0 st ac := by
  rfl

section DigestParamB

variable {H : Type}
  (dg : aspis_core.digest.Digest32 H)
  (dg0 : aspis_core.digest.Digest32 Unit)
  (h : H)
  (hdig : ∀ parts, dg.digest h parts = dg0.digest () parts)

include hdig

/-! ## Group 4: `r1_wire.SemanticTranscript` & `host_sumcheck` (Defs 56–68) -/

theorem semTranscript_sample_block_validated_congr
    (self : r1_wire.SemanticTranscript Unit) (row : Std.U8) (framed : Slice Std.U8) :
    r1_wire.SemanticTranscript.sample_block_validated dg (liftSemTranscript h self) row framed =
    mapRes (Prod.map id (liftSemTranscript h))
      (r1_wire.SemanticTranscript.sample_block_validated dg0 self row framed) := by
  rcases self with ⟨state, ⟨⟩, next_row⟩
  unfold r1_wire.SemanticTranscript.sample_block_validated liftSemTranscript
  msimp [hdig, liftSemTranscript]

theorem semTranscript_sample_block_congr
    (self : r1_wire.SemanticTranscript Unit) (row : Std.U8) (framed : Slice Std.U8) :
    r1_wire.SemanticTranscript.sample_block dg (liftSemTranscript h self) row framed =
    mapRes (Prod.map id (liftSemTranscript h))
      (r1_wire.SemanticTranscript.sample_block dg0 self row framed) := by
  unfold r1_wire.SemanticTranscript.sample_block
  msimp [liftSemTranscript_next_row, semTranscript_sample_block_validated_congr dg dg0 h hdig]

theorem semTranscript_semantic_congr
    (self : r1_wire.SemanticTranscript Unit) (row : Std.U8) (framed : Slice Std.U8) :
    r1_wire.SemanticTranscript.semantic dg (liftSemTranscript h self) row framed =
    mapRes (Prod.map id (liftSemTranscript h))
      (r1_wire.SemanticTranscript.semantic dg0 self row framed) := by
  unfold r1_wire.SemanticTranscript.semantic
  msimp [semTranscript_sample_block_congr dg dg0 h hdig]

theorem host_semantic_scalar_congr
    (bytes : alloc.vec.Vec Std.U8) (tr : r1_wire.SemanticTranscript Unit)
    (row : Std.U8) (payload : Slice Std.U8) :
    host_semantic.semantic_scalar dg bytes (liftSemTranscript h tr) row payload =
    mapRes (fun (r, b, t) => (r, b, liftSemTranscript h t))
      (host_semantic.semantic_scalar dg0 bytes tr row payload) := by
  unfold host_semantic.semantic_scalar
  msimp [semTranscript_semantic_congr dg dg0 h hdig]

theorem host_sumcheck_finish_round_congr
    (tr : r1_wire.SemanticTranscript Unit) (output : alloc.vec.Vec Std.U8)
    (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31)
    (round : Std.U32) (values : Array aspis_core.field.QM31 28#usize) :
    host_sumcheck.finish_round dg (liftSemTranscript h tr) output point running round values =
    mapRes (fun (r, t, o, p) => (r, liftSemTranscript h t, o, p))
      (host_sumcheck.finish_round dg0 tr output point running round values) := by
  unfold host_sumcheck.finish_round
  msimp [semTranscript_semantic_congr dg dg0 h hdig]

theorem host_sumcheck_prove_folded_round_congr
    {F : Type}
    (fnMut : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (tr : r1_wire.SemanticTranscript Unit) (output : alloc.vec.Vec Std.U8)
    (tables : host_sumcheck.Folded) (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31)
    (round : Std.U32) (compose : F) :
    host_sumcheck.prove_folded_round dg fnMut (liftSemTranscript h tr) output tables columns point running round compose =
    mapRes (fun (r, t, o, tb, p, f) => (r, liftSemTranscript h t, o, tb, p, f))
      (host_sumcheck.prove_folded_round dg0 fnMut tr output tables columns point running round compose) := by
  unfold host_sumcheck.prove_folded_round
  msimp [host_sumcheck_finish_round_congr dg dg0 h hdig]

theorem host_sumcheck_prove_folded_full_loop_body_congr
    {F : Type}
    (fnMut : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (tr : r1_wire.SemanticTranscript Unit) (output : alloc.vec.Vec Std.U8)
    (compose : F) (tables : host_sumcheck.Folded)
    (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31)
    (round : Std.U32) :
    host_sumcheck.prove_sumcheck_folded_full_loop.body dg fnMut columns
      (liftSemTranscript h tr) output compose tables point running round =
    mapRes
      (mapCF
        (fun (t, o, f, tb, p, run, rd) => (liftSemTranscript h t, o, f, tb, p, run, rd))
        (fun (r, t, o, f) => (r, liftSemTranscript h t, o, f)))
      (host_sumcheck.prove_sumcheck_folded_full_loop.body dg0 fnMut columns
        tr output compose tables point running round) := by
  unfold host_sumcheck.prove_sumcheck_folded_full_loop.body
  msimp [host_sumcheck_prove_folded_round_congr dg dg0 h hdig]

theorem host_sumcheck_prove_folded_full_loop_congr
    {F : Type}
    (fnMut : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (tr : r1_wire.SemanticTranscript Unit) (output : alloc.vec.Vec Std.U8)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (compose : F) (tables : host_sumcheck.Folded)
    (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31)
    (round : Std.U32) :
    host_sumcheck.prove_sumcheck_folded_full_loop dg fnMut (liftSemTranscript h tr) output columns compose tables point running round =
    mapRes (fun (r, t, o, f) => (r, liftSemTranscript h t, o, f))
      (host_sumcheck.prove_sumcheck_folded_full_loop dg0 fnMut tr output columns compose tables point running round) := by
  unfold host_sumcheck.prove_sumcheck_folded_full_loop
  exact loop_map_congr
    (fun (t, o, f, tb, p, run, rd) =>
      host_sumcheck.prove_sumcheck_folded_full_loop.body dg fnMut columns t o f tb p run rd)
    (fun (t, o, f, tb, p, run, rd) =>
      host_sumcheck.prove_sumcheck_folded_full_loop.body dg0 fnMut columns t o f tb p run rd)
    (fun (t, o, f, tb, p, run, rd) => (liftSemTranscript h t, o, f, tb, p, run, rd))
    (fun (r, t, o, f) => (r, liftSemTranscript h t, o, f))
    (fun (r, t, o, f) => (r, forgetSemTranscript t, o, f))
    (fun ⟨_, t, _, _⟩ => by simp)
    (fun ⟨t, o, f, tb, p, run, rd⟩ =>
      host_sumcheck_prove_folded_full_loop_body_congr dg dg0 h hdig fnMut columns t o f tb p run rd)
    (tr, output, compose, tables, point, running, round)

theorem host_sumcheck_prove_folded_full_congr
    {F : Type}
    (fnMut : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (tr : r1_wire.SemanticTranscript Unit) (output : alloc.vec.Vec Std.U8)
    (initial_claim : aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) (compose : F) :
    host_sumcheck.prove_sumcheck_folded_full dg fnMut (liftSemTranscript h tr) output initial_claim columns compose =
    mapRes (fun (r, t, o, f) => (r, liftSemTranscript h t, o, f))
      (host_sumcheck.prove_sumcheck_folded_full dg0 fnMut tr output initial_claim columns compose) := by
  unfold host_sumcheck.prove_sumcheck_folded_full
  msimp [host_sumcheck_prove_folded_full_loop_congr dg dg0 h hdig]

theorem host_sumcheck_prove_folded_congr
    {F : Type}
    (fnMut : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (tr : r1_wire.SemanticTranscript Unit) (output : alloc.vec.Vec Std.U8)
    (initial_claim : aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) (compose : F) :
    host_sumcheck.prove_sumcheck_folded dg fnMut (liftSemTranscript h tr) output initial_claim columns compose =
    mapRes (fun (r, t, o) => (r, liftSemTranscript h t, o))
      (host_sumcheck.prove_sumcheck_folded dg0 fnMut tr output initial_claim columns compose) := by
  unfold host_sumcheck.prove_sumcheck_folded
  msimp [host_sumcheck_prove_folded_full_congr dg dg0 h hdig]

theorem semTranscript_challenge_point_congr
    (self : r1_wire.SemanticTranscript Unit) (row : Std.U8) (framed : Slice Std.U8) :
    r1_wire.SemanticTranscript.challenge_reference_circle_point dg (liftSemTranscript h self) row framed =
    mapRes (Prod.map id (liftSemTranscript h))
      (r1_wire.SemanticTranscript.challenge_reference_circle_point dg0 self row framed) := by
  unfold r1_wire.SemanticTranscript.challenge_reference_circle_point
  msimp [semTranscript_sample_block_congr dg dg0 h hdig]

omit hdig in
theorem semTranscript_state_congr (self : r1_wire.SemanticTranscript Unit) :
    r1_wire.SemanticTranscript.impl.state dg (liftSemTranscript h self) =
    r1_wire.SemanticTranscript.impl.state dg0 self := by
  rfl

theorem semTranscript_new_congr
    (public_bytes : Slice Std.U8) (c1_root : Array Std.U8 32#usize) :
    r1_wire.SemanticTranscript.new dg h public_bytes c1_root =
    mapRes (mapCoreResult (liftSemTranscript h))
      (r1_wire.SemanticTranscript.new dg0 () public_bytes c1_root) := by
  unfold r1_wire.SemanticTranscript.new liftSemTranscript
  msimp [hdig, semTranscript_new_closure_eq dg dg0, from_residual_map (liftSemTranscript h), mapCoreResult]

/-! ## Group 5: `host_semantic` & `prover.Backend` (Defs 69–73) -/

theorem host_semantic_build_with_helper_mode_congr
    {T1 T2 T2' : Type}
    (fn1 : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (c1 : host_semantic.Commitments T2)
    (c0 : host_semantic.Commitments T2')
    (liftT2 : T2' → T2)
    (hc1 : ∀ t cols, c1.c1 (liftT2 t) cols = mapRes (Prod.map id liftT2) (c0.c1 t cols))
    (hc2 : ∀ t cols, c1.c2 (liftT2 t) cols = mapRes (Prod.map id liftT2) (c0.c2 t cols))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1_cols : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g h1_padding : Array aspis_core.field.QM31 1024#usize)
    (helper : T1) (commitments : T2') (variant : transport.Variant) :
    host_semantic.build_with_helper_mode dg fn1 c1 «public» c1_cols d g h1_padding helper (liftT2 commitments) h variant =
    mapRes (Prod.map (mapCoreResult (liftBuiltSem h)) liftT2)
      (host_semantic.build_with_helper_mode dg0 fn1 c0 «public» c1_cols d g h1_padding helper commitments () variant) := by
  unfold host_semantic.build_with_helper_mode liftBuiltSem
  simp +zetaHave only [Aeneas.Std.bind_tc_eq, mapRes_bind, bind_mapRes, mapRes_ok,
    mapRes_ite, Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, prod_casesOn_eq,
    Prod.map, id,
    hc1, hc2,
    build_helper_closure0_eq dg dg0 fn1 c1 c0,
    build_helper_closure1_eq dg dg0 fn1 c1 c0,
    build_helper_closure2_eq dg dg0 fn1 c1 c0,
    build_helper_closure3_eq dg dg0 fn1 c1 c0,
    semTranscript_new_congr dg dg0 h hdig,
    branch_mapCoreResult,
    from_residual_map (liftBuiltSem h),
    mapCoreResult_ok, mapCoreResult_err]
  mwalk
  all_goals (
    try simp +zetaHave only [Aeneas.Std.bind_tc_eq, mapRes_bind, bind_mapRes, mapRes_ok,
      mapRes_ite, Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, prod_casesOn_eq,
      Prod.map, id, mapCFRes,
      host_semantic_scalar_congr dg dg0 h hdig,
      from_residual_map (liftBuiltSem h),
      mapCoreResult_ok, mapCoreResult_err]
    mwalk
    all_goals (
      try simp only [mapRes_ok, Prod.map, mapCoreResult_err]
      try whnf_sides
      try dsimp only [host_semantic.build_with_helper_mode.closure_3]
      try rw [host_sumcheck_prove_folded_congr dg dg0 h hdig
        (F := aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public ×
          aspis_core.state_only_prefix.r0.Challenges × aspis_core.field.QM31 ×
          Array aspis_core.field.QM31 1024#usize)
        (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg0 fn1 c0)]
      try simp +zetaHave only [Aeneas.Std.bind_tc_eq, mapRes_bind, bind_mapRes, mapRes_ok,
        mapRes_ite, Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, prod_casesOn_eq,
        Prod.map, id,
        semTranscript_state_congr dg dg0 h,
        semTranscript_challenge_point_congr dg dg0 h hdig,
        from_residual_map (liftBuiltSem h),
        mapCoreResult_ok, mapCoreResult_err]
      try mwalk))

theorem host_semantic_build_with_material_congr
    {T2 T2' : Type}
    (c1 : host_semantic.Commitments T2)
    (c0 : host_semantic.Commitments T2')
    (liftT2 : T2' → T2)
    (hc1 : ∀ t cols, c1.c1 (liftT2 t) cols = mapRes (Prod.map id liftT2) (c0.c1 t cols))
    (hc2 : ∀ t cols, c1.c2 (liftT2 t) cols = mapRes (Prod.map id liftT2) (c0.c2 t cols))
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (noised_semantic_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d g h1_padding : Array aspis_core.field.QM31 1024#usize)
    (commitments : T2') (variant : transport.Variant) :
    host_semantic.build_with_material dg c1 «public» compiled noised_semantic_c1 mask_only d g h1_padding (liftT2 commitments) h variant =
    mapRes (Prod.map (mapCoreResult (liftBuiltSem h)) liftT2)
      (host_semantic.build_with_material dg0 c0 «public» compiled noised_semantic_c1 mask_only d g h1_padding commitments () variant) := by
  unfold host_semantic.build_with_material
  rw [build_material_closure0_eq dg dg0 c1 c0, build_material_closure1_eq dg dg0 c1 c0]
  simp +zetaHave only [Aeneas.Std.bind_tc_eq]
  apply eq_mapRes_bind; intro s
  apply eq_mapRes_ite <;> intro _
  · apply eq_mapRes_ok; rfl
  · apply eq_mapRes_bind; intro s1
    apply eq_mapRes_ite <;> intro _
    · apply eq_mapRes_ok; rfl
    · apply eq_mapRes_bind; intro pv
      apply eq_mapRes_bind; intro b
      apply eq_mapRes_ite <;> intro _
      · apply eq_mapRes_ok; rfl
      · apply eq_mapRes_bind; intro c1_1
        exact host_semantic_build_with_helper_mode_congr dg dg0 h hdig _ c1 c0 liftT2 hc1 hc2
          «public» c1_1 d g h1_padding (compiled, «public») commitments variant

theorem backend_commitments_c1_congr
    (self : prover.Backend Unit) (columns : Array host_semantic.Column 27#usize) :
    prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c1 dg (liftBackend h self) columns =
    mapRes (Prod.map id (liftBackend h))
      (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c1 dg0 self columns) := by
  rcases self with ⟨⟨⟩, variant, domain, messages, c1, c2, c1_salts, c2_salts⟩
  unfold prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c1 liftBackend
  msimp [commitment_new_salted_congr dg dg0 h hdig, backend_c1_closure_eq dg dg0]

theorem backend_commitments_c2_congr
    (self : prover.Backend Unit)
    (columns : Array (Array aspis_core.field.QM31 1024#usize) 2#usize) :
    prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c2 dg (liftBackend h self) columns =
    mapRes (Prod.map id (liftBackend h))
      (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c2 dg0 self columns) := by
  rcases self with ⟨⟨⟩, variant, domain, messages, c1, c2, c1_salts, c2_salts⟩
  unfold prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments.c2 liftBackend
  msimp [commitment_new_salted_congr dg dg0 h hdig, backend_c2_closure_eq dg dg0]

/-! ## Group 6: `prover` Salts, Folded Leaves & `transcript.Transcript` (Defs 74–86) -/

theorem derive_private_salt_step_congr
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (tag : Std.U8) (index : Std.U32)
    (salts : alloc.vec.Vec (Array Std.U8 32#usize)) :
    prover.derive_private_salt_step dg reserved context h tag index salts =
    prover.derive_private_salt_step dg0 reserved context () tag index salts := by
  unfold prover.derive_private_salt_step
  simp only [derive_pool_v1_leaf_salt_with_digest_congr dg dg0 h hdig,
    derive_private_salt_step_closure_eq dg dg0]

theorem derive_private_salts_loop_body_congr
    (i : Std.Usize)
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (tag : Std.U8)
    (result : core.result.Result (alloc.vec.Vec (Array Std.U8 32#usize)) verifier.Error)
    (index : Std.Usize) :
    prover.derive_private_salts_loop.body dg i reserved context h tag result index =
    prover.derive_private_salts_loop.body dg0 i reserved context () tag result index := by
  unfold prover.derive_private_salts_loop.body
  simp only [derive_private_salt_step_congr dg dg0 h hdig]

theorem derive_private_salts_loop_congr
    (i : Std.Usize)
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (tag : Std.U8)
    (result : core.result.Result (alloc.vec.Vec (Array Std.U8 32#usize)) verifier.Error)
    (index : Std.Usize) :
    prover.derive_private_salts_loop dg i reserved context h tag result index =
    prover.derive_private_salts_loop dg0 i reserved context () tag result index := by
  unfold prover.derive_private_salts_loop
  exact loop_eq_congr _ _
    (fun ⟨r, idx⟩ => derive_private_salts_loop_body_congr dg dg0 h hdig i reserved context tag r idx)
    (result, index)

theorem derive_private_salts_congr
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (tag : Std.U8) :
    prover.derive_private_salts dg reserved context h tag =
    prover.derive_private_salts dg0 reserved context () tag := by
  unfold prover.derive_private_salts
  simp only [derive_private_salts_closure_eq dg dg0,
    derive_private_salts_loop_congr dg dg0 h hdig]

theorem folded_leaves_loop0_body_congr
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts)
    (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (u : Std.Usize) :
    prover.folded_leaves_loop0.body dg h word salts leaves u =
    prover.folded_leaves_loop0.body dg0 () word salts leaves u := by
  unfold prover.folded_leaves_loop0.body
  simp only [private_leaf_hash_with_digest_congr dg dg0 h hdig]

theorem folded_leaves_loop0_congr
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts)
    (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (u : Std.Usize) :
    prover.folded_leaves_loop0 dg h word salts leaves u =
    prover.folded_leaves_loop0 dg0 () word salts leaves u := by
  unfold prover.folded_leaves_loop0
  exact loop_eq_congr _ _
    (fun ⟨l, idx⟩ => folded_leaves_loop0_body_congr dg dg0 h hdig word salts l idx)
    (leaves, u)

theorem folded_leaves_congr
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (salts : host_commitment.PrivateSalts) :
    prover.folded_leaves dg h word salts =
    prover.folded_leaves dg0 () word salts := by
  unfold prover.folded_leaves
  simp only [folded_leaves_loop0_congr dg dg0 h hdig]

theorem transcript_new_congr
    (semantic_state : Array Std.U8 32#usize) (variant : transport.Variant) :
    transcript.Transcript.new dg h semantic_state variant =
    mapRes (liftTranscript h)
      (transcript.Transcript.new dg0 () semantic_state variant) := by
  unfold transcript.Transcript.new liftTranscript
  msimp [hdig]

theorem transcript_absorb_congr
    (self : transcript.Transcript Unit) (row : Std.U8) (payload : Slice Std.U8) :
    transcript.Transcript.absorb dg (liftTranscript h self) row payload =
    mapRes (liftTranscript h)
      (transcript.Transcript.absorb dg0 self row payload) := by
  rcases self with ⟨state, ⟨⟩⟩
  unfold transcript.Transcript.absorb liftTranscript
  msimp [hdig]

theorem transcript_queries_congr
    (self : transcript.Transcript Unit) (row : Std.U8) (payload : Slice Std.U8) :
    transcript.Transcript.queries dg (liftTranscript h self) row payload =
    mapRes (Prod.map id (liftTranscript h))
      (transcript.Transcript.queries dg0 self row payload) := by
  unfold transcript.Transcript.queries
  rw [transcript_absorb_congr dg dg0 h hdig]
  simp +zetaHave only [Aeneas.Std.bind_tc_eq, mapRes_bind, bind_mapRes, mapRes_ok,
    mapRes_ite, Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, prod_casesOn_eq,
    Prod.map, id, liftTranscript, hdig, unit_eq]
  mwalk

theorem transcript_block_congr
    (self : transcript.Transcript Unit) (row : Std.U8) (payload : Slice Std.U8) :
    transcript.Transcript.block dg (liftTranscript h self) row payload =
    mapRes (Prod.map id (liftTranscript h))
      (transcript.Transcript.block dg0 self row payload) := by
  unfold transcript.Transcript.block
  rw [transcript_absorb_congr dg dg0 h hdig]
  simp +zetaHave only [Aeneas.Std.bind_tc_eq, mapRes_bind, bind_mapRes, mapRes_ok,
    Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, prod_casesOn_eq,
    Prod.map, id, liftTranscript, hdig]

theorem transcript_scalar_congr
    (self : transcript.Transcript Unit) (row : Std.U8) (payload : Slice Std.U8) (nonzero : Bool) :
    transcript.Transcript.scalar dg (liftTranscript h self) row payload nonzero =
    mapRes (Prod.map id (liftTranscript h))
      (transcript.Transcript.scalar dg0 self row payload nonzero) := by
  unfold transcript.Transcript.scalar
  msimp [transcript_block_congr dg dg0 h hdig]

theorem transcript_scalar_k_congr
    (self : transcript.Transcript Unit) (row : Std.U8) (payload : Slice Std.U8) :
    transcript.Transcript.scalar_k dg (liftTranscript h self) row payload =
    mapRes (Prod.map id (liftTranscript h))
      (transcript.Transcript.scalar_k dg0 self row payload) := by
  unfold transcript.Transcript.scalar_k
  msimp [transcript_block_congr dg dg0 h hdig]

/-! ## Group 7: Prover Entry Points (Defs 87–89) -/

theorem prove_from_semantics_congr
    {C : Type} (ac : prover.AttemptCheck C)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (variant : transport.Variant) (backend : prover.Backend Unit)
    (sem : host_semantic.BuiltSemantics Unit)
    (salts : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets ×
      aspis_core.state_only_hiding.StateOnlyHidingContext)
    (check : C) :
    prover.prove_from_semantics dg ac «public» variant h (liftBackend h backend) (liftBuiltSem h sem) salts check =
    prover.prove_from_semantics dg0 ac «public» variant () backend sem salts check := by
  rcases backend with ⟨⟨⟩, bv, bd, bm, bc1, bc2, bc1s, bc2s⟩
  rcases sem with ⟨sb, st, sch, sa, ssb, sr, scol, sz⟩
  unfold prover.prove_from_semantics liftBackend liftBuiltSem
  simp +zetaHave only [Aeneas.Std.bind_tc_eq, bind_mapRes,
    Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, prod_casesOn_eq, Prod.map, id,
    semTranscript_state_congr dg dg0 h,
    transcript_new_congr dg dg0 h hdig,
    transcript_scalar_congr dg dg0 h hdig,
    transcript_queries_congr dg dg0 h hdig,
    transcript_scalar_k_congr dg dg0 h hdig,
    prove_from_sem_closure_eq dg dg0 ac,
    derive_private_salts_congr dg dg0 h hdig,
    folded_leaves_congr dg dg0 h hdig,
    binaryTree_new_congr dg dg0 h hdig]

theorem prove_masked_with_attempt_congr
    {C T2 : Type} (ac : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (binding : Array Std.U8 32#usize)
    (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (nonce_store : T2) (check : C) :
    prover.prove_masked_with_attempt dg ac st «public» compiled variant h context binding attempt nonce_store check =
    prover.prove_masked_with_attempt dg0 ac st «public» compiled variant () context binding attempt nonce_store check := by
  unfold prover.prove_masked_with_attempt
  have hbuild :=
    fun («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
      compiled noised mask_only d g h1p (b : prover.Backend Unit) v =>
      host_semantic_build_with_material_congr dg dg0 h hdig
        (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)
        (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg0)
        (liftBackend h)
        (backend_commitments_c1_congr dg dg0 h hdig)
        (backend_commitments_c2_congr dg dg0 h hdig)
        «public» compiled noised mask_only d g h1p b v
  have hbackend : ∀ v dom msgs c1 c2 c1s c2s,
      ({ hash := h, variant := v, domain := dom, messages := msgs,
         c1 := c1, c2 := c2, c1_salts := c1s, c2_salts := c2s } : prover.Backend H) =
      liftBackend h
        { hash := (), variant := v, domain := dom, messages := msgs,
          c1 := c1, c2 := c2, c1_salts := c1s, c2_salts := c2s } :=
    fun _ _ _ _ _ _ _ => rfl
  simp +zetaHave only [Aeneas.Std.bind_tc_eq, mapRes_bind, bind_mapRes, mapRes_ok,
    mapRes_ite, Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, prod_casesOn_eq,
    Prod.map, id, map_err_mapCoreResult,
    reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest_congr dg dg0 h hdig,
    derive_pool_v1_pair_forest_zero_factor_d_with_digest_congr dg dg0 h hdig,
    derive_private_salts_congr dg dg0 h hdig,
    prove_masked_attempt_closure0_eq dg dg0 ac st,
    prove_masked_attempt_closure1_eq dg dg0 ac st,
    prove_masked_attempt_closure2_eq dg dg0 ac st,
    prove_masked_attempt_closure3_eq dg dg0 ac st,
    prove_masked_attempt_closure4_eq dg dg0 ac st,
    prove_masked_attempt_closure5_eq dg dg0 ac st,
    hbackend, hbuild, branch_mapCoreResult, mapCoreResult_ok, mapCoreResult_err]
  mwalk
  all_goals (
    try dsimp only [mapCFRes]
    try whnf_sides
    try rw [prove_from_semantics_congr dg dg0 h hdig]
    mwalk)

theorem prove_masked_attempt_timed_with_digest_congr
    {S C : Type}
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (ac : prover.AttemptCheck C)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant)
    (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (nonce_store : S) (check : C) :
    prover.prove_masked_attempt_timed_with_digest dg st ac «public» compiled variant h attempt nonce_store check =
    prover.prove_masked_attempt_timed_with_digest dg0 st ac «public» compiled variant () attempt nonce_store check := by
  unfold prover.prove_masked_attempt_timed_with_digest
  simp only [prove_masked_timed_closure_eq dg dg0 st ac, hdig,
    prove_masked_with_attempt_congr dg dg0 h hdig]

/-! ## Group 8: Joint `(Digest32, AttemptSecretsProvider)` Parametricity for Retrying -/

theorem retry_attempt_congr
    {P1 P2 S C : Type}
    (prov1 : prover.AttemptSecretsProvider P1)
    (prov2 : prover.AttemptSecretsProvider P2)
    (liftP : P2 → P1) (forgetP : P1 → P2)
    (hinv : ∀ p, forgetP (liftP p) = p)
    (hprov : ∀ p k, prov1.attempt_secrets (liftP p) k =
      mapRes (Prod.map id liftP) (prov2.attempt_secrets p k))
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (ac : prover.AttemptCheck C)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant)
    (nonce_store : S) (provider : P2) (k : Std.Usize) (check : C) :
    prover.retry_attempt dg prov1 st ac «public» compiled variant h nonce_store (liftP provider) k check =
    mapRes (fun (r, s, p, c) => (r, s, liftP p, c))
      (prover.retry_attempt dg0 prov2 st ac «public» compiled variant () nonce_store provider k check) := by
  refine eq_mapRes_of_le
    (fun (x : (core.result.Result prover.RetriedProof verifier.Error) × S × P2 × C) =>
      (x.1, x.2.1, liftP x.2.2.1, x.2.2.2))
    (fun (x : (core.result.Result prover.RetriedProof verifier.Error) × S × P1 × C) =>
      (x.1, x.2.1, forgetP x.2.2.1, x.2.2.2)) _ _ ?_ ?_
  · have h1 : ∀ s0 p0 k0 c0,
        Lean.Order.PartialOrder.rel
          (prover.retry_attempt dg prov1 st ac «public» compiled variant h s0 (liftP p0) k0 c0)
          (mapRes (fun (r, s, p, c) => (r, s, liftP p, c))
            (prover.retry_attempt dg0 prov2 st ac «public» compiled variant () s0 p0 k0 c0)) := by
      refine prover.retry_attempt.fixpoint_induct dg prov1 st ac «public» compiled variant h
        (motive := fun f => ∀ s0 p0 k0 c0,
          Lean.Order.PartialOrder.rel (f s0 (liftP p0) k0 c0)
            (mapRes (fun (r, s, p, c) => (r, s, liftP p, c))
              (prover.retry_attempt dg0 prov2 st ac «public» compiled variant () s0 p0 k0 c0)))
        ?_ ?_
      · apply Lean.Order.admissible_pi; intro s0
        apply Lean.Order.admissible_pi; intro p0
        apply Lean.Order.admissible_pi; intro k0
        apply Lean.Order.admissible_pi; intro c0
        exact admissible_rel_apply4 s0 (liftP p0) k0 c0 _
      · intro f ih s0 p0 k0 c0
        dsimp only
        conv_rhs => rw [prover.retry_attempt]
        rw [mapRes_ite]; split
        · rw [mapRes_ok]
        · simp +zetaHave only [Aeneas.Std.bind_tc_eq, hprov, bind_mapRes, mapRes_bind,
            Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, Prod.map, id]
          apply bind_mono_k; rintro ⟨r, p1⟩
          apply bind_mono_k; intro cf
          cases cf with
          | Break residual =>
            dsimp only; simp +zetaHave only [mapRes_bind, mapRes_ok]
            apply bind_mono_k; intro r1
            exact Lean.Order.PartialOrder.rel_refl
          | Continue val =>
            dsimp only
            rw [prove_masked_attempt_timed_with_digest_congr dg dg0 h hdig st ac]
            simp +zetaHave only [mapRes_bind]
            apply bind_mono_k; rintro ⟨r1, s1, c1⟩
            cases r1 with
            | Ok p =>
              cases p with
              | mk proof audit =>
                dsimp only; simp +zetaHave only [mapRes_bind, mapRes_ok]
                apply bind_mono_k; intro i
                exact Lean.Order.PartialOrder.rel_refl
            | Err e =>
              cases e <;> dsimp only
              all_goals first
                | rw [mapRes_ok]
                | (simp +zetaHave only [mapRes_bind]; apply bind_mono_k; intro i; exact ih s1 p1 i c1)
    exact h1 nonce_store provider k check
  · have h2 : ∀ s0 p0 k0 c0,
        Lean.Order.PartialOrder.rel
          (prover.retry_attempt dg0 prov2 st ac «public» compiled variant () s0 p0 k0 c0)
          (mapRes (fun (r, s, p, c) => (r, s, forgetP p, c))
            (prover.retry_attempt dg prov1 st ac «public» compiled variant h s0 (liftP p0) k0 c0)) := by
      refine prover.retry_attempt.fixpoint_induct dg0 prov2 st ac «public» compiled variant ()
        (motive := fun g => ∀ s0 p0 k0 c0,
          Lean.Order.PartialOrder.rel (g s0 p0 k0 c0)
            (mapRes (fun (r, s, p, c) => (r, s, forgetP p, c))
              (prover.retry_attempt dg prov1 st ac «public» compiled variant h s0 (liftP p0) k0 c0)))
        ?_ ?_
      · apply Lean.Order.admissible_pi; intro s0
        apply Lean.Order.admissible_pi; intro p0
        apply Lean.Order.admissible_pi; intro k0
        apply Lean.Order.admissible_pi; intro c0
        exact admissible_rel_apply4 s0 p0 k0 c0 _
      · intro g ih s0 p0 k0 c0
        dsimp only
        conv_rhs => rw [prover.retry_attempt]
        rw [mapRes_ite]; split
        · rw [mapRes_ok]; simp only [hinv]; exact Lean.Order.PartialOrder.rel_refl
        · simp +zetaHave only [Aeneas.Std.bind_tc_eq, hprov, bind_mapRes, mapRes_bind,
            Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, Prod.map, id]
          apply bind_mono_k; rintro ⟨r, p1⟩
          apply bind_mono_k; intro cf
          cases cf with
          | Break residual =>
            dsimp only; simp +zetaHave only [mapRes_bind, mapRes_ok, hinv]
            apply bind_mono_k; intro r1
            exact Lean.Order.PartialOrder.rel_refl
          | Continue val =>
            dsimp only
            rw [prove_masked_attempt_timed_with_digest_congr dg dg0 h hdig st ac]
            simp +zetaHave only [mapRes_bind]
            apply bind_mono_k; rintro ⟨r1, s1, c1⟩
            cases r1 with
            | Ok p =>
              cases p with
              | mk proof audit =>
                dsimp only; simp +zetaHave only [mapRes_bind, mapRes_ok, hinv]
                apply bind_mono_k; intro i
                exact Lean.Order.PartialOrder.rel_refl
            | Err e =>
              cases e <;> dsimp only
              all_goals first
                | (rw [mapRes_ok]; simp only [hinv]; exact Lean.Order.PartialOrder.rel_refl)
                | (simp +zetaHave only [mapRes_bind]; apply bind_mono_k; intro i; exact ih s1 p1 i c1)
    exact h2 nonce_store provider k check

theorem prove_masked_retrying_from_timed_with_digest_congr
    {P1 P2 S C : Type}
    (prov1 : prover.AttemptSecretsProvider P1)
    (prov2 : prover.AttemptSecretsProvider P2)
    (liftP : P2 → P1) (forgetP : P1 → P2)
    (hinv : ∀ p, forgetP (liftP p) = p)
    (hprov : ∀ p k, prov1.attempt_secrets (liftP p) k =
      mapRes (Prod.map id liftP) (prov2.attempt_secrets p k))
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (ac : prover.AttemptCheck C)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant)
    (nonce_store : S) (provider : P2) (check : C) :
    prover.prove_masked_retrying_from_timed_with_digest dg prov1 st ac «public» compiled variant h nonce_store (liftP provider) check =
    mapRes (fun (r, s, p, c) => (r, s, liftP p, c))
      (prover.prove_masked_retrying_from_timed_with_digest dg0 prov2 st ac «public» compiled variant () nonce_store provider check) := by
  unfold prover.prove_masked_retrying_from_timed_with_digest
  msimp [retry_attempt_congr dg dg0 h hdig prov1 prov2 liftP forgetP hinv hprov]

end DigestParamB
end PTOP.R2L.FixWrap
