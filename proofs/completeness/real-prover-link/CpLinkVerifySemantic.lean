import PlatformWord
import CpLinkVerifyCoeffs
import AspisSemanticSumcheckBoundary
import AspisQM31MulAddRefine

/-! # Stage 3A Cross-Emission Bridge: Unpacking, `r1_wire`, `state_only_hiding`, and `r1_semantic`

Proves the cross-emission bridge (`ProverAspis` → `AspisX1`) for every component of
`verifier.candidate.one_tx.prepare_packed` up to `r1_semantic.verify_unobserved`,
including **all 7 differing declarations in `r1_semantic`**:
- `r1_semantic.semantic_boundary` (PA `QM31.add` loop vs X1 `U64` limb sum + `M31.reduce_u64`,
  discharged via `AspisRefine.semantic_boundary_refines`),
- `r1_semantic.semantic_value` (PA `QM31.mul` + `QM31.add` vs X1 `QM31.mul_add`,
  discharged via `AspisRefine.qm31_mul_add_refines`),
- `r1_semantic.semantic_round`, `semantic_rounds`, `verify_finish_unobserved`, `Verified`
  (X1 drops the unused `round_checks`, `terminal`, `masked_terminal` fields).

Also proves exact byte-for-byte equality of `compact.expand_semantic`, `compact.expand_values`,
`verifier.candidate.wide_view`, `r1_wire.Prefix.parse` / `validated_record` / `begin`,
`r0.Public.public_bytes`, `sampler.circle_sample`, and `state_only_selected_mask_value`.

The only remaining leaf inside `r1_semantic.verify_unobserved` is `r0.Public.terminal_qm31`,
passed as an explicit, cleanly typed hypothesis `hTerminal` (and discharged separately).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8

/-! ## Section 1: Translators, Canonicality, and Stdlib Contracts -/

/-- Standard Rust invariant for `Vec::into_boxed_slice` followed by `Box<[T]>::try_into::<[T; 3]>`
on a 3-element `Vec` (used only to allocate the 3-slot claims buffer in `r1_semantic.claims`,
whose 3 slots are immediately overwritten at indices 0, 1, 2). -/
def X1BoxClaims3Ok : Prop :=
  ∀ (v : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 29#usize)),
    v.val.length = 3 →
    ∃ s a,
      AspisX1.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = ok s ∧
      AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize s = ok (.Ok a)

def trPrefixR0Error :
    ProverAspis.aspis_core.state_only_prefix.r0.Error →
    AspisX1.aspis_core.state_only_prefix.r0.Error
  | .Allocation => .Allocation
  | .RowOrder a b => .RowOrder a b
  | .InvalidRow => .InvalidRow
  | .Tag a => .Tag a
  | .Length a => .Length a
  | .NonCanonical a b => .NonCanonical a b
  | .Boundary a => .Boundary a
  | .Terminal => .Terminal
  | .EqualCirclePoints => .EqualCirclePoints
  | .TrailingBytes => .TrailingBytes
  | .Public => .Public

def trR1WireError :
    ProverAspis.r1_wire.Error → AspisX1.aspis_r1_cost_probe.r1_wire.Error
  | .Allocation => .Allocation
  | .RowOrder a b => .RowOrder a b
  | .InvalidRow => .InvalidRow
  | .Tag a => .Tag a
  | .Length a => .Length a
  | .NonCanonical a b => .NonCanonical a b
  | .Boundary a => .Boundary a
  | .Terminal => .Terminal
  | .EqualCirclePoints => .EqualCirclePoints
  | .TrailingBytes => .TrailingBytes
  | .Public => .Public
  | .ActivePole => .Public

def trCompiledVariant :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant →
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant
  | .PrivateTransfer => .PrivateTransfer
  | .Withdrawal => .Withdrawal

def trSemanticPublic
    (p : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic) :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic :=
  { variant := trCompiledVariant p.variant
    pool := p.pool
    deployment_domain := p.deployment_domain
    anchor := p.anchor
    nullifier := p.nullifier
    asset_id := p.asset_id
    recipient := p.recipient
    change := p.change
    withdrawal_amount := p.withdrawal_amount
    fee_amount := p.fee_amount
    fee_payout_token_account := p.fee_payout_token_account
    delivery_digest := p.delivery_digest
    anchor_sequence := p.anchor_sequence
    destination := p.destination
    transition := trLatePublic p.transition }

def trPrefix (p : ProverAspis.r1_wire.Prefix) :
    AspisX1.aspis_r1_cost_probe.r1_wire.Prefix :=
  { c1_root := p.c1_root, records := p.records }

def trSemanticTranscript {H1 H2 : Type _} (h2 : H2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) :
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2 :=
  { state := t.state, hash := h2, next_row := t.next_row }

def trChallenges (c : ProverAspis.aspis_core.state_only_prefix.r0.Challenges) :
    AspisX1.aspis_core.state_only_prefix.r0.Challenges :=
  { lambda := trQM31 c.lambda
    chi := trQM31 c.chi
    theta := trQM31 c.theta
    zc := mapArray trQM31 c.zc
    mu := trQM31 c.mu
    eta := trQM31 c.eta }

def CanonChallenges (c : ProverAspis.aspis_core.state_only_prefix.r0.Challenges) : Prop :=
  PVQM31.CanonQM31 c.lambda ∧
  PVQM31.CanonQM31 c.chi ∧
  PVQM31.CanonQM31 c.theta ∧
  HasCanon.canon c.zc ∧
  PVQM31.CanonQM31 c.mu ∧
  PVQM31.CanonQM31 c.eta

def trCircleRow :
    ProverAspis.aspis_core.r0_transcript.CircleRow →
    AspisX1.aspis_core.r0_transcript.CircleRow
  | .First => .First
  | .Second => .Second

def trCirclePointError :
    ProverAspis.aspis_core.circle.CirclePointError →
    AspisX1.aspis_core.circle.CirclePointError
  | .SingularParameter => .SingularParameter
  | .ParameterInCm31Subfield => .ParameterInCm31Subfield

def trVerified {H1 H2 : Type _} (h2 : H2)
    (v : ProverAspis.r1_semantic.Verified H1) :
    AspisX1.aspis_r1_cost_probe.r1_semantic.Verified H2 :=
  { roots := v.roots
    challenges := trChallenges v.challenges
    alpha := mapArray trQM31 v.alpha
    claims := mapArray (mapArray trQM31) v.claims
    extra := mapArray trQM31 v.extra
    before_z1 := mapArray trQM31 v.before_z1
    state_before_z0 := v.state_before_z0
    z := mapArray trSecureCirclePoint v.z
    transcript := trSemanticTranscript h2 v.transcript }

def CanonVerified {H1 : Type _} (v : ProverAspis.r1_semantic.Verified H1) : Prop :=
  CanonChallenges v.challenges ∧
  HasCanon.canon v.alpha ∧
  HasCanon.canon v.claims ∧
  HasCanon.canon v.extra ∧
  HasCanon.canon v.before_z1 ∧
  HasCanon.canon v.z

def trPreparedMul (p : ProverAspis.aspis_core.field.PreparedQm31Multiplier) :
    AspisX1.aspis_core.field.PreparedQm31Multiplier :=
  { components := p.components }

def CanonPreparedMul (p : ProverAspis.aspis_core.field.PreparedQm31Multiplier) : Prop :=
  ∃ x : ProverAspis.aspis_core.field.QM31,
    PVQM31.CanonQM31 x ∧
    ProverAspis.aspis_core.field.PreparedQm31Multiplier.new x = ok p

instance : HasTr ProverAspis.r1_wire.Prefix AspisX1.aspis_r1_cost_probe.r1_wire.Prefix := ⟨trPrefix⟩
instance : HasCanon ProverAspis.r1_wire.Prefix := ⟨fun _ => True⟩
instance : HasTr ProverAspis.r1_wire.ValidatedRecord AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord :=
  ⟨trValidatedRecord⟩
instance : HasCanon ProverAspis.r1_wire.ValidatedRecord := ⟨fun _ => True⟩
instance : HasTr ProverAspis.r1_wire.Error AspisX1.aspis_r1_cost_probe.r1_wire.Error := ⟨trR1WireError⟩
instance : HasCanon ProverAspis.r1_wire.Error := ⟨fun _ => True⟩
instance : HasTr ProverAspis.aspis_core.state_only_prefix.r0.Error AspisX1.aspis_core.state_only_prefix.r0.Error :=
  ⟨trPrefixR0Error⟩
instance : HasCanon ProverAspis.aspis_core.state_only_prefix.r0.Error := ⟨fun _ => True⟩
instance : HasTr ProverAspis.compact.CodecError AspisX1.aspis_r1_cost_probe.compact.CodecError := ⟨trCodecError⟩
instance : HasCanon ProverAspis.compact.CodecError := ⟨fun _ => True⟩
instance : HasTr ProverAspis.aspis_core.state_only_prefix.r0.Challenges AspisX1.aspis_core.state_only_prefix.r0.Challenges :=
  ⟨trChallenges⟩
instance : HasCanon ProverAspis.aspis_core.state_only_prefix.r0.Challenges := ⟨CanonChallenges⟩
instance : HasTr ProverAspis.aspis_core.circle.CirclePointError AspisX1.aspis_core.circle.CirclePointError :=
  ⟨trCirclePointError⟩
instance : HasCanon ProverAspis.aspis_core.circle.CirclePointError := ⟨fun _ => True⟩
instance : HasTr ProverAspis.verifier.View AspisX1.aspis_r1_cost_probe.verifier.View := ⟨trView⟩
instance : HasCanon ProverAspis.verifier.View := ⟨fun v => CanonWide v.inactive⟩
instance : HasTr ProverAspis.aspis_core.field.PreparedQm31Multiplier AspisX1.aspis_core.field.PreparedQm31Multiplier :=
  ⟨trPreparedMul⟩
instance : HasCanon ProverAspis.aspis_core.field.PreparedQm31Multiplier := ⟨CanonPreparedMul⟩

private theorem ok_of_mapRes_ok_m {α β : Type _} {f : α → β} {m : Result α} {b : β}
    (h : mapRes f m = ok b) : ∃ a, m = ok a ∧ f a = b := by
  unfold mapRes at h
  obtain ⟨a, ha, hfa⟩ := ok_of_bind_ok_l h
  exact ⟨a, ha, ok_inj_l hfa⟩

private theorem array_ext_m {α : Type _} {n : Usize} {a b : Array α n}
    (h : a.val = b.val) : a = b :=
  array_eq_of_val_eq_l h

private theorem canonQM31_of_tr {x : ProverAspis.aspis_core.field.QM31}
    (h : AspisRefine.CanonQM31 (trQM31 x)) : PVQM31.CanonQM31 x :=
  ⟨⟨h.1.1, h.1.2⟩, ⟨h.2.1, h.2.2⟩⟩

private theorem mapSlice_id {α : Type _} (s : Slice α) : mapSlice id s = s := by
  apply Slice.ext; simp [mapSlice_val]

private theorem mapVec_id {α : Type _} (v : alloc.vec.Vec α) : mapVec id v = v := by
  rcases v with ⟨l, hl⟩; simp [mapVec]

private theorem loop_step_m {α β : Type _} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]
  cases f a with
  | ret cf => simp only [bind_ok]; cases cf <;> rfl
  | div => rfl
  | vis e k => rfl

private theorem liftOk_ok {α β : Type _} {tr : α → β} {P : α → Prop} {a : α} {b : β}
    (hb : b = tr a) (ha : P a) : LiftOkWith tr P (ok a) (ok b) := by
  subst hb; exact LiftOkWith.ok ha

macro "lift_ok_triv" : tactic =>
  `(tactic| exact liftOk_ok
    (by simp [HasTr.tr, mapCoreResult, trCodecError, trR1WireError, trPrefixR0Error,
      trError, trPrefix, trValidatedRecord, trCirclePointError, trView,
      trSemanticTranscript, trChallenges, trSemanticPublic, trCompiledVariant, mapCF2,
      mapSlice_id, mapVec_id])
    (by simp [HasCanon.canon, predCF]))

private theorem liftOkWith_try_branch {α β ε₁ ε₂ : Type _}
    (trA : α → β) (trE : ε₁ → ε₂) (PA : α → Prop)
    (r : core.result.Result α ε₁)
    (hr : match r with | .Ok a => PA a | .Err _ => True) :
    LiftOkWith
      (fun cf => match cf with
        | .Continue a => core.ops.control_flow.ControlFlow.Continue (trA a)
        | .Break e => core.ops.control_flow.ControlFlow.Break (mapCoreResult (fun (x : Never) => x) trE e))
      (fun cf => match cf with | .Continue a => PA a | .Break _ => True)
      (core.result.Result.Insts.CoreOpsTry.branch r)
      (core.result.Result.Insts.CoreOpsTry.branch (mapCoreResult trA trE r)) := by
  unfold core.result.Result.Insts.CoreOpsTry.branch
  cases r with
  | Ok a => exact liftOk_ok rfl hr
  | Err e => exact liftOk_ok rfl trivial

private theorem liftOkWith_from_residual {α β ε₁ ε₂ : Type _}
    (trA : α → β) (trE : ε₁ → ε₂) (PA : α → Prop)
    (res : core.result.Result Never ε₁) :
    LiftOkWith (mapCoreResult trA trE)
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
      intro r hr
      have h := ok_inj_l hr; subst h
      exact ⟨rfl, trivial⟩

private theorem liftOk_bind_try_branch
    {α β ε₁ ε₂ γ δ : Type _} {tr2 : γ → δ} {Q : γ → Prop}
    [HasTr α β] [HasCanon α] [HasTr ε₁ ε₂] [HasCanon ε₁]
    {r : core.result.Result α ε₁}
    {k1 : core.ops.control_flow.ControlFlow (core.result.Result Never ε₁) α → Result γ}
    {k2 : core.ops.control_flow.ControlFlow (core.result.Result Never ε₂) β → Result δ}
    (hr : HasCanon.canon r)
    (hk : ∀ cf, HasCanon.canon cf → LiftOkWith tr2 Q (k1 cf) (k2 (HasTr.tr cf))) :
    LiftOkWith tr2 Q
      (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k1)
      (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (HasTr.tr r)) k2) :=
  LiftOkWith.bind (LiftOk.try_branch r hr) hk

private theorem LiftOkWith.bind_prod {α₁ α₂ β₁ β₂ γ δ : Type _}
    {trA1 : α₁ → β₁} {trA2 : α₂ → β₂} {trB : γ → δ}
    {PA : α₁ × α₂ → Prop} {PB : γ → Prop}
    {m1 : Result (α₁ × α₂)} {m2 : Result (β₁ × β₂)}
    {k1 : α₁ → α₂ → Result γ} {k2 : β₁ → β₂ → Result δ}
    (hm : LiftOkWith (fun p => (trA1 p.1, trA2 p.2)) PA m1 m2)
    (hk : ∀ a b, PA (a, b) → LiftOkWith trB PB (k1 a b) (k2 (trA1 a) (trA2 b))) :
    LiftOkWith trB PB
      (do let (a, b) ← m1; k1 a b)
      (do let (a, b) ← m2; k2 a b) := by
  apply LiftOkWith.bind hm; rintro ⟨a, b⟩ hab; exact hk a b hab

private theorem LiftOkWith.bind_eq_prod {α₁ α₂ γ δ : Type _}
    {trB : γ → δ} {PB : γ → Prop}
    {m : Result (α₁ × α₂)}
    {k1 : α₁ → α₂ → Result γ} {k2 : α₁ → α₂ → Result δ}
    (hk : ∀ a b, LiftOkWith trB PB (k1 a b) (k2 a b)) :
    LiftOkWith trB PB
      (do let (a, b) ← m; k1 a b)
      (do let (a, b) ← m; k2 a b) := by
  apply LiftOkWith.bind_eq; rintro ⟨a, b⟩; exact hk a b

private theorem LiftOkWith.bind_prod_r {α₁ α₂ β₁ γ δ : Type _}
    {trA1 : α₁ → β₁} {trB : γ → δ}
    {PA : α₁ × α₂ → Prop} {PB : γ → Prop}
    {m1 : Result (α₁ × α₂)} {m2 : Result (β₁ × α₂)}
    {k1 : α₁ → α₂ → Result γ} {k2 : β₁ → α₂ → Result δ}
    (hm : LiftOkWith (fun p => (trA1 p.1, p.2)) PA m1 m2)
    (hk : ∀ a b, PA (a, b) → LiftOkWith trB PB (k1 a b) (k2 (trA1 a) b)) :
    LiftOkWith trB PB
      (do let (a, b) ← m1; k1 a b)
      (do let (a, b) ← m2; k2 a b) := by
  apply LiftOkWith.bind hm; rintro ⟨a, b⟩ hab; exact hk a b hab

private theorem LiftOkWith.of_let_prod {α β α' β' γ δ : Type _} {tr : γ → δ} {P : γ → Prop}
    {p : α × β} {p' : α' × β'}
    {k1 : α → β → Result γ} {k2 : α' → β' → Result δ}
    (h : LiftOkWith tr P (k1 p.1 p.2) (k2 p'.1 p'.2)) :
    LiftOkWith tr P (do let (x, y) := p; k1 x y) (do let (x, y) := p'; k2 x y) := by
  rcases p with ⟨a, b⟩; rcases p' with ⟨a', b'⟩; exact h

private theorem liftOk_try_branch_cases
    {α β ε₁ ε₂ γ δ : Type _} {tr2 : γ → δ} {Q : γ → Prop}
    [HasTr α β] [HasCanon α] [HasTr ε₁ ε₂] [HasCanon ε₁]
    {r : core.result.Result α ε₁}
    {k1 : core.ops.control_flow.ControlFlow (core.result.Result Never ε₁) α → Result γ}
    {k2 : core.ops.control_flow.ControlFlow (core.result.Result Never ε₂) β → Result δ}
    (hr : HasCanon.canon r)
    (hBreak : ∀ res, LiftOkWith tr2 Q (k1 (.Break res)) (k2 (.Break (HasTr.tr res))))
    (hCont : ∀ a, HasCanon.canon a → LiftOkWith tr2 Q (k1 (.Continue a)) (k2 (.Continue (HasTr.tr a)))) :
    LiftOkWith tr2 Q
      (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k1)
      (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (HasTr.tr r)) k2) := by
  apply LiftOkWith.bind (LiftOk.try_branch r hr)
  intro cf hcf
  cases cf with
  | Continue a => exact hCont a hcf
  | Break res => exact hBreak res

private theorem liftOkWith_try_branch_cases
    {α β ε₁ ε₂ γ δ : Type _} {tr2 : γ → δ} {Q : γ → Prop}
    (trA : α → β) (trE : ε₁ → ε₂) (PA : α → Prop)
    {r : core.result.Result α ε₁}
    {k1 : core.ops.control_flow.ControlFlow (core.result.Result Never ε₁) α → Result γ}
    {k2 : core.ops.control_flow.ControlFlow (core.result.Result Never ε₂) β → Result δ}
    (hr : match r with | .Ok a => PA a | .Err _ => True)
    (hBreak : ∀ res, LiftOkWith tr2 Q (k1 (.Break res)) (k2 (.Break (mapCoreResult id trE res))))
    (hCont : ∀ a, PA a → LiftOkWith tr2 Q (k1 (.Continue a)) (k2 (.Continue (trA a)))) :
    LiftOkWith tr2 Q
      (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) k1)
      (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch (mapCoreResult trA trE r)) k2) := by
  cases r with
  | Ok a =>
      intro out hout
      unfold core.result.Result.Insts.CoreOpsTry.branch at hout ⊢
      dsimp only [mapCoreResult] at hout ⊢
      rw [bind_ok] at hout ⊢
      exact hCont a hr out hout
  | Err e =>
      intro out hout
      unfold core.result.Result.Insts.CoreOpsTry.branch at hout ⊢
      dsimp only [mapCoreResult] at hout ⊢
      rw [bind_ok] at hout ⊢
      exact hBreak (.Err e) out hout

private theorem mapArray_set_m {α β : Type _} {n : Usize} (f : α → β) (a : Array α n) (i : Usize) (x : α) :
    (mapArray f a).set i (f x) = mapArray f (a.set i x) := by
  apply array_ext_m
  simp [Array.set, mapArray_val, List.map_set]

private theorem canon_array_set_m {α : Type _} [HasCanon α] {n : Usize}
    {a : Array α n} {i : Usize} {x : α} (ha : HasCanon.canon a) (hx : HasCanon.canon x) :
    HasCanon.canon (a.set i x) := by
  intro y hy
  have hval : (a.set i x).val = a.val.set i.val x := by simp [Array.set]
  change y ∈ (a.set i x).val at hy
  rw [hval] at hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  simp only [List.getElem_set]
  split
  · exact hx
  · exact ha _ (List.getElem_mem _)

private theorem LiftOkWith.bind_array_index_mut_qm31
    {n : Usize} {γ δ : Type _} {trB : γ → δ} {PB : γ → Prop}
    (a : Array ProverAspis.aspis_core.field.QM31 n) (i : Usize)
    (hi : i.val < n.val)
    {k1 : ProverAspis.aspis_core.field.QM31 → (ProverAspis.aspis_core.field.QM31 → Array ProverAspis.aspis_core.field.QM31 n) → Result γ}
    {k2 : AspisX1.aspis_core.field.QM31 → (AspisX1.aspis_core.field.QM31 → Array AspisX1.aspis_core.field.QM31 n) → Result δ}
    (hk : LiftOkWith trB PB
      (k1 (a.val[i.val]'(by rw [a.property]; exact hi)) (a.set i))
      (k2 (trQM31 (a.val[i.val]'(by rw [a.property]; exact hi))) ((mapArray trQM31 a).set i))) :
    LiftOkWith trB PB
      (do let (v, back) ← Array.index_mut_usize a i; k1 v back)
      (do let (v, back) ← Array.index_mut_usize (mapArray trQM31 a) i; k2 v back) := by
  have h1 : Array.index_mut_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi), a.set i) := by
    have hs := Array.index_mut_usize_spec a i (by simpa [a.property] using hi)
    obtain ⟨p, hp, h1, h2⟩ := wp_to_ok_l hs
    rw [hp]; exact congrArg Result.ok (Prod.ext h1 h2)
  have h2 : Array.index_mut_usize (mapArray trQM31 a) i =
      Result.ok (trQM31 (a.val[i.val]'(by rw [a.property]; exact hi)), (mapArray trQM31 a).set i) := by
    have hs := Array.index_mut_usize_spec (mapArray trQM31 a) i (by simpa [(mapArray trQM31 a).property] using hi)
    obtain ⟨p, hp, h1', h2'⟩ := wp_to_ok_l hs
    rw [hp]; exact congrArg Result.ok (Prod.ext (by simpa [mapArray_val] using h1') h2')
  rw [h1, h2, bind_ok, bind_ok]
  exact hk

private theorem let_prod2_eq {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) := (a, b); f x y) = f a b := rfl

private theorem let_prod3_eq {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) := (a, b, c); f x y z) = f a b c := rfl

private theorem let_prod4_eq {α β γ η δ : Type _} (a : α) (b : β) (c : γ) (d : η) (f : α → β → γ → η → Result δ) :
    (do let (x, y, z, w) := (a, b, c, d); f x y z w) = f a b c d := rfl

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

/-! ## Section 2: Byte Unpacking (`expand_values`, `expand_semantic`, `wide_view`) -/

private theorem eq_compact_LOGICAL_Y1_m :
    ProverAspis.compact.LOGICAL_Y1 = AspisX1.aspis_r1_cost_probe.compact.LOGICAL_Y1 := by
  unfold ProverAspis.compact.LOGICAL_Y1 AspisX1.aspis_r1_cost_probe.compact.LOGICAL_Y1
  rfl

private theorem eq_compact_row (row : U8) :
    ProverAspis.compact.compact_row row = AspisX1.aspis_r1_cost_probe.compact.compact_row row := by
  rfl

private theorem eq_r1_wire_row_shape (row : U8) :
    ProverAspis.r1_wire.row_shape row = AspisX1.aspis_r1_cost_probe.r1_wire.row_shape row := by
  unfold ProverAspis.r1_wire.row_shape AspisX1.aspis_r1_cost_probe.r1_wire.row_shape
  have hP : ProverAspis.r1_wire.POINTS = AspisX1.aspis_r1_cost_probe.r1_wire.POINTS := by
    unfold ProverAspis.r1_wire.POINTS AspisX1.aspis_r1_cost_probe.r1_wire.POINTS; rfl
  have hL : ProverAspis.r1_wire.LANES = AspisX1.aspis_r1_cost_probe.r1_wire.LANES := by
    unfold ProverAspis.r1_wire.LANES AspisX1.aspis_r1_cost_probe.r1_wire.LANES; rfl
  have hC : ProverAspis.r1_wire.CLAIMS = AspisX1.aspis_r1_cost_probe.r1_wire.CLAIMS := by
    unfold ProverAspis.r1_wire.CLAIMS AspisX1.aspis_r1_cost_probe.r1_wire.CLAIMS
    rw [hP, hL]
  rw [hC, hL]
  rfl

theorem pa_expand_values_eq_x1 (encoded out : Slice U8) :
    LiftOk (ProverAspis.compact.expand_values encoded out)
      (AspisX1.aspis_r1_cost_probe.compact.expand_values encoded out) := by
  have hloop : ∀ iter s,
      ProverAspis.compact.expand_values_loop iter s =
      AspisX1.aspis_r1_cost_probe.compact.expand_values_loop iter s := by
    intro iter s
    unfold ProverAspis.compact.expand_values_loop AspisX1.aspis_r1_cost_probe.compact.expand_values_loop
    rfl
  unfold ProverAspis.compact.expand_values AspisX1.aspis_r1_cost_probe.compact.expand_values
  apply LiftOkWith.bind_eq; intro i1
  apply LiftOkWith.ite
  · intro _; lift_ok_triv
  · intro _; simp only [Aeneas.Std.lift, bind_ok]
    apply LiftOkWith.ite
    · intro _; lift_ok_triv
    · intro _
      apply LiftOkWith.bind_eq; intro ce
      apply LiftOkWith.bind_eq; intro iter
      rw [← hloop]
      apply LiftOkWith.bind_eq; intro out1
      lift_ok_triv

theorem pa_expand_semantic_eq_x1 (encoded out : Slice U8) :
    LiftOk (ProverAspis.compact.expand_semantic encoded out)
      (AspisX1.aspis_r1_cost_probe.compact.expand_semantic encoded out) := by
  have hbody : ∀ iter s src dst,
      LiftOkWith
        (mapCF2 id (fun p : (core.result.Result Unit ProverAspis.compact.CodecError) × Slice U8 =>
          (mapCoreResult id trCodecError p.1, p.2)))
        (predCF (fun _ => True) HasCanon.canon)
        (ProverAspis.compact.expand_semantic_loop.body encoded iter s src dst)
        (AspisX1.aspis_r1_cost_probe.compact.expand_semantic_loop.body encoded iter s src dst) := by
    intro iter s src dst
    unfold ProverAspis.compact.expand_semantic_loop.body
      AspisX1.aspis_r1_cost_probe.compact.expand_semantic_loop.body
    apply LiftOkWith.bind_eq_prod; intro o iter1
    cases o with
    | none =>
        dsimp only
        apply LiftOkWith.ite
        · intro _; lift_ok_triv
        · intro _
          apply LiftOkWith.ite
          · intro _; lift_ok_triv
          · intro _; lift_ok_triv
    | some row =>
        dsimp only
        rw [← eq_r1_wire_row_shape]
        apply LiftOkWith.bind_eq; intro o1
        cases o1 with
        | none => lift_ok_triv
        | some p =>
            dsimp only
            apply LiftOkWith.of_let_prod
            rcases p with ⟨tag, size⟩
            simp only [Aeneas.Std.lift, bind_ok]
            apply LiftOkWith.bind_eq_prod; intro s0 back0
            apply LiftOkWith.bind_eq; intro s1
            apply LiftOkWith.bind_eq; intro s2
            rw [← eq_compact_row]
            apply LiftOkWith.bind_eq; intro b
            cases b with
            | false =>
                repeat
                  first
                  | (apply LiftOkWith.bind_eq_prod; intro _ _)
                  | (apply LiftOkWith.bind_eq; intro _)
                  | lift_ok_triv
            | true =>
                apply LiftOkWith.bind_eq; intro i2
                apply LiftOkWith.bind_eq; intro s3
                apply LiftOkWith.bind_eq_prod; intro s4 back1
                have hexp : LiftOkWith (fun p => (mapCoreResult id trCodecError p.1, p.2)) (fun _ => True)
                    (ProverAspis.compact.expand_values s3 s4)
                    (AspisX1.aspis_r1_cost_probe.compact.expand_values s3 s4) := by
                  intro p hp
                  obtain ⟨h1, _⟩ := pa_expand_values_eq_x1 s3 s4 p hp
                  refine ⟨?_, trivial⟩
                  simpa [HasTr.tr, Prod.map, mapSlice_id] using h1
                apply LiftOkWith.bind_prod_r hexp; intro r s5 _
                apply liftOkWith_try_branch_cases id trCodecError (fun _ => True) (by cases r <;> trivial)
                · intro residual
                  dsimp only
                  apply LiftOkWith.bind (liftOkWith_from_residual id trCodecError (fun _ => True) residual)
                  intro r1 _
                  exact liftOk_ok rfl (by show HasCanon.canon (r1, _); exact ⟨by cases r1 <;> trivial, by intro _ _; trivial⟩)
                · intro _ _; dsimp only; lift_ok_triv
  have hloop : ∀ iter s src dst,
      LiftOk (ProverAspis.compact.expand_semantic_loop iter encoded s src dst)
        (AspisX1.aspis_r1_cost_probe.compact.expand_semantic_loop iter encoded s src dst) := by
    intro iter s src dst
    have hl : LiftOkWith
        (fun p : (core.result.Result Unit ProverAspis.compact.CodecError) × Slice U8 =>
          (mapCoreResult id trCodecError p.1, p.2))
        HasCanon.canon
        (ProverAspis.compact.expand_semantic_loop iter encoded s src dst)
        (AspisX1.aspis_r1_cost_probe.compact.expand_semantic_loop iter encoded s src dst) := by
      unfold ProverAspis.compact.expand_semantic_loop AspisX1.aspis_r1_cost_probe.compact.expand_semantic_loop
      exact LiftOkWith.loop (trS := id)
        (trR := fun p : (core.result.Result Unit ProverAspis.compact.CodecError) × Slice U8 =>
          (mapCoreResult id trCodecError p.1, p.2))
        (PS := fun _ => True) (PR := HasCanon.canon)
        (fun st _ => by rcases st with ⟨it, sl, sr, ds⟩; exact hbody it sl sr ds) (iter, s, src, dst) trivial
    intro p hp
    obtain ⟨h1, h2⟩ := hl p hp
    refine ⟨?_, h2⟩
    simpa [HasTr.tr, Prod.map, mapSlice_id] using h1
  unfold ProverAspis.compact.expand_semantic AspisX1.aspis_r1_cost_probe.compact.expand_semantic
  rw [← eq_compact_COMPACT_SEMANTIC, ← eq_compact_LOGICAL_SEMANTIC]
  apply LiftOkWith.bind_eq; intro i1
  apply LiftOkWith.ite
  · intro _; lift_ok_triv
  · intro _
    apply LiftOkWith.bind_eq; intro i3
    apply LiftOkWith.ite
    · intro _; lift_ok_triv
    · intro _
      apply LiftOkWith.bind_eq; intro ⟨s, back⟩
      apply LiftOkWith.bind_eq; intro s1
      apply LiftOkWith.bind_eq; intro s2
      have hSR : ProverAspis.compact.SEMANTIC_ROWS = AspisX1.aspis_r1_cost_probe.compact.SEMANTIC_ROWS := by
        unfold ProverAspis.compact.SEMANTIC_ROWS AspisX1.aspis_r1_cost_probe.compact.SEMANTIC_ROWS; rfl
      rw [← hSR]
      exact hloop _ _ _ _

theorem pa_wide_view_lift (proof semantic y1 : Slice U8) :
    LiftOk (ProverAspis.verifier.candidate.wide_view proof semantic y1)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.wide_view proof semantic y1) := by
  unfold ProverAspis.verifier.candidate.wide_view
    AspisX1.aspis_r1_cost_probe.verifier.candidate.wide_view
  rw [← eq_compact_OFF_INACTIVE, ← eq_compact_OFF_ROUND0, ← eq_compact_OFF_FOLDED_ROOT,
      ← eq_compact_OFF_ROUND1, ← eq_compact_OFF_FINAL, ← eq_compact_OFF_OPENINGS]
  apply LiftOkWith.bind_eq; intro i
  apply LiftOkWith.bind_eq; intro i1
  apply LiftOkWith.bind_eq; intro s
  apply LiftOkWith.bind (wide_from_le_bytes_lift s); intro o ho
  cases o with
  | none => lift_ok_triv
  | some v =>
      apply LiftOkWith.bind_eq; intro i2
      apply LiftOkWith.bind_eq; intro s1
      apply LiftOkWith.bind_eq; intro i3
      apply LiftOkWith.bind_eq; intro s2
      apply LiftOkWith.bind_eq; intro r
      apply LiftOkWith.bind_eq; intro a
      apply LiftOkWith.bind_eq; intro i4
      apply LiftOkWith.bind_eq; intro s3
      apply LiftOkWith.bind_eq; intro i5
      apply LiftOkWith.bind_eq; intro s4
      have hnq : AspisX1.aspis_r1_cost_probe.verifier.candidate.NO_QUERY_BYTES =
          ProverAspis.verifier.candidate.NO_QUERY_BYTES := by
        unfold AspisX1.aspis_r1_cost_probe.verifier.candidate.NO_QUERY_BYTES
          ProverAspis.verifier.candidate.NO_QUERY_BYTES; rfl
      exact liftOk_ok (by simp [HasTr.tr, mapCoreResult, trView, trVariant, hnq]) ho

/-! ## Section 3: `r1_wire` and `circle_sample` -/

private theorem pa_m31_neg_lift (a : U32) (ha : PVQM31.CanonM31 a) :
    LiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.neg a)
      (AspisX1.aspis_core.field.M31.neg a) := by
  intro r hr
  unfold ProverAspis.aspis_core.field.M31.neg at hr
  unfold AspisX1.aspis_core.field.M31.neg
  split at hr
  · have h := ok_inj_l hr; subst h
    rename_i heq; simp only [heq, ↓reduceIte]
    exact ⟨rfl, by show (0#u32).val < 2147483647; decide⟩
  · rename_i hne; simp only [hne, ↓reduceIte]
    have hP : ProverAspis.aspis_core.field.P = AspisX1.aspis_core.field.P := pa_P_eq_x1
    rw [← hP]
    refine ⟨hr, ?_⟩
    simp only [Aeneas.Std.lift, bind_ok] at hr
    have hr' := ok_inj_l hr; subst hr'
    have ha_lt : a.val < 2147483647 := ha
    have hne0 : a.val ≠ 0 := by
      intro h0; apply hne; exact UScalar.eq_of_val_eq (by exact h0 : a.val = (0#u32).val)
    have hPv : ProverAspis.aspis_core.field.P.val = 2147483647 := by
      unfold ProverAspis.aspis_core.field.P; decide
    have hU32 : UScalar.size UScalarTy.U32 = 2 ^ 32 := by
      simp [UScalar.size_def, UScalarTy.numBits]
    have hsub : (UScalar.wrapping_sub ProverAspis.aspis_core.field.P a).val = 2147483647 - a.val := by
      rw [UScalar.wrapping_sub_val_eq, hPv, hU32]; omega
    show (UScalar.wrapping_sub ProverAspis.aspis_core.field.P a).val < 2147483647
    rw [hsub]; omega

private theorem pa_m31_reduce_u64_lift (v : U64) :
    LiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.reduce_u64 v)
      (AspisX1.aspis_core.field.M31.reduce_u64 v) := by
  obtain ⟨z, hz, cz, _⟩ := AspisRefine.m31_reduce_u64_refines v
  have hEq : ProverAspis.aspis_core.field.M31.reduce_u64 v =
      AspisX1.aspis_core.field.M31.reduce_u64 v := by
    unfold ProverAspis.aspis_core.field.M31.reduce_u64
      AspisX1.aspis_core.field.M31.reduce_u64
      ProverAspis.aspis_core.field.reduce_u64
      AspisX1.aspis_core.field.reduce_u64
    rw [← pa_P_eq_x1]
  intro r hr
  have hr' : r = z := ok_inj_l ((hEq ▸ hr).symm.trans hz)
  subst hr'
  exact ⟨hz, cz⟩

private theorem pa_square_n_lift (v : U32) (hv : PVQM31.CanonM31 v) (count : Usize) :
    LiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.square_n v count)
      (AspisX1.aspis_core.field.square_n v count) := by
  unfold ProverAspis.aspis_core.field.square_n AspisX1.aspis_core.field.square_n
    ProverAspis.aspis_core.field.square_n_loop AspisX1.aspis_core.field.square_n_loop
  exact LiftOkWith.loop (trS := id) (trR := id)
    (PS := fun st : (core.ops.range.Range Usize) × U32 => PVQM31.CanonM31 st.2)
    (PR := PVQM31.CanonM31)
    (fun ⟨iter, val⟩ hval => by
      unfold ProverAspis.aspis_core.field.square_n_loop.body
        AspisX1.aspis_core.field.square_n_loop.body
      apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
      cases o with
      | none => exact LiftOkWith.ok hval
      | some _ =>
          apply LiftOkWith.bind (m31_mul_lift val val hval hval); intro val1 hval1
          exact LiftOkWith.ok hval1)
    ({ start := 0#usize, «end» := count }, v) hv

private theorem pa_m31_inv_lift (a : U32) (ha : PVQM31.CanonM31 a) :
    LiftOkWith id PVQM31.CanonM31 (ProverAspis.aspis_core.field.M31.inv a)
      (AspisX1.aspis_core.field.M31.inv a) := by
  unfold ProverAspis.aspis_core.field.M31.inv AspisX1.aspis_core.field.M31.inv
  apply LiftOkWith.bind_eq; intro _
  apply LiftOkWith.bind (m31_mul_lift a a ha ha); intro m hm
  apply LiftOkWith.bind (m31_mul_lift m a hm ha); intro t2 ht2
  apply LiftOkWith.bind (pa_square_n_lift t2 ht2 2#usize); intro m1 hm1
  apply LiftOkWith.bind (m31_mul_lift m1 t2 hm1 ht2); intro t4 ht4
  apply LiftOkWith.bind (pa_square_n_lift t4 ht4 4#usize); intro m2 hm2
  apply LiftOkWith.bind (m31_mul_lift m2 t4 hm2 ht4); intro t8 ht8
  apply LiftOkWith.bind (pa_square_n_lift t8 ht8 8#usize); intro m3 hm3
  apply LiftOkWith.bind (m31_mul_lift m3 t8 hm3 ht8); intro t16 ht16
  apply LiftOkWith.bind (pa_square_n_lift t16 ht16 8#usize); intro m4 hm4
  apply LiftOkWith.bind (m31_mul_lift m4 t8 hm4 ht8); intro t24 ht24
  apply LiftOkWith.bind (pa_square_n_lift t24 ht24 4#usize); intro m5 hm5
  apply LiftOkWith.bind (m31_mul_lift m5 t4 hm5 ht4); intro t28 ht28
  apply LiftOkWith.bind (m31_mul_lift t28 t28 ht28 ht28); intro m6 hm6
  apply LiftOkWith.bind (m31_mul_lift m6 a hm6 ha); intro t29 ht29
  apply LiftOkWith.bind (m31_mul_lift t29 t29 ht29 ht29); intro t30 ht30
  apply LiftOkWith.bind (m31_mul_lift t30 t30 ht30 ht30); intro m7 hm7
  exact m31_mul_lift m7 a hm7 ha

private theorem pa_cm31_neg_lift (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    LiftOk (ProverAspis.aspis_core.field.CM31.neg x)
      (AspisX1.aspis_core.field.CM31.neg (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.neg AspisX1.aspis_core.field.CM31.neg
  apply LiftOkWith.bind (pa_m31_neg_lift x.a hx.1); intro m hm
  apply LiftOkWith.bind (pa_m31_neg_lift x.b hx.2); intro m1 hm1
  exact LiftOkWith.ok ⟨hm, hm1⟩

private theorem pa_cm31_square_lift (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    LiftOk (ProverAspis.aspis_core.field.CM31.square x)
      (AspisX1.aspis_core.field.CM31.square (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.square AspisX1.aspis_core.field.CM31.square
  rw [← pa_P_eq_x1]
  simp only [trCM31, Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.bind (pa_m31_reduce_u64_lift _); intro m hm
  apply LiftOkWith.bind (m31_mul_lift x.a x.b hx.1 hx.2); intro m1 hm1
  apply LiftOkWith.bind (m31_double_lift m1 hm1); intro m2 hm2
  exact LiftOkWith.ok ⟨hm, hm2⟩

private theorem pa_cm31_mul_lift (x y : ProverAspis.aspis_core.field.CM31)
    (hx : PVQM31.CanonCM31 x) (hy : PVQM31.CanonCM31 y) :
    LiftOk (ProverAspis.aspis_core.field.CM31.mul x y)
      (AspisX1.aspis_core.field.CM31.mul (trCM31 x) (trCM31 y)) := by
  unfold ProverAspis.aspis_core.field.CM31.mul AspisX1.aspis_core.field.CM31.mul
  simp only [trCM31, Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.bind (m31_mul_lift x.a y.a hx.1 hy.1); intro m0 hm0
  apply LiftOkWith.bind (m31_mul_lift x.b y.b hx.2 hy.2); intro m1 hm1
  apply LiftOkWith.bind (pa_m31_reduce_u64_lift _); intro m2 hm2
  apply LiftOkWith.bind (m31_sub_lift m0 m1 hm0 hm1); intro m hm
  apply LiftOkWith.bind (m31_sub_lift m2 m0 hm2 hm0); intro m3 hm3
  apply LiftOkWith.bind (m31_sub_lift m3 m1 hm3 hm1); intro m4 hm4
  exact LiftOkWith.ok ⟨hm, hm4⟩

private theorem pa_cm31_inv_lift (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    LiftOk (ProverAspis.aspis_core.field.CM31.inv x)
      (AspisX1.aspis_core.field.CM31.inv (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.CM31.inv AspisX1.aspis_core.field.CM31.inv
  simp only [trCM31]
  apply LiftOkWith.bind (m31_mul_lift x.a x.a hx.1 hx.1); intro m hm
  apply LiftOkWith.bind (m31_mul_lift x.b x.b hx.2 hx.2); intro m1 hm1
  apply LiftOkWith.bind (m31_add_lift m m1 hm hm1); intro m2 hm2
  apply LiftOkWith.bind (pa_m31_inv_lift m2 hm2); intro invn hinvn
  apply LiftOkWith.bind (m31_mul_lift x.a invn hx.1 hinvn); intro m3 hm3
  apply LiftOkWith.bind (pa_m31_neg_lift x.b hx.2); intro m4 hm4
  apply LiftOkWith.bind (m31_mul_lift m4 invn hm4 hinvn); intro m5 hm5
  exact LiftOkWith.ok ⟨hm3, hm5⟩

private theorem pa_mul_by_r_lift (x : ProverAspis.aspis_core.field.CM31) (hx : PVQM31.CanonCM31 x) :
    LiftOk (ProverAspis.aspis_core.field.mul_by_r x)
      (AspisX1.aspis_core.field.mul_by_r (trCM31 x)) := by
  unfold ProverAspis.aspis_core.field.mul_by_r AspisX1.aspis_core.field.mul_by_r
  simp only [trCM31]
  apply LiftOkWith.bind (m31_double_lift x.a hx.1); intro m hm
  apply LiftOkWith.bind (m31_sub_lift m x.b hm hx.2); intro m1 hm1
  apply LiftOkWith.bind (m31_double_lift x.b hx.2); intro m2 hm2
  apply LiftOkWith.bind (m31_add_lift x.a m2 hx.1 hm2); intro m3 hm3
  exact liftOk_ok rfl ⟨hm1, hm3⟩

private theorem pa_qm31_is_zero_eq (x : ProverAspis.aspis_core.field.QM31) :
    ProverAspis.aspis_core.field.QM31.is_zero x =
      AspisX1.aspis_core.field.QM31.is_zero (trQM31 x) := by
  unfold ProverAspis.aspis_core.field.QM31.is_zero AspisX1.aspis_core.field.QM31.is_zero
    ProverAspis.aspis_core.field.CM31.is_zero AspisX1.aspis_core.field.CM31.is_zero
  rfl

private theorem pa_qm31_try_inv_lift (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    LiftOk (ProverAspis.aspis_core.field.QM31.try_inv x)
      (AspisX1.aspis_core.field.QM31.try_inv (trQM31 x)) := by
  unfold ProverAspis.aspis_core.field.QM31.try_inv AspisX1.aspis_core.field.QM31.try_inv
  rw [← pa_qm31_is_zero_eq]
  apply LiftOkWith.bind_eq; intro b
  cases b with
  | true => exact LiftOkWith.ok trivial
  | false =>
      simp only [trQM31]
      apply LiftOkWith.bind (pa_cm31_square_lift x.c0 hx.1); intro c hc
      apply LiftOkWith.bind (pa_cm31_square_lift x.c1 hx.2); intro c1 hc1
      apply LiftOkWith.bind (pa_mul_by_r_lift c1 hc1); intro c2 hc2
      apply LiftOkWith.bind (cm31_sub_lift c c2 hc hc2); intro norm hnorm
      apply LiftOkWith.bind (pa_cm31_inv_lift norm hnorm); intro invn hinvn
      apply LiftOkWith.bind (pa_cm31_mul_lift x.c0 invn hx.1 hinvn); intro c3 hc3
      apply LiftOkWith.bind (pa_cm31_neg_lift x.c1 hx.2); intro c4 hc4
      apply LiftOkWith.bind (pa_cm31_mul_lift c4 invn hc4 hinvn); intro c5 hc5
      exact LiftOkWith.ok ⟨hc3, hc5⟩

private theorem pa_secure_circle_point_lift (p : ProverAspis.aspis_core.field.QM31)
    (hp : PVQM31.CanonQM31 p) :
    LiftOk (ProverAspis.aspis_core.circle.secure_circle_point_from_parameter p)
      (AspisX1.aspis_core.circle.secure_circle_point_from_parameter (trQM31 p)) := by
  unfold ProverAspis.aspis_core.circle.secure_circle_point_from_parameter
    AspisX1.aspis_core.circle.secure_circle_point_from_parameter
  apply LiftOkWith.bind (qm31_square_lift p hp); intro sq hsq
  rw [← trQM31_one]
  apply LiftOkWith.bind (qm31_add_lift ProverAspis.aspis_core.field.QM31.ONE sq canon_qm31_one hsq)
  intro q hq
  apply LiftOkWith.bind (pa_qm31_try_inv_lift q hq); intro o ho
  cases o with
  | none => exact LiftOkWith.ok trivial
  | some v =>
      apply LiftOkWith.bind (qm31_sub_lift ProverAspis.aspis_core.field.QM31.ONE sq canon_qm31_one hsq)
      intro q1 hq1
      apply LiftOkWith.bind (qm31_mul_lift q1 v hq1 ho); intro q2 hq2
      apply LiftOkWith.bind (qm31_add_lift p p hp hp); intro q3 hq3
      apply LiftOkWith.bind (qm31_mul_lift q3 v hq3 ho); intro q4 hq4
      exact LiftOkWith.ok ⟨hq2, hq4⟩

private theorem pa_cm31_eq_eq (a b : ProverAspis.aspis_core.field.CM31) :
    ProverAspis.aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq a b =
      AspisX1.aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq (trCM31 a) (trCM31 b) := by
  unfold ProverAspis.aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
    AspisX1.aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
  rfl

private theorem pa_qm31_eq_eq (a b : ProverAspis.aspis_core.field.QM31) :
    ProverAspis.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b =
      AspisX1.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq (trQM31 a) (trQM31 b) := by
  unfold ProverAspis.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
    AspisX1.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
  simp only [trQM31, pa_cm31_eq_eq]

private theorem pa_qm31_ne_eq (a b : ProverAspis.aspis_core.field.QM31) :
    core.cmp.PartialEq.ne.trait_default
        ProverAspis.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b =
      core.cmp.PartialEq.ne.trait_default
        AspisX1.aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 (trQM31 a) (trQM31 b) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp only [pa_qm31_eq_eq]

private theorem pa_scp_eq_eq (a b : ProverAspis.aspis_core.circle.SecureCirclePoint) :
    ProverAspis.aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq a b =
      AspisX1.aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
        (trSecureCirclePoint a) (trSecureCirclePoint b) := by
  unfold ProverAspis.aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
    AspisX1.aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
  simp only [trSecureCirclePoint, pa_qm31_eq_eq]

private theorem pa_secure_ood_circle_point_lift (p : ProverAspis.aspis_core.field.QM31)
    (hp : PVQM31.CanonQM31 p) :
    LiftOk (ProverAspis.aspis_core.circle.secure_ood_circle_point_from_parameter p)
      (AspisX1.aspis_core.circle.secure_ood_circle_point_from_parameter (trQM31 p)) := by
  unfold ProverAspis.aspis_core.circle.secure_ood_circle_point_from_parameter
    AspisX1.aspis_core.circle.secure_ood_circle_point_from_parameter
  apply LiftOkWith.bind (pa_secure_circle_point_lift p hp); intro r hr
  apply LiftOkWith.bind (LiftOk.try_branch r hr)
  intro cf hcf
  cases cf with
  | Break residual => exact LiftOk.from_residual residual
  | Continue val =>
      dsimp only [HasTr.tr, trSecureCirclePoint, trQM31]
      have hzero : AspisX1.aspis_core.field.CM31.ZERO = trCM31 ProverAspis.aspis_core.field.CM31.ZERO := by
        unfold AspisX1.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ZERO; rfl
      rw [hzero, ← pa_cm31_eq_eq]
      apply LiftOkWith.bind_eq; intro b
      cases b with
      | true => exact liftOk_ok rfl trivial
      | false => exact liftOk_ok rfl hcf

private theorem pa_circle_fallback_params_tr :
    AspisX1.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS =
      mapArray trQM31 ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS := by
  apply array_ext_m
  unfold AspisX1.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS
    ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS
    AspisX1.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ZERO
    AspisX1.aspis_core.field.CM31.ONE ProverAspis.aspis_core.field.CM31.ONE
  simp [mapArray_val, Array.make, trQM31, trCM31]

private theorem pa_circle_fallback_params_canon :
    HasCanon.canon ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS := by
  intro q hq
  have hval : ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS.val =
      [ { c0 := { a := 0#u32, b := 0#u32 }, c1 := { a := 1#u32, b := 0#u32 } }
      , { c0 := { a := 1#u32, b := 0#u32 }, c1 := { a := 1#u32, b := 0#u32 } } ] := by
    unfold ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS
      ProverAspis.aspis_core.field.CM31.ZERO ProverAspis.aspis_core.field.CM31.ONE
    rfl
  change q ∈ ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS.val at hq
  rw [hval] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;>
    exact ⟨⟨by show _ < 2147483647; decide, by show _ < 2147483647; decide⟩,
           ⟨by show _ < 2147483647; decide, by show _ < 2147483647; decide⟩⟩

private theorem pa_circle_fallback_point_lift (sample : Usize) :
    LiftOk (ProverAspis.aspis_core.transcript.circle_fallback_point sample)
      (AspisX1.aspis_core.transcript.circle_fallback_point sample) := by
  unfold ProverAspis.aspis_core.transcript.circle_fallback_point
    AspisX1.aspis_core.transcript.circle_fallback_point
  apply LiftOkWith.bind_eq; intro i
  rw [pa_circle_fallback_params_tr]
  apply LiftOkWith.bind (LiftOk.array_index_usize
    ProverAspis.aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS i pa_circle_fallback_params_canon)
  intro param hparam
  apply LiftOkWith.bind (pa_secure_ood_circle_point_lift param hparam); intro r hr
  cases r with
  | Ok pt => exact liftOk_ok rfl hr
  | Err _ =>
      exact liftOk_ok (by simp [HasTr.tr, trSecureCirclePoint, trQM31_one, trQM31_zero_l])
        ⟨canon_qm31_one, canon_qm31_zero⟩

theorem pa_circle_sample_lift
    (block : Array U8 32#usize) (row : ProverAspis.aspis_core.r0_transcript.CircleRow) :
    LiftOk (ProverAspis.sampler.circle_sample block row)
      (AspisX1.aspis_r1_cost_probe.sampler.circle_sample block (trCircleRow row)) := by
  unfold ProverAspis.sampler.circle_sample AspisX1.aspis_r1_cost_probe.sampler.circle_sample
  apply LiftOkWith.bind (sampler_qm31_sample_lift block); intro q hq
  apply LiftOkWith.bind (pa_secure_ood_circle_point_lift q hq); intro r hr
  cases r with
  | Ok pt => exact liftOk_ok rfl hr
  | Err e =>
      cases row <;> (simp only [trCircleRow, bind_ok]; exact pa_circle_fallback_point_lift _)

private theorem pa_validate_record_fields_lift (row : U8) (payload : Slice U8) :
    LiftOk (ProverAspis.r1_wire.validate_record_fields row payload)
      (AspisX1.aspis_r1_cost_probe.r1_wire.validate_record_fields row payload) := by
  unfold ProverAspis.r1_wire.validate_record_fields
    AspisX1.aspis_r1_cost_probe.r1_wire.validate_record_fields
  apply LiftOkWith.bind_eq; intro ce
  apply LiftOkWith.bind_eq; intro iter
  unfold ProverAspis.r1_wire.validate_record_fields_loop
    AspisX1.aspis_r1_cost_probe.r1_wire.validate_record_fields_loop
  exact LiftOkWith.loop (trS := id) (trR := HasTr.tr)
    (PS := fun _ => True) (PR := HasCanon.canon)
    (fun it _ => by
      unfold ProverAspis.r1_wire.validate_record_fields_loop.body
        AspisX1.aspis_r1_cost_probe.r1_wire.validate_record_fields_loop.body
      apply LiftOkWith.bind_eq; intro ⟨o, iter1⟩
      cases o with
      | none => lift_ok_triv
      | some p =>
          rcases p with ⟨val, bytes⟩
          apply LiftOkWith.bind (wide_from_le_bytes_lift bytes); intro o1 ho1
          cases o1 with
          | none => lift_ok_triv
          | some v =>
              dsimp only [HasTr.tr, Option.map]
              have hc1 : ProverAspis.aspis_core.field.wide_exact.WideExact.impl.c1 v = ok v.c1 := rfl
              have hc1x : AspisX1.aspis_core.field.wide_exact.WideExact.impl.c1 (trWideExact v) = ok (trQM31 v.c1) := rfl
              rw [hc1, hc1x, bind_ok, bind_ok]
              rw [← trQM31_zero_l, ← pa_qm31_ne_eq]
              apply LiftOkWith.bind_eq; intro b
              cases b <;> lift_ok_triv)
    iter trivial

private theorem pa_parse_record_lift (row : U8) (record : Slice U8) :
    LiftOk (ProverAspis.r1_wire.parse_record row record)
      (AspisX1.aspis_r1_cost_probe.r1_wire.parse_record row record) := by
  unfold ProverAspis.r1_wire.parse_record AspisX1.aspis_r1_cost_probe.r1_wire.parse_record
  rw [← eq_r1_wire_row_shape]
  apply LiftOkWith.bind_eq; intro o
  cases o with
  | none => lift_ok_triv
  | some v =>
      rcases v with ⟨tag, size⟩
      simp only [Aeneas.Std.lift, bind_ok]
      apply LiftOkWith.ite
      · intro _; lift_ok_triv
      · intro _
        apply LiftOkWith.bind_eq; intro i2
        apply LiftOkWith.ite
        · intro _; lift_ok_triv
        · intro _
          apply LiftOkWith.bind_eq; intro i3
          apply LiftOkWith.bind_eq; intro i4
          apply LiftOkWith.bind_eq; intro i5
          apply LiftOkWith.bind_eq; intro i6
          apply LiftOkWith.ite
          · intro _; lift_ok_triv
          · intro _
            apply LiftOkWith.bind_eq; intro payload
            apply LiftOkWith.ite
            · intro _
              apply LiftOkWith.bind (pa_validate_record_fields_lift row payload); intro r hr
              apply LiftOkWith.bind (LiftOk.try_branch r hr)
              intro cf _
              cases cf with
              | Continue _ => lift_ok_triv
              | Break res => exact LiftOk.from_residual res
            · intro _; lift_ok_triv

private theorem pa_parse_record_at_lift (bytes : Slice U8) (row : U8) (offset : Usize) :
    LiftOk (ProverAspis.r1_wire.parse_record_at bytes row offset)
      (AspisX1.aspis_r1_cost_probe.r1_wire.parse_record_at bytes row offset) := by
  unfold ProverAspis.r1_wire.parse_record_at AspisX1.aspis_r1_cost_probe.r1_wire.parse_record_at
  rw [← eq_r1_wire_row_shape]
  apply LiftOkWith.bind_eq; intro o
  apply LiftOkWith.bind_eq; intro ⟨tag, i⟩
  simp only [Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.bind_eq; intro o1
  cases o1 with
  | none => lift_ok_triv
  | some v =>
      apply LiftOkWith.bind (pa_parse_record_lift row v); intro r hr
      apply LiftOkWith.bind (LiftOk.try_branch r hr)
      intro cf _
      cases cf with
      | Continue _ => lift_ok_triv
      | Break res => exact LiftOk.from_residual res

theorem pa_prefix_parse_lift (bytes : Slice U8) :
    LiftOk (ProverAspis.r1_wire.Prefix.parse bytes)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.parse bytes) := by
  unfold ProverAspis.r1_wire.Prefix.parse AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.parse
  apply LiftOkWith.ite
  · intro _; lift_ok_triv
  · intro _
    apply LiftOkWith.bind_eq; intro s
    apply LiftOkWith.bind_eq; intro r
    cases r with
    | Err _ => lift_ok_triv
    | Ok root =>
        repeat
          first
          | (apply LiftOkWith.bind (pa_parse_record_at_lift _ _ _); intro _ _)
          | (apply liftOk_try_branch_cases;
             · assumption
             · intro res; dsimp only; exact LiftOk.from_residual res
             intro p _
             dsimp only
             apply LiftOkWith.of_let_prod
             rcases p with ⟨_, _⟩
             dsimp only [HasTr.tr, Prod.map]; try rw [mapSlice_id])
          | (apply LiftOkWith.ite <;> intro _)
          | lift_ok_triv

private theorem pa_prefix_record_lift (p : ProverAspis.r1_wire.Prefix) (row : U8) :
    LiftOk (ProverAspis.r1_wire.Prefix.record p row)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.record (trPrefix p) row) := by
  unfold ProverAspis.r1_wire.Prefix.record AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.record
  simp only [trPrefix, Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.ite
  · intro _; lift_ok_triv
  · intro _
    apply LiftOkWith.bind_eq; intro s
    lift_ok_triv

private theorem pa_prefix_payload_lift (p : ProverAspis.r1_wire.Prefix) (row : U8) :
    LiftOk (ProverAspis.r1_wire.Prefix.payload p row)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.payload (trPrefix p) row) := by
  unfold ProverAspis.r1_wire.Prefix.payload AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.payload
  apply LiftOkWith.bind (pa_prefix_record_lift p row); intro r hr
  apply LiftOkWith.bind (LiftOk.try_branch r hr)
  intro cf _
  cases cf with
  | Break res => dsimp only [HasTr.tr, mapOpsCF]; exact LiftOk.from_residual res
  | Continue val =>
      dsimp only [HasTr.tr, mapOpsCF]; rw [mapSlice_id]
      apply LiftOkWith.bind_eq; intro s
      lift_ok_triv

theorem pa_prefix_validated_record_lift (p : ProverAspis.r1_wire.Prefix) (row : U8) :
    LiftOk (ProverAspis.r1_wire.Prefix.validated_record p row)
      (AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) row) := by
  unfold ProverAspis.r1_wire.Prefix.validated_record
    AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record
  apply LiftOkWith.bind (pa_prefix_record_lift p row); intro r hr
  apply LiftOkWith.bind (LiftOk.try_branch r hr)
  intro cf _
  cases cf with
  | Break res => exact LiftOk.from_residual res
  | Continue val => lift_ok_triv

private theorem eq_r1_wire_DOMAIN :
    ProverAspis.r1_wire.DOMAIN = AspisX1.aspis_r1_cost_probe.r1_wire.DOMAIN := by
  unfold ProverAspis.r1_wire.DOMAIN AspisX1.aspis_r1_cost_probe.r1_wire.DOMAIN
  rfl

private theorem pa_sem_transcript_new_lift
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (pub_bytes : Slice U8) (c1_root : Array U8 32#usize) :
    LiftOkWith (mapCoreResult (trSemanticTranscript h2) trR1WireError)
      (fun r => match r with | .Ok t => t.hash = h1 | .Err _ => True)
      (ProverAspis.r1_wire.SemanticTranscript.new d1 h1 pub_bytes c1_root)
      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.new d2 h2 pub_bytes c1_root) := by
  unfold ProverAspis.r1_wire.SemanticTranscript.new
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.new
  rw [← eq_r1_wire_DOMAIN]
  apply LiftOkWith.bind_eq; intro r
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
      have h := ok_inj_l hres; subst h; exact ⟨rfl, trivial⟩
  | Ok val =>
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        Aeneas.Std.lift, bind_ok] at hres ⊢
      obtain ⟨a1, ha1, hres⟩ := ok_of_bind_ok_l hres
      rw [← hd.digest_eq, ha1, bind_ok]
      have h := ok_inj_l hres; subst h
      exact ⟨rfl, rfl⟩

private theorem pa_sample_block_validated_lift
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (row : U8) (framed : Slice U8) :
    LiftOkWith (fun p => (mapCoreResult id trR1WireError p.1, trSemanticTranscript h2 p.2))
      (fun p => p.2.hash = h1)
      (ProverAspis.r1_wire.SemanticTranscript.sample_block_validated d1 t row framed)
      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated d2
        (trSemanticTranscript h2 t) row framed) := by
  unfold ProverAspis.r1_wire.SemanticTranscript.sample_block_validated
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated
  simp only [trSemanticTranscript, Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.ite
  · intro _; exact liftOk_ok rfl ht
  · intro _; rw [ht]
    intro res hres
    obtain ⟨ab, hab, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq, hab, bind_ok]
    obtain ⟨bl, hbl, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq, hbl, bind_ok]
    obtain ⟨st, hst, hres⟩ := ok_of_bind_ok_l hres
    rw [← hd.digest_eq, hst, bind_ok]
    have h := ok_inj_l hres; subst h
    exact ⟨rfl, rfl⟩

private theorem pa_semantic_validated_lift
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (rec : ProverAspis.r1_wire.ValidatedRecord) :
    LiftOkWith (fun p => (mapCoreResult trQM31 trR1WireError p.1, trSemanticTranscript h2 p.2))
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
  apply LiftOkWith.ite
  · intro _; exact liftOk_ok rfl ⟨trivial, ht⟩
  · intro _; rw [hfr, hfrx, bind_ok, bind_ok]
    apply LiftOkWith.bind (pa_sample_block_validated_lift hd t ht rec.row rec.framed)
    intro ⟨r, t1⟩ ht1
    apply LiftOkWith.bind (liftOkWith_try_branch id trR1WireError (fun _ => True) r (by cases r <;> trivial))
    intro cf _
    cases cf with
    | Continue val =>
        apply LiftOkWith.bind (sampler_qm31_sample_lift val); intro q hq
        exact liftOk_ok rfl ⟨hq, ht1⟩
    | Break res =>
        apply LiftOkWith.bind (liftOkWith_from_residual trQM31 trR1WireError PVQM31.CanonQM31 res)
        intro r1 hr1
        exact liftOk_ok rfl ⟨hr1, ht1⟩

private theorem pa_circle_validated_lift
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (rec : ProverAspis.r1_wire.ValidatedRecord) :
    LiftOkWith (fun p => (mapCoreResult trSecureCirclePoint trR1WireError p.1, trSemanticTranscript h2 p.2))
      (fun p => HasCanon.canon p.1 ∧ p.2.hash = h1)
      (ProverAspis.r1_wire.SemanticTranscript.circle_validated d1 t rec)
      (AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated d2
        (trSemanticTranscript h2 t) (trValidatedRecord rec)) := by
  unfold ProverAspis.r1_wire.SemanticTranscript.circle_validated
    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated
  have hrow : ProverAspis.r1_wire.ValidatedRecord.impl.row rec = ok rec.row := rfl
  have hrowx : AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row (trValidatedRecord rec) = ok rec.row := rfl
  have hfr : ProverAspis.r1_wire.ValidatedRecord.impl.framed rec = ok rec.framed := rfl
  have hfrx : AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed (trValidatedRecord rec) = ok rec.framed := rfl
  rw [hrow, hrowx, bind_ok, bind_ok]
  by_cases h25 : rec.row = 25#u8
  · rw [h25]
    change LiftOkWith _ _
      (do
        let s ← ProverAspis.r1_wire.ValidatedRecord.impl.framed rec
        let (r, self1) ← ProverAspis.r1_wire.SemanticTranscript.sample_block_validated d1 t 25#u8 s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
            let scp ← ProverAspis.sampler.circle_sample val ProverAspis.aspis_core.r0_transcript.CircleRow.First
            ok (core.result.Result.Ok scp, self1)
        | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ProverAspis.aspis_core.circle.SecureCirclePoint (core.convert.FromSame ProverAspis.r1_wire.Error) residual
            ok (r1, self1))
      (do
        let s ← AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed (trValidatedRecord rec)
        let (r, self1) ← AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated d2 (trSemanticTranscript h2 t) 25#u8 s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
            let scp ← AspisX1.aspis_r1_cost_probe.sampler.circle_sample val AspisX1.aspis_core.r0_transcript.CircleRow.First
            ok (core.result.Result.Ok scp, self1)
        | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              AspisX1.aspis_core.circle.SecureCirclePoint (core.convert.FromSame AspisX1.aspis_r1_cost_probe.r1_wire.Error) residual
            ok (r1, self1))
    rw [hfr, hfrx, bind_ok, bind_ok]
    apply LiftOkWith.bind (pa_sample_block_validated_lift hd t ht 25#u8 rec.framed)
    intro ⟨r, t1⟩ ht1
    apply LiftOkWith.bind (liftOkWith_try_branch id trR1WireError (fun _ => True) r (by cases r <;> trivial))
    intro cf _
    cases cf with
    | Continue val =>
        dsimp only
        apply LiftOkWith.bind (pa_circle_sample_lift val .First); intro scp hscp
        exact liftOk_ok rfl ⟨hscp, ht1⟩
    | Break res =>
        dsimp only
        apply LiftOkWith.bind (liftOkWith_from_residual trSecureCirclePoint trR1WireError HasCanon.canon res)
        intro r1 hr1
        exact liftOk_ok rfl ⟨hr1, ht1⟩
  · by_cases h26 : rec.row = 26#u8
    · rw [h26]
      change LiftOkWith _ _
        (do
          let s ← ProverAspis.r1_wire.ValidatedRecord.impl.framed rec
          let (r, self1) ← ProverAspis.r1_wire.SemanticTranscript.sample_block_validated d1 t 26#u8 s
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue val =>
              let scp ← ProverAspis.sampler.circle_sample val ProverAspis.aspis_core.r0_transcript.CircleRow.Second
              ok (core.result.Result.Ok scp, self1)
          | .Break residual =>
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ProverAspis.aspis_core.circle.SecureCirclePoint (core.convert.FromSame ProverAspis.r1_wire.Error) residual
              ok (r1, self1))
        (do
          let s ← AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed (trValidatedRecord rec)
          let (r, self1) ← AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated d2 (trSemanticTranscript h2 t) 26#u8 s
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue val =>
              let scp ← AspisX1.aspis_r1_cost_probe.sampler.circle_sample val AspisX1.aspis_core.r0_transcript.CircleRow.Second
              ok (core.result.Result.Ok scp, self1)
          | .Break residual =>
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                AspisX1.aspis_core.circle.SecureCirclePoint (core.convert.FromSame AspisX1.aspis_r1_cost_probe.r1_wire.Error) residual
              ok (r1, self1))
      rw [hfr, hfrx, bind_ok, bind_ok]
      apply LiftOkWith.bind (pa_sample_block_validated_lift hd t ht 26#u8 rec.framed)
      intro ⟨r, t1⟩ ht1
      apply LiftOkWith.bind (liftOkWith_try_branch id trR1WireError (fun _ => True) r (by cases r <;> trivial))
      intro cf _
      cases cf with
      | Continue val =>
          dsimp only
          apply LiftOkWith.bind (pa_circle_sample_lift val .Second); intro scp hscp
          exact liftOk_ok rfl ⟨hscp, ht1⟩
      | Break res =>
          dsimp only
          apply LiftOkWith.bind (liftOkWith_from_residual trSecureCirclePoint trR1WireError HasCanon.canon res)
          intro r1 hr1
          exact liftOk_ok rfl ⟨hr1, ht1⟩
    · intro out hout
      split at hout
      · rename_i heq; exact absurd heq h25
      · rename_i heq; exact absurd heq h26
      · have h := ok_inj_l hout; subst h
        split
        · rename_i heq; exact absurd heq h25
        · rename_i heq; exact absurd heq h26
        · exact ⟨rfl, trivial, ht⟩

theorem pa_r1_wire_begin_lift
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (p : ProverAspis.r1_wire.Prefix)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1) :
    LiftOkWith (fun res => (mapCoreResult trChallenges trR1WireError res.1, trSemanticTranscript h2 res.2))
      (fun res => HasCanon.canon res.1 ∧ res.2.hash = h1)
      (ProverAspis.r1_wire.begin d1 p t)
      (AspisX1.aspis_r1_cost_probe.r1_wire.begin d2 (trPrefix p) (trSemanticTranscript h2 t)) := by
  unfold ProverAspis.r1_wire.begin AspisX1.aspis_r1_cost_probe.r1_wire.begin
  have hrep10 : Array.repeat 10#usize AspisX1.aspis_core.field.QM31.ZERO =
      mapArray trQM31 (Array.repeat 10#usize ProverAspis.aspis_core.field.QM31.ZERO) := by
    rw [← trQM31_zero_l]; exact (mapArray_repeat trQM31 _).symm
  have hrep10_c : HasCanon.canon (Array.repeat 10#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
    canon_array_repeat canon_qm31_zero
  rw [hrep10]
  repeat
    first
    | rw [mapArray_set_m]
    | (apply LiftOkWith.bind_array_index_mut_qm31 _ _ (by decide))
    | (apply LiftOkWith.bind (pa_prefix_validated_record_lift p _); intro _ _)
    | (apply LiftOkWith.bind_prod (pa_semantic_validated_lift hd _ (by assumption) _); intro _ _ ⟨_, _⟩)
    | (apply liftOk_try_branch_cases;
       · assumption
       · intro res
         dsimp only [HasTr.tr]
         apply LiftOkWith.bind (liftOkWith_from_residual trChallenges trR1WireError CanonChallenges res)
         intro r_err hr_err
         exact liftOk_ok rfl ⟨by cases r_err <;> exact hr_err, by assumption⟩
       intro _ _; dsimp only [HasTr.tr])
    | (apply liftOkWith_try_branch_cases trQM31 trR1WireError PVQM31.CanonQM31;
       · assumption
       · intro res
         dsimp only
         apply LiftOkWith.bind (liftOkWith_from_residual trChallenges trR1WireError CanonChallenges res)
         intro r_err hr_err
         exact liftOk_ok rfl ⟨by cases r_err <;> exact hr_err, by assumption⟩
       intro _ _; dsimp only)
  apply liftOk_ok
  · simp [mapCoreResult, trChallenges, trSemanticTranscript, mapArray_set_m]
  · refine ⟨⟨by assumption, by assumption, by assumption, ?_, by assumption, by assumption⟩, by assumption⟩
    refine canon_array_set_m (canon_array_set_m (canon_array_set_m (canon_array_set_m
      (canon_array_set_m (canon_array_set_m (canon_array_set_m (canon_array_set_m
      (canon_array_set_m (canon_array_set_m hrep10_c (by assumption)) (by assumption))
      (by assumption)) (by assumption)) (by assumption)) (by assumption))
      (by assumption)) (by assumption)) (by assumption)) (by assumption)

/-! ## Section 4: `r0.Public.public_bytes` and `r1_semantic.public_transcript` -/

private theorem pa_public_semantic_lift
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) :
    LiftOkWith trSemanticPublic (fun _ => True)
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub)
      (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (trPublic pub)) := by
  cases pub with
  | Transfer p tr =>
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public
      exact liftOk_ok rfl trivial
  | Withdrawal p tr =>
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public
      exact liftOk_ok rfl trivial

private theorem pa_validate_fee_eq (amount : U32) (payout : Array U8 32#usize) :
    LiftOkWith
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
  apply LiftOkWith.bind_eq; intro i
  apply LiftOkWith.ite
  · intro _; exact liftOk_ok rfl trivial
  · intro _
    apply LiftOkWith.bind_eq; intro b
    apply LiftOkWith.ite
    · intro _; exact liftOk_ok rfl trivial
    · intro _; exact liftOk_ok rfl trivial

private theorem pa_public_bytes_fields_lift (out : alloc.vec.Vec U8) (values : Slice U32) :
    LiftOkWith (fun p => (mapCoreResult id trPrefixR0Error p.1, p.2)) (fun _ => True)
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out values)
      (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields out values) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields
  apply LiftOkWith.bind_eq; intro iter
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop
  exact LiftOkWith.loop (trS := id)
    (trR := fun p : (core.result.Result Unit ProverAspis.aspis_core.state_only_prefix.r0.Error) × alloc.vec.Vec U8 =>
      (mapCoreResult id trPrefixR0Error p.1, p.2))
    (PS := fun _ => True) (PR := fun _ => True)
    (fun ⟨it, o⟩ _ => by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.fields_loop.body
      rw [← pa_P_eq_x1]
      apply LiftOkWith.bind_eq; intro ⟨opt, it1⟩
      cases opt with
      | none => lift_ok_triv
      | some val =>
          apply LiftOkWith.ite
          · intro _; lift_ok_triv
          · intro _; simp only [Aeneas.Std.lift, bind_ok]
            apply LiftOkWith.bind_eq; intro o1
            lift_ok_triv)
    (iter, out) trivial

private theorem pa_public_bytes_frontier_lift (out : alloc.vec.Vec U8)
    (values : Array (Array U32 8#usize) 20#usize) :
    LiftOkWith (fun p => (mapCoreResult id trPrefixR0Error p.1, p.2)) (fun _ => True)
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier out values)
      (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier out values) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes.frontier
  simp only [Aeneas.Std.lift, bind_ok]
  repeat
    first
    | (apply LiftOkWith.bind_eq; intro _)
    | (apply LiftOkWith.bind_prod_r (pa_public_bytes_fields_lift _ _); intro _ _ _)
    | (apply liftOkWith_try_branch_cases id trPrefixR0Error (fun _ => True);
       · cases ‹core.result.Result Unit ProverAspis.aspis_core.state_only_prefix.r0.Error› <;> trivial
       · intro res
         dsimp only
         apply LiftOkWith.bind (liftOkWith_from_residual id trPrefixR0Error (fun _ => True) res); intro _ _
         lift_ok_triv
       intro _ _; dsimp only)
    | lift_ok_triv

theorem pa_public_bytes_lift
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) :
    LiftOk (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub)
      (AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes (trPublic pub)) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
  apply LiftOkWith.bind (pa_public_semantic_lift pub); intro p _
  simp only [trSemanticPublic, trLatePublic, trLiveSnapshot, trAfterstate]
  apply LiftOkWith.bind (pa_validate_fee_eq p.fee_amount p.fee_payout_token_account); intro r _
  have hmap : LiftOk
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
      lift_ok_triv)
  apply LiftOkWith.bind hmap; intro r1 hr1
  apply LiftOkWith.bind (LiftOk.try_branch r1 hr1)
  intro cf _
  cases cf with
  | Break res => dsimp only [HasTr.tr, mapOpsCF]; exact LiftOk.from_residual res
  | Continue _ =>
      dsimp only [HasTr.tr, mapOpsCF]
      cases p.variant <;> cases p.recipient <;> cases p.withdrawal_amount <;> cases p.destination <;> (
        simp only [trCompiledVariant, Aeneas.Std.lift, bind_ok]
        try rw [← pa_P_eq_x1]
        repeat
          first
          | (apply LiftOkWith.bind_prod_r (pa_public_bytes_fields_lift _ _); intro _ _ _)
          | (apply LiftOkWith.bind_prod_r (pa_public_bytes_frontier_lift _ _); intro _ _ _)
          | (apply liftOkWith_try_branch_cases id trPrefixR0Error (fun _ => True);
             · cases ‹core.result.Result Unit ProverAspis.aspis_core.state_only_prefix.r0.Error› <;> trivial
             · intro res; dsimp only
               intro out hout
               obtain ⟨h1', h2'⟩ := liftOkWith_from_residual (mapVec id) trPrefixR0Error HasCanon.canon res out hout
               cases out <;> exact ⟨by simpa [HasTr.tr, mapCoreResult, mapVec_id] using h1', by simpa [HasCanon.canon] using h2'⟩
             intro _ _; dsimp only)
          | (apply LiftOkWith.bind_eq; intro _)
          | (apply LiftOkWith.ite <;> intro _)
          | lift_ok_triv)

theorem pa_public_transcript_lift
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1_root : Array U8 32#usize) :
    LiftOkWith (mapCoreResult (trSemanticTranscript h2) trR1WireError)
      (fun r => match r with | .Ok t => t.hash = h1 | .Err _ => True)
      (ProverAspis.r1_semantic.public_transcript d1 pub h1 c1_root)
      (AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript d2 (trPublic pub) h2 c1_root) := by
  unfold ProverAspis.r1_semantic.public_transcript
    AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript
  apply LiftOkWith.bind (pa_public_bytes_lift pub); intro r _
  have hmap : LiftOk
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
      lift_ok_triv)
  apply LiftOkWith.bind hmap; intro r1 hr1
  apply LiftOkWith.bind (LiftOk.try_branch r1 hr1)
  intro cf _
  cases cf with
  | Break res =>
      dsimp only [HasTr.tr, mapOpsCF]
      intro out hout
      obtain ⟨h1', h2'⟩ := liftOkWith_from_residual (trSemanticTranscript h2) trR1WireError (fun t => t.hash = h1) res out hout
      cases out with
      | Ok _ => exact ⟨h1', h2'⟩
      | Err _ => exact ⟨h1', trivial⟩
  | Continue val =>
      dsimp only [HasTr.tr, mapOpsCF]; rw [mapVec_id]
      exact pa_sem_transcript_new_lift hd (alloc.vec.Vec.deref val) c1_root

/-! ## Section 5: `aspis_core.state_only_hiding.state_only_selected_mask_value` -/

private theorem pa_cm31_mul_i_lift (v : ProverAspis.aspis_core.field.CM31) (hv : PVQM31.CanonCM31 v) :
    LiftOk (ProverAspis.aspis_core.state_only_hiding.cm31_mul_i v)
      (AspisX1.aspis_core.state_only_hiding.cm31_mul_i (trCM31 v)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.cm31_mul_i
    AspisX1.aspis_core.state_only_hiding.cm31_mul_i
  apply LiftOkWith.bind (pa_m31_neg_lift v.b hv.2); intro m hm
  exact cm31_new_lift m v.a hm hv.1

private theorem pa_cm31_mul_r_lift (v : ProverAspis.aspis_core.field.CM31) (hv : PVQM31.CanonCM31 v) :
    LiftOk (ProverAspis.aspis_core.state_only_hiding.cm31_mul_r v)
      (AspisX1.aspis_core.state_only_hiding.cm31_mul_r (trCM31 v)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.cm31_mul_r
    AspisX1.aspis_core.state_only_hiding.cm31_mul_r
  apply LiftOkWith.bind (m31_add_lift v.a v.a hv.1 hv.1); intro m hm
  apply LiftOkWith.bind (m31_sub_lift m v.b hm hv.2); intro m1 hm1
  apply LiftOkWith.bind (m31_add_lift v.b v.b hv.2 hv.2); intro m2 hm2
  apply LiftOkWith.bind (m31_add_lift v.a m2 hv.1 hm2); intro m3 hm3
  exact cm31_new_lift m1 m3 hm1 hm3

private theorem pa_mul_tower_basis_lift (v : ProverAspis.aspis_core.field.QM31)
    (hv : PVQM31.CanonQM31 v) (k : Usize) :
    LiftOk (ProverAspis.aspis_core.state_only_hiding.mul_tower_basis v k)
      (AspisX1.aspis_core.state_only_hiding.mul_tower_basis (trQM31 v) k) := by
  unfold ProverAspis.aspis_core.state_only_hiding.mul_tower_basis
    AspisX1.aspis_core.state_only_hiding.mul_tower_basis
  cases hk : k.val with
  | zero => exact liftOk_ok rfl hv
  | succ n =>
    cases n with
    | zero =>
        apply LiftOkWith.bind (pa_cm31_mul_i_lift v.c0 hv.1); intro c0 hc0
        apply LiftOkWith.bind (pa_cm31_mul_i_lift v.c1 hv.2); intro c1 hc1
        exact liftOk_ok rfl ⟨hc0, hc1⟩
    | succ n =>
      cases n with
      | zero =>
          apply LiftOkWith.bind (pa_cm31_mul_r_lift v.c1 hv.2); intro c0 hc0
          exact liftOk_ok rfl ⟨hc0, hv.1⟩
      | succ n =>
        cases n with
        | zero =>
            apply LiftOkWith.bind (pa_cm31_mul_r_lift v.c1 hv.2); intro c hc
            apply LiftOkWith.bind (pa_cm31_mul_i_lift c hc); intro c0 hc0
            apply LiftOkWith.bind (pa_cm31_mul_i_lift v.c0 hv.1); intro c1 hc1
            exact liftOk_ok rfl ⟨hc0, hc1⟩
        | succ _ =>
            intro _ h; exact (fail_ne_ok_l _ _ h).elim

private theorem pa_mask_power_26_lift (x : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) :
    LiftOk (ProverAspis.aspis_core.state_only_hiding.mask_power_26 x)
      (AspisX1.aspis_core.state_only_hiding.mask_power_26 (trQM31 x)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.mask_power_26
    AspisX1.aspis_core.state_only_hiding.mask_power_26
  apply LiftOkWith.bind (qm31_square_lift x hx); intro x2 hx2
  apply LiftOkWith.bind (qm31_square_lift x2 hx2); intro x4 hx4
  apply LiftOkWith.bind (qm31_square_lift x4 hx4); intro x8 hx8
  apply LiftOkWith.bind (qm31_square_lift x8 hx8); intro x16 hx16
  apply LiftOkWith.bind (qm31_mul_lift x16 x8 hx16 hx8); intro q hq
  exact qm31_mul_lift q x2 hq hx2

private theorem pa_selected_mask_linears_lift
    (point : Array ProverAspis.aspis_core.field.QM31 10#usize) (hp : HasCanon.canon point) :
    LiftOk (ProverAspis.aspis_core.state_only_hiding.selected_mask_linears point)
      (AspisX1.aspis_core.state_only_hiding.selected_mask_linears (mapArray trQM31 point)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.selected_mask_linears
    AspisX1.aspis_core.state_only_hiding.selected_mask_linears
  have hrounds : ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS =
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS := by
    unfold ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS; rfl
  rw [← hrounds, ← trQM31_zero_l]
  have hloop : LiftOk
      (ProverAspis.aspis_core.state_only_hiding.selected_mask_linears_loop point
        ProverAspis.aspis_core.field.QM31.ZERO ProverAspis.aspis_core.field.QM31.ZERO
        ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS)
      (AspisX1.aspis_core.state_only_hiding.selected_mask_linears_loop (mapArray trQM31 point)
        (trQM31 ProverAspis.aspis_core.field.QM31.ZERO) (trQM31 ProverAspis.aspis_core.field.QM31.ZERO)
        ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS) := by
    unfold ProverAspis.aspis_core.state_only_hiding.selected_mask_linears_loop
      AspisX1.aspis_core.state_only_hiding.selected_mask_linears_loop
    apply LiftOkWith.loop (trS := HasTr.tr) (trR := HasTr.tr)
      (PS := HasCanon.canon) (PR := HasCanon.canon)
    · intro ⟨suf, wt, v⟩ ⟨hsuf, hwt, _⟩
      unfold ProverAspis.aspis_core.state_only_hiding.selected_mask_linears_loop.body
        AspisX1.aspis_core.state_only_hiding.selected_mask_linears_loop.body
      apply LiftOkWith.ite
      · intro _; simp only [Aeneas.Std.lift, bind_ok]
        apply LiftOkWith.bind (LiftOk.array_index_usize point _ hp); intro q hq
        apply LiftOkWith.bind (qm31_add_lift suf q hsuf hq); intro suf1 hsuf1
        apply LiftOkWith.ite
        · intro _; apply LiftOkWith.bind (qm31_add_lift wt suf1 hwt hsuf1); intro wt1 hwt1
          exact liftOk_ok rfl ⟨hsuf1, hwt1, trivial⟩
        · intro _; exact liftOk_ok rfl ⟨hsuf1, hwt, trivial⟩
      · intro _; exact liftOk_ok rfl ⟨hsuf, hwt⟩
    · exact ⟨canon_qm31_zero, canon_qm31_zero, trivial⟩
  apply LiftOkWith.bind hloop; intro ⟨suf, wt⟩ ⟨hsuf, hwt⟩
  apply LiftOkWith.bind (qm31_mul_m31_lift suf 3#u32 hsuf (by show (3#u32).val < 2147483647; decide)); intro q hq
  apply LiftOkWith.bind (qm31_mul_m31_lift wt 22#u32 hwt (by show (22#u32).val < 2147483647; decide)); intro q1 hq1
  apply LiftOkWith.bind (qm31_add_lift q q1 hq hq1); intro q2 hq2
  apply LiftOkWith.bind (qm31_mul_m31_lift suf 275#u32 hsuf (by show (275#u32).val < 2147483647; decide)); intro q3 hq3
  apply LiftOkWith.bind (qm31_mul_m31_lift wt 150#u32 hwt (by show (150#u32).val < 2147483647; decide)); intro q4 hq4
  apply LiftOkWith.bind (qm31_add_lift q3 q4 hq3 hq4); intro q5 hq5
  exact LiftOkWith.ok ⟨hq2, hq5⟩

theorem pa_state_only_selected_mask_value_lift
    (c1 : Array ProverAspis.aspis_core.field.QM31 16#usize) (hc1 : HasCanon.canon c1)
    (mc1 : Array ProverAspis.aspis_core.field.QM31 10#usize) (hmc1 : HasCanon.canon mc1)
    (eg : ProverAspis.aspis_core.field.QM31) (heg : PVQM31.CanonQM31 eg)
    (point : Array ProverAspis.aspis_core.field.QM31 10#usize) (hp : HasCanon.canon point) :
    LiftOk (ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value c1 mc1 eg point)
      (AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value
        (mapArray trQM31 c1) (mapArray trQM31 mc1) (trQM31 eg) (mapArray trQM31 point)) := by
  unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value
    AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value
  apply LiftOkWith.bind (pa_selected_mask_linears_lift point hp); intro ⟨lin, elin⟩ ⟨hlin, helin⟩
  have hrep : Array.repeat 27#usize AspisX1.aspis_core.field.QM31.ZERO =
      HasTr.tr (Array.repeat 27#usize ProverAspis.aspis_core.field.QM31.ZERO) := by
    rw [← trQM31_zero_l]; exact (mapArray_repeat trQM31 _).symm
  have hrep_c : HasCanon.canon (Array.repeat 27#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
    canon_array_repeat canon_qm31_zero
  have hC1 : ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS =
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS := by
    unfold ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS; rfl
  have hMC1 : ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS =
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS := by
    unfold ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS; rfl
  have hFE : ProverAspis.aspis_core.state_only_hiding.FACTOR_EXPONENTS =
      AspisX1.aspis_core.state_only_hiding.FACTOR_EXPONENTS := by
    unfold ProverAspis.aspis_core.state_only_hiding.FACTOR_EXPONENTS
      AspisX1.aspis_core.state_only_hiding.FACTOR_EXPONENTS; rfl
  have hMFE : ProverAspis.aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS =
      AspisX1.aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS := by
    unfold ProverAspis.aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS
      AspisX1.aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS; rfl
  have hFD : ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE =
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE := by
    unfold ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE
      AspisX1.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE; rfl
  rw [hrep, ← hC1, ← hMC1, ← hFD]
  have hloop0 : ∀ coeffs, HasCanon.canon coeffs →
      LiftOk
        (ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
          { start := 0#usize, «end» := ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS } c1 coeffs)
        (AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
          { start := 0#usize, «end» := ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS }
          (mapArray trQM31 c1) (HasTr.tr coeffs)) := by
    intro coeffs hco
    unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
      AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
    apply LiftOkWith.loop (trS := HasTr.tr) (trR := HasTr.tr) (PS := HasCanon.canon) (PR := HasCanon.canon)
    · intro ⟨it, a⟩ ⟨_, ha⟩
      unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body
        AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body
      rw [← hFE]
      apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
      cases o with
      | none => exact LiftOkWith.ok ha
      | some col =>
          apply LiftOkWith.bind (LiftOk.array_index_usize c1 col hc1); intro q hq
          simp only [Aeneas.Std.lift, bind_ok]
          apply LiftOkWith.bind (pa_mul_tower_basis_lift q hq _); intro q1 hq1
          apply LiftOkWith.bind_eq; intro i1
          apply LiftOkWith.bind (LiftOk.array_update a _ q1 ha hq1); intro a1 ha1
          exact LiftOkWith.ok ⟨trivial, ha1⟩
    · exact ⟨trivial, hco⟩
  have hloop1 : ∀ coeffs, HasCanon.canon coeffs →
      LiftOk
        (ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
          { start := 0#usize, «end» := ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS } mc1 coeffs)
        (AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
          { start := 0#usize, «end» := ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS }
          (mapArray trQM31 mc1) (HasTr.tr coeffs)) := by
    intro coeffs hco
    unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
      AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
    apply LiftOkWith.loop (trS := HasTr.tr) (trR := HasTr.tr) (PS := HasCanon.canon) (PR := HasCanon.canon)
    · intro ⟨it, a⟩ ⟨_, ha⟩
      unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body
        AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body
      rw [← hMFE]
      apply LiftOkWith.bind_eq; intro ⟨o, it1⟩
      cases o with
      | none => exact LiftOkWith.ok ha
      | some col =>
          apply LiftOkWith.bind (LiftOk.array_index_usize mc1 col hmc1); intro q hq
          simp only [Aeneas.Std.lift, bind_ok]
          apply LiftOkWith.bind (pa_mul_tower_basis_lift q hq _); intro q1 hq1
          apply LiftOkWith.bind_eq; intro i1
          apply LiftOkWith.bind (LiftOk.array_update a _ q1 ha hq1); intro a1 ha1
          exact LiftOkWith.ok ⟨trivial, ha1⟩
    · exact ⟨trivial, hco⟩
  apply LiftOkWith.bind (hloop0 _ hrep_c); intro coeffs1 hcoeffs1
  apply LiftOkWith.bind (hloop1 coeffs1 hcoeffs1); intro coeffs2 hcoeffs2
  obtain ⟨plin_pa, plin_x1, hplin_pa, hplin_x1, hplin_mul⟩ := pa_prepared_qm31_mul_eq_x1 lin hlin
  dsimp only [HasTr.tr]
  rw [hplin_pa, hplin_x1, bind_ok, bind_ok]
  apply LiftOkWith.bind (LiftOk.array_index_usize coeffs2 _ hcoeffs2); intro shared hshared
  have hloop2 : LiftOk
      (ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
        coeffs2 plin_pa shared
        ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE)
      (AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
        (HasTr.tr coeffs2) plin_x1 (trQM31 shared)
        ProverAspis.aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE) := by
    unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
      AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
    apply LiftOkWith.loop (trS := HasTr.tr) (trR := HasTr.tr) (PS := HasCanon.canon) (PR := HasCanon.canon)
    · intro ⟨sh, ex⟩ ⟨hsh, _⟩
      unfold ProverAspis.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body
        AspisX1.aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body
      apply LiftOkWith.ite
      · intro _; simp only [Aeneas.Std.lift, bind_ok]
        have hpmul : LiftOk (ProverAspis.aspis_core.field.PreparedQm31Multiplier.mul plin_pa sh)
            (AspisX1.aspis_core.field.PreparedQm31Multiplier.mul plin_x1 (trQM31 sh)) := by
          intro q hq
          obtain ⟨z, hz1, hz2, cz⟩ := hplin_mul sh hsh
          have hzq : q = z := ok_inj_l (hq.symm.trans hz1); subst hzq
          exact ⟨hz2, cz⟩
        apply LiftOkWith.bind hpmul; intro q hq
        apply LiftOkWith.bind (LiftOk.array_index_usize coeffs2 _ hcoeffs2); intro q1 hq1
        apply LiftOkWith.bind (qm31_add_lift q q1 hq hq1); intro sh1 hsh1
        exact liftOk_ok rfl ⟨hsh1, trivial⟩
      · intro _; exact liftOk_ok rfl hsh
    · exact ⟨hshared, trivial⟩
  apply LiftOkWith.bind hloop2; intro sh hsh
  apply LiftOkWith.bind (pa_mask_power_26_lift elin helin); intro q hq
  rw [← trQM31_one]
  apply LiftOkWith.bind (qm31_add_lift ProverAspis.aspis_core.field.QM31.ONE q canon_qm31_one hq); intro q1 hq1
  apply LiftOkWith.bind (qm31_mul_lift q1 eg hq1 heg); intro q2 hq2
  exact qm31_add_lift sh q2 hsh hq2

/-! ## Section 6: `r1_semantic` (All 7 Differing Declarations Closed!) -/

private theorem pa_qm31_add_abs_m (a b c : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) (hb : PVQM31.CanonQM31 b)
    (h : ProverAspis.aspis_core.field.QM31.add a b = ok c) :
    PVQM31.CanonQM31 c ∧
      AspisRefine.absQM31 (trQM31 c) = AspisRefine.absQM31 (trQM31 a) + AspisRefine.absQM31 (trQM31 b) := by
  have hx1 : AspisX1.aspis_core.field.QM31.add (trQM31 a) (trQM31 b) = ok (trQM31 c) := by
    rw [pa_qm31_add_eq_x1, h, mapRes_ok]
  obtain ⟨z, hz, cz, ez⟩ := AspisRefine.qm31_add_refines (trQM31 a) (trQM31 b) (canonQM31_tr a ha) (canonQM31_tr b hb)
  have hze : trQM31 c = z := ok_inj_l (hx1.symm.trans hz)
  exact ⟨canonQM31_of_tr (hze ▸ cz), hze ▸ ez⟩

private theorem pa_qm31_mul_abs_m (a b c : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) (hb : PVQM31.CanonQM31 b)
    (h : ProverAspis.aspis_core.field.QM31.mul a b = ok c) :
    PVQM31.CanonQM31 c ∧
      AspisRefine.absQM31 (trQM31 c) = AspisRefine.absQM31 (trQM31 a) * AspisRefine.absQM31 (trQM31 b) := by
  obtain ⟨z0, hz0_pa, hz0_x1, cz0⟩ := pa_qm31_mul_eq_x1 a b ha hb
  have hc0 : c = z0 := ok_inj_l (h.symm.trans hz0_pa); subst hc0
  obtain ⟨z, hz, cz, ez⟩ := AspisRefine.qm31_mul_refines (trQM31 a) (trQM31 b) (canonQM31_tr a ha) (canonQM31_tr b hb)
  have hze : trQM31 c = z := ok_inj_l (hz0_x1.symm.trans hz)
  exact ⟨cz0, hze ▸ ez⟩

private theorem canon_qm31_eq_of_abs_eq_m {a b : AspisX1.aspis_core.field.QM31}
    (ha : AspisRefine.CanonQM31 a) (hb : AspisRefine.CanonQM31 b)
    (heq : AspisRefine.absQM31 a = AspisRefine.absQM31 b) : a = b := by
  cases a with | mk ac0 ac1 =>
  cases b with | mk bc0 bc1 =>
  cases ac0 with | mk aa ab =>
  cases ac1 with | mk ac ad =>
  cases bc0 with | mk ba bb =>
  cases bc1 with | mk bc bd =>
  have h1 := AspisRefine.absM31_injective_on aa ba ha.1.1 hb.1.1 (congrArg (fun q => q.re.re) heq)
  have h2 := AspisRefine.absM31_injective_on ab bb ha.1.2 hb.1.2 (congrArg (fun q => q.re.im) heq)
  have h3 := AspisRefine.absM31_injective_on ac bc ha.2.1 hb.2.1 (congrArg (fun q => q.im.re) heq)
  have h4 := AspisRefine.absM31_injective_on ad bd ha.2.2 hb.2.2 (congrArg (fun q => q.im.im) heq)
  subst h1; subst h2; subst h3; subst h4; rfl

/-- **Diff 1-3 (`semantic_boundary` / `_loop` / `_loop.body`)**:
PA accumulates 29 canonical `QM31` values via `QM31.add`; X1 accumulates the 4 `M31` limbs in `U64`
and reduces once at the end via `M31.reduce_u64`. Both yield the identical canonical `QM31`. -/
theorem pa_semantic_boundary_lift
    (poly : Array ProverAspis.aspis_core.field.QM31 28#usize) (hp : HasCanon.canon poly) :
    LiftOk (ProverAspis.r1_semantic.semantic_boundary poly)
      (AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_boundary (mapArray trQM31 poly)) := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (acc : ProverAspis.aspis_core.field.QM31),
      28 - i.val = rem → i.val ≤ 28 → PVQM31.CanonQM31 acc →
      ∀ out, ProverAspis.r1_semantic.semantic_boundary_loop poly acc i = ok out →
      PVQM31.CanonQM31 out ∧
      AspisRefine.absQM31 (trQM31 out) =
        AspisRefine.absQM31 (trQM31 acc) + (((mapArray trQM31 poly).val.drop i.val).map AspisRefine.absQM31).sum := by
    intro rem
    induction rem with
    | zero =>
        intro i acc hrem hle hacc out hout
        have hi28 : i.val = 28 := by omega
        unfold ProverAspis.r1_semantic.semantic_boundary_loop at hout
        rw [loop_step_m] at hout; dsimp only at hout
        unfold ProverAspis.r1_semantic.semantic_boundary_loop.body at hout
        have hnot : ¬ (i < 28#usize) := by
          change ¬ (i.val < (28#usize).val); simp; omega
        simp only [hnot, ↓reduceIte, bind_ok] at hout
        have h := ok_inj_l hout; subst h
        have hdrop : (mapArray trQM31 poly).val.drop i.val = [] :=
          List.drop_eq_nil_iff.mpr (by rw [mapArray_val, List.length_map, poly.property]; simp; omega)
        rw [hdrop]; simp [hacc]
    | succ rem ih =>
        intro i acc hrem hle hacc out hout
        have hlt : i.val < 28 := by omega
        unfold ProverAspis.r1_semantic.semantic_boundary_loop at hout
        rw [loop_step_m] at hout; dsimp only at hout
        unfold ProverAspis.r1_semantic.semantic_boundary_loop.body at hout
        have hlt_u : i < 28#usize := by change i.val < (28#usize).val; simp; omega
        rw [if_pos hlt_u] at hout
        simp only [Aeneas.Std.lift] at hout
        obtain ⟨cf, hcf, hout⟩ := ok_of_bind_ok_l hout
        obtain ⟨q, hq, hcf⟩ := ok_of_bind_ok_l hcf
        have hq_eq : q = poly.val[i.val]'(by rw [poly.property]; simp; omega) := by
          unfold Array.index_usize at hq
          have hs : poly[i]? = some (poly.val[i.val]'(by rw [poly.property]; simp; omega)) :=
            List.getElem?_eq_getElem (by rw [poly.property]; simp; omega)
          rw [hs] at hq; exact (ok_inj_l hq).symm
        have hq_c : PVQM31.CanonQM31 q := by rw [hq_eq]; exact hp _ (List.getElem_mem _)
        obtain ⟨acc1, hacc1, hcf⟩ := ok_of_bind_ok_l hcf
        obtain ⟨hacc1_c, hacc1_abs⟩ := pa_qm31_add_abs_m acc q acc1 hacc hq_c hacc1
        rw [bind_ok] at hcf
        let i1 := UScalar.wrapping_add i 1#usize
        have hcf_eq : cf = .cont (acc1, i1) := (ok_inj_l hcf).symm
        subst hcf_eq
        dsimp only at hout
        have hi1_val : i1.val = i.val + 1 := by
          have hsz := PlatformWord.usize_size_ge
          rw [UScalar.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simp; omega)]; simp
        have hout' : ProverAspis.r1_semantic.semantic_boundary_loop poly acc1 i1 = ok out := by
          unfold ProverAspis.r1_semantic.semantic_boundary_loop; exact hout
        obtain ⟨hout_c, hout_abs⟩ := ih i1 acc1 (by omega) (by omega) hacc1_c out hout'
        refine ⟨hout_c, ?_⟩
        rw [hout_abs, hacc1_abs, hi1_val]
        have hlen_m : i.val < (mapArray trQM31 poly).val.length := by
          rw [mapArray_val, List.length_map, poly.property]; simp; omega
        rw [List.drop_eq_getElem_cons hlen_m]
        simp only [List.map_cons, List.sum_cons, mapArray_val, List.getElem_map, hq_eq]
        ring
  intro out hout
  unfold ProverAspis.r1_semantic.semantic_boundary at hout
  obtain ⟨b0, hb0, hout⟩ := ok_of_bind_ok_l hout
  have hb0_eq : b0 = poly.val[0]'(by rw [poly.property]; decide) := by
    simp [Array.index_usize] at hb0; exact hb0.symm
  have hb0_c : PVQM31.CanonQM31 b0 := by rw [hb0_eq]; exact hp _ (List.getElem_mem _)
  obtain ⟨hout_c, hout_abs⟩ := hloop 28 0#usize b0 (by decide) (by decide) hb0_c out hout
  obtain ⟨z_x1, hz_x1, cz_x1, ez_x1⟩ :=
    AspisRefine.Semantic.semantic_boundary_refines (mapArray trQM31 poly)
  have habs_eq : AspisRefine.absQM31 (trQM31 out) = AspisRefine.absQM31 z_x1 := by
    rw [hout_abs, ez_x1]
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, AspisRefine.Semantic.arrayAt,
      mapArray_val, List.getElem_map, hb0_eq]
  have hzeq : z_x1 = trQM31 out :=
    canon_qm31_eq_of_abs_eq_m cz_x1 (canonQM31_tr out hout_c) habs_eq.symm
  refine ⟨?_, hout_c⟩
  show AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_boundary (mapArray trQM31 poly) = ok (trQM31 out)
  exact hzeq ▸ hz_x1

/-- **Diff 4 (`semantic_value_loop.body`)**:
PA computes `QM31.mul value q` followed by `QM31.add q1 q2`; X1 computes fused `QM31.mul_add value q q2`.
Discharged via `AspisRefine.qm31_mul_add_refines`. -/
theorem pa_semantic_value_lift
    (poly : Array ProverAspis.aspis_core.field.QM31 28#usize) (hp : HasCanon.canon poly)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize) (ha : HasCanon.canon alpha)
    (round : Usize) :
    LiftOk (ProverAspis.r1_semantic.semantic_value poly alpha round)
      (AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_value
        (mapArray trQM31 poly) (mapArray trQM31 alpha) round) := by
  unfold ProverAspis.r1_semantic.semantic_value AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_value
    ProverAspis.r1_semantic.semantic_value_loop AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_value_loop
  rw [← trQM31_zero_l]
  apply LiftOkWith.loop (trS := HasTr.tr) (trR := HasTr.tr) (PS := HasCanon.canon) (PR := HasCanon.canon)
  · intro ⟨val, i⟩ ⟨hval, _⟩
    unfold ProverAspis.r1_semantic.semantic_value_loop.body
      AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_value_loop.body
    apply LiftOkWith.ite
    · intro _; simp only [Aeneas.Std.lift, bind_ok]
      apply LiftOkWith.bind (LiftOk.array_index_usize alpha round ha); intro q hq
      intro cf hcf
      obtain ⟨q1, hq1, hcf⟩ := ok_of_bind_ok_l hcf
      obtain ⟨q2, hq2, hcf⟩ := ok_of_bind_ok_l hcf
      obtain ⟨val1, hval1, hcf⟩ := ok_of_bind_ok_l hcf
      have hcf_eq := ok_inj_l hcf; subst hcf_eq
      obtain ⟨hq2_x1, hq2_c⟩ := LiftOk.array_index_usize poly _ hp q2 hq2
      obtain ⟨hq1_c, hq1_abs⟩ := pa_qm31_mul_abs_m val q q1 hval hq hq1
      obtain ⟨hval1_c, hval1_abs⟩ := pa_qm31_add_abs_m q1 q2 val1 hq1_c hq2_c hval1
      obtain ⟨z_x1, hz_x1, cz_x1, ez_x1⟩ :=
        AspisRefine.qm31_mul_add_refines (trQM31 val) (trQM31 q) (trQM31 q2)
          (canonQM31_tr val hval) (canonQM31_tr q hq) (canonQM31_tr q2 hq2_c)
      have hzeq : z_x1 = trQM31 val1 :=
        canon_qm31_eq_of_abs_eq_m cz_x1 (canonQM31_tr val1 hval1_c)
          (by rw [ez_x1, hval1_abs, hq1_abs])
      rw [hzeq] at hz_x1
      change (do
        let q1 ← (mapArray trQM31 poly).index_usize (UScalar.wrapping_sub i 1#usize)
        let value1 ← AspisX1.aspis_core.field.QM31.mul_add (trQM31 val) (trQM31 q) q1
        ok (ControlFlow.cont (value1, UScalar.wrapping_sub i 1#usize))) =
          ok (ControlFlow.cont (trQM31 val1, UScalar.wrapping_sub i 1#usize)) ∧
        (PVQM31.CanonQM31 val1 ∧ True)
      rw [show Array.index_usize (mapArray trQM31 poly) (UScalar.wrapping_sub i 1#usize) = ok (trQM31 q2) from hq2_x1,
          bind_ok, hz_x1, bind_ok]
      exact ⟨rfl, hval1_c, trivial⟩
    · intro _; exact liftOk_ok rfl hval
  · exact ⟨canon_qm31_zero, trivial⟩

/-- **Diff 5-6 (`semantic_round` / `semantic_rounds`, Ok-path specialization)**:
If PA `semantic_round` succeeds with `Ok (val, alpha1, t1, rc1)`, X1 `semantic_round` succeeds with
`Ok (trQM31 val, mapArray trQM31 alpha1, trSemanticTranscript h2 t1)` and preserves canonicality. -/
theorem pa_semantic_round_ok_implies_x1
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (p : ProverAspis.r1_wire.Prefix)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize) (ha : HasCanon.canon alpha)
    (running : ProverAspis.aspis_core.field.QM31) (hrun : PVQM31.CanonQM31 running)
    (round : Usize)
    (rc : Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize)
    (val : ProverAspis.aspis_core.field.QM31)
    (alpha1 : Array ProverAspis.aspis_core.field.QM31 10#usize)
    (t1 : ProverAspis.r1_wire.SemanticTranscript H1)
    (rc1 : Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize)
    (hpa : ProverAspis.r1_semantic.semantic_round d1 p t alpha running round rc =
      ok (.Ok (val, alpha1, t1, rc1))) :
    AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_round d2
      (trPrefix p) (trSemanticTranscript h2 t) (mapArray trQM31 alpha) (trQM31 running) round =
      ok (.Ok (trQM31 val, mapArray trQM31 alpha1, trSemanticTranscript h2 t1)) ∧
    PVQM31.CanonQM31 val ∧ HasCanon.canon alpha1 ∧ t1.hash = h1 := by
  unfold ProverAspis.r1_semantic.semantic_round at hpa
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_round
  simp only [Aeneas.Std.lift, bind_ok] at hpa ⊢
  obtain ⟨r, hr, hpa⟩ := ok_of_bind_ok_l hpa
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hpa
  | Ok vr =>
      have hr_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) _ =
          ok (.Ok (trValidatedRecord vr)) :=
        (pa_prefix_validated_record_lift p _ (.Ok vr) hr).1
      rw [hr_x1, bind_ok]
      rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
      obtain ⟨r1, hr1, hpa⟩ := ok_of_bind_ok_l hpa
      cases r1 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at hpa
      | Ok poly =>
          obtain ⟨hr1_x1, hpoly_c_idx⟩ := pa_decode_k_ok_implies_x1 28#usize vr 0#usize poly (by decide) hr1
          have hpoly_c : HasCanon.canon poly := by
            intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            exact hpoly_c_idx j (by simpa using hj)
          rw [hr1_x1, bind_ok]
          rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
          obtain ⟨bd, hbd, hpa⟩ := ok_of_bind_ok_l hpa
          obtain ⟨hbd_x1, hbd_c⟩ := pa_semantic_boundary_lift poly hpoly_c bd hbd
          dsimp only [HasTr.tr] at hbd_x1
          rw [hbd_x1, bind_ok]
          obtain ⟨b, hb, hpa⟩ := ok_of_bind_ok_l hpa
          rw [← pa_qm31_ne_eq, hb, bind_ok]
          cases b with
          | true => cases ok_inj_l hpa
          | false =>
              rw [if_neg (by decide : ¬ (false = true))] at hpa ⊢
              rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
              obtain ⟨⟨r2, t1'⟩, hr2, hpa⟩ := ok_of_bind_ok_l hpa
              cases r2 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, bind_tc_ok] at hpa
              | Ok v1 =>
                  obtain ⟨hr2_x1, hv1_c, ht1'_h⟩ :=
                    pa_semantic_validated_lift hd t ht vr (.Ok v1, t1') hr2
                  have hr2_x1' : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated d2
                      (trSemanticTranscript h2 t) (trValidatedRecord vr) =
                      ok (.Ok (trQM31 v1), trSemanticTranscript h2 t1') := hr2_x1
                  rw [hr2_x1', bind_ok]
                  rw [let_prod_branch_ok_k] at hpa ⊢; dsimp only at hpa ⊢
                  obtain ⟨a1', ha1', hpa⟩ := ok_of_bind_ok_l hpa
                  obtain ⟨ha1'_x1, ha1'_c⟩ := LiftOk.array_update alpha round v1 ha hv1_c a1' ha1'
                  dsimp only [HasTr.tr] at ha1'_x1
                  rw [ha1'_x1, bind_ok]
                  obtain ⟨val', hval', hpa⟩ := ok_of_bind_ok_l hpa
                  obtain ⟨hval'_x1, hval'_c⟩ := pa_semantic_value_lift poly hpoly_c a1' ha1'_c round val' hval'
                  dsimp only [HasTr.tr] at hval'_x1
                  rw [hval'_x1, bind_ok]
                  obtain ⟨rc1', _, hpa⟩ := ok_of_bind_ok_l hpa
                  have heq := ok_inj_l hpa
                  injection heq with heq
                  obtain ⟨rfl, rfl, rfl, rfl⟩ : val' = val ∧ a1' = alpha1 ∧ t1' = t1 ∧ rc1' = rc1 := by
                    simpa [Prod.mk.injEq] using heq
                  exact ⟨rfl, hval'_c, ha1'_c, ht1'_h⟩

theorem pa_semantic_rounds_ok_implies_x1
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (p : ProverAspis.r1_wire.Prefix)
    (t : ProverAspis.r1_wire.SemanticTranscript H1) (ht : t.hash = h1)
    (running : ProverAspis.aspis_core.field.QM31)
    (alpha : Array ProverAspis.aspis_core.field.QM31 10#usize)
    (t_out : ProverAspis.r1_wire.SemanticTranscript H1)
    (rc_out : Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize)
    (hpa : ProverAspis.r1_semantic.semantic_rounds d1 p t =
      ok (.Ok (running, alpha, t_out, rc_out))) :
    AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_rounds d2 (trPrefix p) (trSemanticTranscript h2 t) =
      ok (.Ok (trQM31 running, mapArray trQM31 alpha, trSemanticTranscript h2 t_out)) ∧
    PVQM31.CanonQM31 running ∧ HasCanon.canon alpha ∧ t_out.hash = h1 := by
  unfold ProverAspis.r1_semantic.semantic_rounds at hpa
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_rounds
  obtain ⟨r0, hr0, hpa⟩ := ok_of_bind_ok_l hpa
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok] at hpa
  | Ok vr0 =>
      have hr0_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) 14#u8 =
          ok (.Ok (trValidatedRecord vr0)) :=
        (pa_prefix_validated_record_lift p 14#u8 (.Ok vr0) hr0).1
      rw [hr0_x1, bind_ok]
      rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
      obtain ⟨r1, hr1, hpa⟩ := ok_of_bind_ok_l hpa
      cases r1 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at hpa
      | Ok val0 =>
          obtain ⟨hr1_x1, hval0_c_idx⟩ := pa_decode_k_ok_implies_x1 1#usize vr0 0#usize val0 (by decide) hr1
          have hval0_c : HasCanon.canon val0 := by
            intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            exact hval0_c_idx j (by simpa using hj)
          rw [hr1_x1, bind_ok]
          rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
          obtain ⟨run0, hrun0, hpa⟩ := ok_of_bind_ok_l hpa
          obtain ⟨hrun0_x1, hrun0_c⟩ := LiftOk.array_index_usize val0 0#usize hval0_c run0 hrun0
          dsimp only [HasTr.tr] at hrun0_x1
          rw [hrun0_x1, bind_ok]
          have hrep10 : Array.repeat 10#usize AspisX1.aspis_core.field.QM31.ZERO =
              mapArray trQM31 (Array.repeat 10#usize ProverAspis.aspis_core.field.QM31.ZERO) := by
            rw [← trQM31_zero_l]; exact (mapArray_repeat trQM31 _).symm
          have hrep10_c : HasCanon.canon (Array.repeat 10#usize ProverAspis.aspis_core.field.QM31.ZERO) :=
            canon_array_repeat canon_qm31_zero
          rw [hrep10]
          have hround : ∀ {t_i a_i r_i rnd rc_i}
              {k_pa : core.ops.control_flow.ControlFlow (core.result.Result Never ProverAspis.r1_wire.Error)
                (ProverAspis.aspis_core.field.QM31 × Array ProverAspis.aspis_core.field.QM31 10#usize ×
                  ProverAspis.r1_wire.SemanticTranscript H1 ×
                  Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize) →
                Result (core.result.Result
                  (ProverAspis.aspis_core.field.QM31 × Array ProverAspis.aspis_core.field.QM31 10#usize ×
                    ProverAspis.r1_wire.SemanticTranscript H1 ×
                    Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize)
                  ProverAspis.r1_wire.Error)}
              {k_x1 : core.ops.control_flow.ControlFlow (core.result.Result Never AspisX1.aspis_r1_cost_probe.r1_wire.Error)
                (AspisX1.aspis_core.field.QM31 × Array AspisX1.aspis_core.field.QM31 10#usize ×
                  AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2) →
                Result (core.result.Result
                  (AspisX1.aspis_core.field.QM31 × Array AspisX1.aspis_core.field.QM31 10#usize ×
                    AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript H2)
                  AspisX1.aspis_r1_cost_probe.r1_wire.Error)},
              t_i.hash = h1 → HasCanon.canon a_i → PVQM31.CanonQM31 r_i →
              (∀ res, k_pa (core.ops.control_flow.ControlFlow.Break res) ≠
                ok (core.result.Result.Ok (running, alpha, t_out, rc_out))) →
              (Aeneas.Std.bind (ProverAspis.r1_semantic.semantic_round d1 p t_i a_i r_i rnd rc_i)
                (fun r_s => Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r_s) k_pa)) =
                ok (core.result.Result.Ok (running, alpha, t_out, rc_out)) →
              (∀ v_s a_s t_s rc_s, PVQM31.CanonQM31 v_s → HasCanon.canon a_s → t_s.hash = h1 →
                k_pa (.Continue (v_s, a_s, t_s, rc_s)) =
                  ok (core.result.Result.Ok (running, alpha, t_out, rc_out)) →
                k_x1 (.Continue (trQM31 v_s, mapArray trQM31 a_s, trSemanticTranscript h2 t_s)) =
                  ok (core.result.Result.Ok (trQM31 running, mapArray trQM31 alpha, trSemanticTranscript h2 t_out)) ∧
                PVQM31.CanonQM31 running ∧ HasCanon.canon alpha ∧ t_out.hash = h1) →
              (Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_round d2
                  (trPrefix p) (trSemanticTranscript h2 t_i) (mapArray trQM31 a_i) (trQM31 r_i) rnd)
                (fun r_s => Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch r_s) k_x1)) =
                ok (core.result.Result.Ok (trQM31 running, mapArray trQM31 alpha, trSemanticTranscript h2 t_out)) ∧
              PVQM31.CanonQM31 running ∧ HasCanon.canon alpha ∧ t_out.hash = h1 := by
            intro t_i a_i r_i rnd rc_i k_pa k_x1 ht' ha' hr' hbrk hpa' hcont
            obtain ⟨r_s, hr_s, hpa'⟩ := ok_of_bind_ok_l hpa'
            cases r_s with
            | Err e =>
                unfold core.result.Result.Insts.CoreOpsTry.branch at hpa'
                rw [bind_ok] at hpa'
                exact (hbrk (.Err e) hpa').elim
            | Ok tup =>
                rcases tup with ⟨v_s, a_s, t_s, rc_s⟩
                obtain ⟨hx1_s, hv_s, ha_s, ht_s⟩ :=
                  pa_semantic_round_ok_implies_x1 hd p t_i ht' a_i ha' r_i hr' rnd rc_i v_s a_s t_s rc_s hr_s
                rw [hx1_s, bind_ok, branch_ok_bind_k]
                rw [branch_ok_bind_k] at hpa'
                exact hcont v_s a_s t_s rc_s hv_s ha_s ht_s hpa'
          have hbrk_gen : ∀ res,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (ProverAspis.aspis_core.field.QM31 × Array ProverAspis.aspis_core.field.QM31 10#usize ×
                  ProverAspis.r1_wire.SemanticTranscript H1 ×
                  Array (Array ProverAspis.aspis_core.field.QM31 3#usize) 10#usize)
                (core.convert.FromSame ProverAspis.r1_wire.Error) res ≠
                ok (.Ok (running, alpha, t_out, rc_out)) := by
            intro res h; cases res with
            | Ok n => nomatch n
            | Err e =>
                unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  core.convert.FromSame core.convert.FromSame.from at h
                simp only [bind_ok, bind_tc_ok] at h; cases ok_inj_l h
          refine hround ht hrep10_c hrun0_c hbrk_gen hpa (fun v0 a0 t0 rc0 hv0 ha0 ht0 hpa => ?_)
          refine hround ht0 ha0 hv0 hbrk_gen hpa (fun v1 a1 t1 rc1 hv1 ha1 ht1 hpa => ?_)
          refine hround ht1 ha1 hv1 hbrk_gen hpa (fun v2 a2 t2 rc2 hv2 ha2 ht2 hpa => ?_)
          refine hround ht2 ha2 hv2 hbrk_gen hpa (fun v3 a3 t3 rc3 hv3 ha3 ht3 hpa => ?_)
          refine hround ht3 ha3 hv3 hbrk_gen hpa (fun v4 a4 t4 rc4 hv4 ha4 ht4 hpa => ?_)
          refine hround ht4 ha4 hv4 hbrk_gen hpa (fun v5 a5 t5 rc5 hv5 ha5 ht5 hpa => ?_)
          refine hround ht5 ha5 hv5 hbrk_gen hpa (fun v6 a6 t6 rc6 hv6 ha6 ht6 hpa => ?_)
          refine hround ht6 ha6 hv6 hbrk_gen hpa (fun v7 a7 t7 rc7 hv7 ha7 ht7 hpa => ?_)
          refine hround ht7 ha7 hv7 hbrk_gen hpa (fun v8 a8 t8 rc8 hv8 ha8 ht8 hpa => ?_)
          refine hround ht8 ha8 hv8 hbrk_gen hpa (fun v9 a9 t9 rc9 hv9 ha9 ht9 hpa => ?_)
          have heq := ok_inj_l hpa
          injection heq with heq
          obtain ⟨rfl, rfl, rfl, rfl⟩ : v9 = running ∧ a9 = alpha ∧ t9 = t_out ∧ rc9 = rc_out := by
            simpa [Prod.mk.injEq] using heq
          exact ⟨rfl, hv9, ha9, ht9⟩

theorem pa_r1_semantic_claims_ok_implies_x1
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBoxX1 : X1BoxClaims3Ok)
    (p : ProverAspis.r1_wire.Prefix)
    (claims : Array (Array ProverAspis.aspis_core.field.QM31 29#usize) 3#usize)
    (hpa : ProverAspis.r1_semantic.claims p = ok (.Ok claims)) :
    AspisX1.aspis_r1_cost_probe.r1_semantic.claims (trPrefix p) =
      ok (.Ok (mapArray (mapArray trQM31) claims)) ∧
    HasCanon.canon claims := by
  unfold ProverAspis.r1_semantic.claims at hpa
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.claims
  obtain ⟨r, hr, hpa⟩ := ok_of_bind_ok_l hpa
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hpa
  | Ok vr =>
      have hr_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) 25#u8 =
          ok (.Ok (trValidatedRecord vr)) :=
        (pa_prefix_validated_record_lift p 25#u8 (.Ok vr) hr).1
      rw [hr_x1, bind_ok]
      rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
      -- PA allocated `val1 : Array (Array QM31 29#usize) 3#usize`
      obtain ⟨r1, _, hpa⟩ := ok_of_bind_ok_l hpa
      obtain ⟨r2, hr2, hpa⟩ := ok_of_bind_ok_l hpa
      cases r2 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at hpa
      | Ok val_v =>
          rw [branch_ok_bind_k] at hpa; dsimp only at hpa
          obtain ⟨s_pa, _, hpa⟩ := ok_of_bind_ok_l hpa
          obtain ⟨r3, _, hpa⟩ := ok_of_bind_ok_l hpa
          obtain ⟨r4, hr4, hpa⟩ := ok_of_bind_ok_l hpa
          cases r4 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok] at hpa
          | Ok val1_pa =>
              rw [branch_ok_bind_k] at hpa; dsimp only at hpa
              -- X1 allocates `val1_x1 : Array (Array QM31 29#usize) 3#usize` via `heap.filled` + `hBoxX1`
              have hcl29_x1 :
                  (Array.Insts.CoreMarkerCopy 29#usize AspisX1.aspis_core.field.QM31.Insts.CoreMarkerCopy).cloneInst.clone
                    (Array.repeat 29#usize AspisX1.aspis_core.field.QM31.ZERO) =
                    ok (Array.repeat 29#usize AspisX1.aspis_core.field.QM31.ZERO) := by
                obtain ⟨a', ha', heq⟩ := wp_to_ok_l
                  (core.array.CloneArray.clone_spec AspisX1.aspis_core.field.QM31.Insts.CoreCloneClone
                    (Array.repeat 29#usize AspisX1.aspis_core.field.QM31.ZERO) (fun _ _ => rfl))
                exact heq ▸ ha'
              obtain ⟨v_x1, hv_x1, hv_val⟩ := x1_heap_filled_ok hResX1 hSmallX1
                (Array.Insts.CoreMarkerCopy 29#usize AspisX1.aspis_core.field.QM31.Insts.CoreMarkerCopy)
                3#usize (Array.repeat 29#usize AspisX1.aspis_core.field.QM31.ZERO) (by decide) hcl29_x1
              have hv_len : v_x1.val.length = 3 := by rw [hv_val]; decide
              obtain ⟨s_x1, val1_x1, hs_x1, hbox_x1⟩ := hBoxX1 v_x1 hv_len
              rw [hv_x1, bind_ok]
              simp only [core.result.Result.map_err, bind_ok]
              rw [branch_ok_bind_k]; dsimp only
              rw [hs_x1, bind_ok, hbox_x1, bind_ok]
              simp only [core.result.Result.map_err, bind_ok]
              rw [branch_ok_bind_k]; dsimp only
              -- Decode rows 0, 1, 2
              obtain ⟨r5, hr5, hpa⟩ := ok_of_bind_ok_l hpa
              cases r5 with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at hpa
              | Ok c0 =>
                  obtain ⟨hr5_x1, hc0_idx⟩ := pa_decode_k_ok_implies_x1 29#usize vr 0#usize c0 (by decide) hr5
                  have hc0 : HasCanon.canon c0 := by
                    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                    exact hc0_idx j (by simpa using hj)
                  rw [hr5_x1, bind_ok]
                  rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                  obtain ⟨⟨_, back0⟩, hmut0, hpa⟩ := ok_of_bind_ok_l hpa
                  have hmut0_pa : Array.index_mut_usize val1_pa 0#usize =
                      ok (val1_pa.val[0]'(by simp), val1_pa.set 0#usize) := by
                    have hspec := Array.index_mut_usize_spec val1_pa 0#usize (by simp)
                    obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l hspec
                    rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
                  have hback0 : back0 = val1_pa.set 0#usize := congrArg Prod.snd (ok_inj_l (hmut0.symm.trans hmut0_pa))
                  subst hback0
                  have hmut0_x1 : Array.index_mut_usize val1_x1 0#usize =
                      ok (val1_x1.val[0]'(by simp), val1_x1.set 0#usize) := by
                    have hspec := Array.index_mut_usize_spec val1_x1 0#usize (by simp)
                    obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l hspec
                    rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
                  rw [hmut0_x1, bind_ok]
                  rw [let_prod2_eq] at hpa ⊢
                  obtain ⟨r6, hr6, hpa⟩ := ok_of_bind_ok_l hpa
                  cases r6 with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from, bind_tc_ok] at hpa
                  | Ok c1 =>
                      obtain ⟨hr6_x1, hc1_idx⟩ := pa_decode_k_ok_implies_x1 29#usize vr 29#usize c1 (by decide) hr6
                      have hc1 : HasCanon.canon c1 := by
                        intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                        exact hc1_idx j (by simpa using hj)
                      rw [hr6_x1, bind_ok]
                      rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                      obtain ⟨⟨_, back1⟩, hmut1, hpa⟩ := ok_of_bind_ok_l hpa
                      have hmut1_pa : Array.index_mut_usize (val1_pa.set 0#usize c0) 1#usize =
                          ok ((val1_pa.set 0#usize c0).val[1]'(by simp), (val1_pa.set 0#usize c0).set 1#usize) := by
                        have hspec := Array.index_mut_usize_spec (val1_pa.set 0#usize c0) 1#usize (by simp)
                        obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l hspec
                        rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
                      have hback1 : back1 = (val1_pa.set 0#usize c0).set 1#usize :=
                        congrArg Prod.snd (ok_inj_l (hmut1.symm.trans hmut1_pa))
                      subst hback1
                      have hmut1_x1 : Array.index_mut_usize (val1_x1.set 0#usize (mapArray trQM31 c0)) 1#usize =
                          ok ((val1_x1.set 0#usize (mapArray trQM31 c0)).val[1]'(by simp),
                              (val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize) := by
                        have hspec := Array.index_mut_usize_spec (val1_x1.set 0#usize (mapArray trQM31 c0)) 1#usize (by simp)
                        obtain ⟨p0, hp0, hp1, hp2⟩ := wp_to_ok_l hspec
                        rw [hp0]; exact congrArg ok (Prod.ext hp1 hp2)
                      rw [hmut1_x1, bind_ok]
                      rw [let_prod2_eq] at hpa ⊢
                      obtain ⟨r7, hr7, hpa⟩ := ok_of_bind_ok_l hpa
                      cases r7 with
                      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame.from, bind_tc_ok] at hpa
                      | Ok c2 =>
                          obtain ⟨hr7_x1, hc2_idx⟩ := pa_decode_k_ok_implies_x1 29#usize vr 58#usize c2 (by decide) hr7
                          have hc2 : HasCanon.canon c2 := by
                            intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                            exact hc2_idx j (by simpa using hj)
                          rw [hr7_x1, bind_ok]
                          rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                          obtain ⟨out2_pa, hupd2, hpa⟩ := ok_of_bind_ok_l hpa
                          have hupd2_pa : Array.update ((val1_pa.set 0#usize c0).set 1#usize c1) 2#usize c2 =
                              ok (((val1_pa.set 0#usize c0).set 1#usize c1).set 2#usize c2) := by
                            obtain ⟨a', ha', heq⟩ := wp_to_ok_l (Array.update_spec ((val1_pa.set 0#usize c0).set 1#usize c1) 2#usize c2 (by simp))
                            exact heq ▸ ha'
                          have hout2_eq : out2_pa = ((val1_pa.set 0#usize c0).set 1#usize c1).set 2#usize c2 :=
                            ok_inj_l (hupd2.symm.trans hupd2_pa)
                          subst hout2_eq
                          have hupd2_x1 : Array.update
                              ((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1))
                              2#usize (mapArray trQM31 c2) =
                              ok (((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1)).set 2#usize (mapArray trQM31 c2)) := by
                            obtain ⟨a', ha', heq⟩ := wp_to_ok_l
                              (Array.update_spec ((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1)) 2#usize (mapArray trQM31 c2) (by simp))
                            exact heq ▸ ha'
                          rw [hupd2_x1, bind_ok]
                          have hcl_eq : (((val1_pa.set 0#usize c0).set 1#usize c1).set 2#usize c2) = claims := by
                            have := ok_inj_l hpa; injection this
                          subst hcl_eq
                          have hval_list : (((val1_pa.set 0#usize c0).set 1#usize c1).set 2#usize c2).val = [c0, c1, c2] := by
                            apply List.ext_getElem (by simp)
                            intro j hj1 hj2
                            have hj3 : j < 3 := by simpa using hj2
                            interval_cases j <;> simp [Array.set]
                          have hval_x1_list :
                              (((val1_x1.set 0#usize (mapArray trQM31 c0)).set 1#usize (mapArray trQM31 c1)).set 2#usize (mapArray trQM31 c2)).val =
                              [mapArray trQM31 c0, mapArray trQM31 c1, mapArray trQM31 c2] := by
                            apply List.ext_getElem (by simp)
                            intro j hj1 hj2
                            have hj3 : j < 3 := by simpa using hj2
                            interval_cases j <;> simp [Array.set]
                          refine ⟨?_, ?_⟩
                          · apply congrArg ok; apply congrArg core.result.Result.Ok
                            apply array_ext_m
                            rw [hval_x1_list, mapArray_val, hval_list]; rfl
                          · intro row hrow
                            rw [hval_list] at hrow
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
                            rcases hrow with rfl | rfl | rfl <;> assumption

/-- **Diff 7 (`r1_semantic.verify_finish_unobserved` + `verify_unobserved`)**:
Complete cross-emission bridge for `r1_semantic.verify_unobserved`, parameterized solely by
the leaf `r0.Public.terminal_qm31` bridge `hTerminal`. -/
theorem pa_r1_semantic_verify_unobserved_ok_implies_x1
    {H1 H2 : Type _}
    {d1 : ProverAspis.aspis_core.digest.Digest32 H1}
    {d2 : AspisX1.aspis_core.digest.Digest32 H2}
    {h1 : H1} {h2 : H2} (hd : DigestAgree d1 d2 h1 h2)
    (hResX1 : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hSmallX1 : SmallTryReserveOkX1)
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
    (bytes : Slice U8)
    (v : ProverAspis.r1_semantic.Verified H1)
    (hpa : ProverAspis.r1_semantic.verify_unobserved d1 pub bytes h1 = ok (.Ok v)) :
    AspisX1.aspis_r1_cost_probe.r1_semantic.verify_unobserved d2 (trPublic pub) bytes h2 =
      ok (.Ok (trVerified h2 v)) ∧
    CanonVerified v ∧ v.transcript.hash = h1 := by
  unfold ProverAspis.r1_semantic.verify_unobserved at hpa
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_unobserved
  obtain ⟨r0, hr0, hpa⟩ := ok_of_bind_ok_l hpa
  cases r0 with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hpa
  | Ok p =>
      have hr0_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.parse bytes = ok (.Ok (trPrefix p)) :=
        (pa_prefix_parse_lift bytes (.Ok p) hr0).1
      rw [hr0_x1, bind_ok]
      rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
      obtain ⟨r1, hr1, hpa⟩ := ok_of_bind_ok_l hpa
      cases r1 with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at hpa
      | Ok t0 =>
          obtain ⟨hr1_x1, ht0_h⟩ := pa_public_transcript_lift hd pub p.c1_root (.Ok t0) hr1
          have hr1_x1' : AspisX1.aspis_r1_cost_probe.r1_semantic.public_transcript d2 (trPublic pub) h2 (trPrefix p).c1_root =
              ok (.Ok (trSemanticTranscript h2 t0)) := hr1_x1
          rw [hr1_x1', bind_ok]
          rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
          obtain ⟨⟨r2, t1⟩, hr2, hpa⟩ := ok_of_bind_ok_l hpa
          cases r2 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok] at hpa
          | Ok ch =>
              obtain ⟨hr2_x1, hch_c, ht1_h⟩ := pa_r1_wire_begin_lift hd p t0 ht0_h (.Ok ch, t1) hr2
              have hr2_x1' : AspisX1.aspis_r1_cost_probe.r1_wire.begin d2 (trPrefix p) (trSemanticTranscript h2 t0) =
                  ok (.Ok (trChallenges ch), trSemanticTranscript h2 t1) := hr2_x1
              rw [hr2_x1', bind_ok]
              rw [let_prod_branch_ok_k] at hpa ⊢; dsimp only at hpa ⊢
              -- Now inside `verify_finish_unobserved`
              unfold ProverAspis.r1_semantic.verify_finish_unobserved at hpa
              unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved
              obtain ⟨rr, hrr, hpa⟩ := ok_of_bind_ok_l hpa
              cases rr with
              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at hpa
              | Ok tup =>
                  rcases tup with ⟨running, alpha, t2, rc⟩
                  obtain ⟨hrr_x1, hrun_c, halpha_c, ht2_h⟩ :=
                    pa_semantic_rounds_ok_implies_x1 hd p t1 ht1_h running alpha t2 rc hrr
                  rw [hrr_x1, bind_ok]
                  rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                  rw [let_prod4_eq] at hpa
                  rw [let_prod3_eq]
                  obtain ⟨rcl, hrcl, hpa⟩ := ok_of_bind_ok_l hpa
                  cases rcl with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from, bind_tc_ok] at hpa
                  | Ok claims =>
                      obtain ⟨hrcl_x1, hcl_c⟩ := pa_r1_semantic_claims_ok_implies_x1 hResX1 hSmallX1 hBoxX1 p claims hrcl
                      rw [hrcl_x1, bind_ok]
                      rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                      -- terminal_qm31
                      obtain ⟨rt, hrt, hpa⟩ := ok_of_bind_ok_l hpa
                      cases rt with
                      | Err _ => simp [core.result.Result.map_err,
                          ProverAspis.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
                          ProverAspis.r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
                          core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame.from, bind_tc_ok] at hpa
                      | Ok term =>
                          obtain ⟨hrt_x1, hterm_c⟩ := hTerminal pub claims alpha ch term hcl_c halpha_c hch_c hrt
                          rw [hrt_x1, bind_ok]
                          simp only [core.result.Result.map_err, bind_ok] at hpa ⊢
                          rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                          -- c1 (16), mc1 (10), explicit_g via from_fn closures
                          have hc0_pa_len : (claims.val[0]'(by simp)).val.length = 29 := by simp
                          have hfrom16 : LiftOk
                              (core.array.from_fn 16#usize
                                (ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims)
                              (core.array.from_fn _
                                (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                                (mapArray (mapArray trQM31) claims)) := by
                            intro a_pa ha_pa
                            have hpa_s := core.array.from_fn.spec_stateless 16#usize
                              (ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims
                              (post := fun j p => (∀ hj : j < 16, p.1 = (claims.val[0]'(by simp)).val[j]'(by omega)) ∧ p.2 = claims)
                              (by intro i hi
                                  have hi16 : i.val < 16 := hi
                                  unfold ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                                    ProverAspis.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                                  dsimp only
                                  have h0 : Array.index_usize claims 0#usize = ok (claims.val[0]'(by simp)) := by simp [Array.index_usize]
                                  have hi' : Array.index_usize (claims.val[0]'(by simp)) i = ok ((claims.val[0]'(by simp)).val[i.val]'(by omega)) := by
                                    simp [Array.index_usize, show i.val < 29 by omega]
                                  rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                              (by intro _ _ hv; exact hv.2)
                            obtain ⟨a_pa', ha_pa', hget_pa⟩ := wp_to_ok_l hpa_s
                            have haeq : a_pa = a_pa' := ok_inj_l (ha_pa.symm.trans ha_pa'); subst haeq
                            have hx1_s := core.array.from_fn.spec_stateless 16#usize
                              (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                              (mapArray (mapArray trQM31) claims)
                              (post := fun j p => (∀ hj : j < 16, p.1 = trQM31 ((claims.val[0]'(by simp)).val[j]'(by omega))) ∧ p.2 = mapArray (mapArray trQM31) claims)
                              (by intro i hi
                                  have hi16 : i.val < 16 := hi
                                  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                                    AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                                  dsimp only
                                  have h0 : Array.index_usize (mapArray (mapArray trQM31) claims) 0#usize =
                                      ok (mapArray trQM31 (claims.val[0]'(by simp))) := by simp [Array.index_usize, mapArray_val]
                                  have hi' : Array.index_usize (mapArray trQM31 (claims.val[0]'(by simp))) i =
                                      ok (trQM31 ((claims.val[0]'(by simp)).val[i.val]'(by omega))) := by
                                    simp [Array.index_usize, mapArray_val, show i.val < 29 by omega]
                                  rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                              (by intro _ _ hv; exact hv.2)
                            obtain ⟨a_x1, ha_x1, hget_x1⟩ := wp_to_ok_l hx1_s
                            dsimp only at hget_pa hget_x1
                            refine ⟨?_, ?_⟩
                            · have hax : a_x1 = mapArray trQM31 a_pa := by
                                apply array_ext_m; apply List.ext_getElem (by simp)
                                intro j hj1 hj2
                                have hj16 : j < 16 := by simpa using hj1
                                simp only [mapArray_val, List.getElem_map]
                                rw [(hget_x1 j (by simpa using hj16)).1 hj16, (hget_pa j (by simpa using hj16)).1 hj16]
                              dsimp only [HasTr.tr]; exact hax ▸ ha_x1
                            · intro q hq
                              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
                              have hj16 : j < 16 := by simpa using hj
                              rw [(hget_pa j (by simpa using hj16)).1 hj16]
                              exact hcl_c _ (List.getElem_mem _) _ (List.getElem_mem _)
                          have hfrom10 : LiftOk
                              (core.array.from_fn 10#usize
                                (ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims)
                              (core.array.from_fn _
                                (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                                (mapArray (mapArray trQM31) claims)) := by
                            intro a_pa ha_pa
                            have hpa_s := core.array.from_fn.spec_stateless 10#usize
                              (ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d1) claims
                              (post := fun j p => (∀ hj : j < 10, p.1 = (claims.val[0]'(by simp)).val[16 + j]'(by omega)) ∧ p.2 = claims)
                              (by intro i hi
                                  have hi10 : i.val < 10 := hi
                                  unfold ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                                    ProverAspis.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                                  dsimp only; simp only [Aeneas.Std.lift, bind_ok]
                                  have hadd : (Usize.wrapping_add 16#usize i).val = 16 + i.val := by
                                    have := PlatformWord.usize_size_ge
                                    unfold Usize.wrapping_add
                                    rw [UScalar.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simp; omega)]; simp
                                  have h0 : Array.index_usize claims 0#usize = ok (claims.val[0]'(by simp)) := by simp [Array.index_usize]
                                  have hi' : Array.index_usize (claims.val[0]'(by simp)) (Usize.wrapping_add 16#usize i) =
                                      ok ((claims.val[0]'(by simp)).val[16 + i.val]'(by omega)) := by
                                    simp [Array.index_usize, hadd, show 16 + i.val < 29 by omega]
                                  rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                              (by intro _ _ hv; exact hv.2)
                            obtain ⟨a_pa', ha_pa', hget_pa⟩ := wp_to_ok_l hpa_s
                            have haeq : a_pa = a_pa' := ok_inj_l (ha_pa.symm.trans ha_pa'); subst haeq
                            have hx1_s := core.array.from_fn.spec_stateless 10#usize
                              (AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 d2)
                              (mapArray (mapArray trQM31) claims)
                              (post := fun j p => (∀ hj : j < 10, p.1 = trQM31 ((claims.val[0]'(by simp)).val[16 + j]'(by omega))) ∧ p.2 = mapArray (mapArray trQM31) claims)
                              (by intro i hi
                                  have hi10 : i.val < 10 := hi
                                  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
                                    AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
                                  dsimp only; simp only [Aeneas.Std.lift, bind_ok]
                                  have hadd : (Usize.wrapping_add 16#usize i).val = 16 + i.val := by
                                    have := PlatformWord.usize_size_ge
                                    unfold Usize.wrapping_add
                                    rw [UScalar.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simp; omega)]; simp
                                  have h0 : Array.index_usize (mapArray (mapArray trQM31) claims) 0#usize =
                                      ok (mapArray trQM31 (claims.val[0]'(by simp))) := by simp [Array.index_usize, mapArray_val]
                                  have hi' : Array.index_usize (mapArray trQM31 (claims.val[0]'(by simp))) (Usize.wrapping_add 16#usize i) =
                                      ok (trQM31 ((claims.val[0]'(by simp)).val[16 + i.val]'(by omega))) := by
                                    simp [Array.index_usize, mapArray_val, hadd, show 16 + i.val < 29 by omega]
                                  rw [h0, bind_ok, hi', bind_ok]; exact (WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
                              (by intro _ _ hv; exact hv.2)
                            obtain ⟨a_x1, ha_x1, hget_x1⟩ := wp_to_ok_l hx1_s
                            dsimp only at hget_pa hget_x1
                            refine ⟨?_, ?_⟩
                            · have hax : a_x1 = mapArray trQM31 a_pa := by
                                apply array_ext_m; apply List.ext_getElem (by simp)
                                intro j hj1 hj2
                                have hj10 : j < 10 := by simpa using hj1
                                simp only [mapArray_val, List.getElem_map]
                                rw [(hget_x1 j (by simpa using hj10)).1 hj10, (hget_pa j (by simpa using hj10)).1 hj10]
                              dsimp only [HasTr.tr]; exact hax ▸ ha_x1
                            · intro q hq
                              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
                              have hj10 : j < 10 := by simpa using hj
                              rw [(hget_pa j (by simpa using hj10)).1 hj10]
                              exact hcl_c _ (List.getElem_mem _) _ (List.getElem_mem _)
                          obtain ⟨a16, ha16, hpa⟩ := ok_of_bind_ok_l hpa
                          obtain ⟨ha16_x1, ha16_c⟩ := hfrom16 a16 ha16
                          dsimp only [HasTr.tr] at ha16_x1
                          rw [ha16_x1, bind_ok]
                          obtain ⟨a10, ha10, hpa⟩ := ok_of_bind_ok_l hpa
                          obtain ⟨ha10_x1, ha10_c⟩ := hfrom10 a10 ha10
                          dsimp only [HasTr.tr] at ha10_x1
                          rw [ha10_x1, bind_ok]
                          obtain ⟨cl0, hcl0, hpa⟩ := ok_of_bind_ok_l hpa
                          obtain ⟨hcl0_x1, hcl0_c⟩ := LiftOk.array_index_usize claims 0#usize hcl_c cl0 hcl0
                          dsimp only [HasTr.tr] at hcl0_x1
                          rw [hcl0_x1, bind_ok]
                          obtain ⟨eg, heg, hpa⟩ := ok_of_bind_ok_l hpa
                          obtain ⟨heg_x1, heg_c⟩ := LiftOk.array_index_usize cl0 27#usize hcl0_c eg heg
                          dsimp only [HasTr.tr] at heg_x1
                          rw [heg_x1, bind_ok]
                          obtain ⟨mask, hmask, hpa⟩ := ok_of_bind_ok_l hpa
                          obtain ⟨hmask_x1, hmask_c⟩ :=
                            pa_state_only_selected_mask_value_lift a16 ha16_c a10 ha10_c eg heg_c alpha halpha_c mask hmask
                          dsimp only [HasTr.tr] at hmask_x1
                          rw [hmask_x1, bind_ok]
                          -- row 25 extra + terminal check
                          obtain ⟨r4, hr4, hpa⟩ := ok_of_bind_ok_l hpa
                          cases r4 with
                          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                              core.convert.FromSame.from] at hpa
                          | Ok vr25 =>
                              have hr4_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) 25#u8 =
                                  ok (.Ok (trValidatedRecord vr25)) :=
                                (pa_prefix_validated_record_lift p 25#u8 (.Ok vr25) hr4).1
                              rw [hr4_x1, bind_ok]
                              rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                              obtain ⟨r5, hr5, hpa⟩ := ok_of_bind_ok_l hpa
                              cases r5 with
                              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                  core.convert.FromSame.from, bind_tc_ok] at hpa
                              | Ok extra =>
                                  obtain ⟨hr5_x1, hextra_idx⟩ := pa_decode_k_ok_implies_x1 29#usize vr25 87#usize extra (by decide) hr5
                                  have hextra_c : HasCanon.canon extra := by
                                    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                                    exact hextra_idx j (by simpa using hj)
                                  rw [hr5_x1, bind_ok]
                                  rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                                  obtain ⟨q1, hq1, hpa⟩ := ok_of_bind_ok_l hpa
                                  obtain ⟨hq1_x1, hq1_c⟩ := qm31_mul_lift ch.eta term hch_c.2.2.2.2.2 hterm_c q1 hq1
                                  dsimp only [HasTr.tr] at hq1_x1
                                  rw [show (trChallenges ch).eta = trQM31 ch.eta from rfl, hq1_x1, bind_ok]
                                  obtain ⟨q2, hq2, hpa⟩ := ok_of_bind_ok_l hpa
                                  obtain ⟨hq2_x1, hq2_c⟩ := qm31_add_lift mask q1 hmask_c hq1_c q2 hq2
                                  dsimp only [HasTr.tr] at hq2_x1
                                  rw [hq2_x1, bind_ok]
                                  obtain ⟨q3, hq3, hpa⟩ := ok_of_bind_ok_l hpa
                                  obtain ⟨hq3_x1, hq3_c⟩ := LiftOk.array_index_usize extra 28#usize hextra_c q3 hq3
                                  dsimp only [HasTr.tr] at hq3_x1
                                  rw [hq3_x1, bind_ok]
                                  obtain ⟨mterm, hmterm, hpa⟩ := ok_of_bind_ok_l hpa
                                  obtain ⟨hmterm_x1, _⟩ := qm31_add_lift q2 q3 hq2_c hq3_c mterm hmterm
                                  dsimp only [HasTr.tr] at hmterm_x1
                                  rw [hmterm_x1, bind_ok]
                                  obtain ⟨b, hb, hpa⟩ := ok_of_bind_ok_l hpa
                                  rw [← pa_qm31_ne_eq, hb, bind_ok]
                                  cases b with
                                  | true => cases ok_inj_l hpa
                                  | false =>
                                      rw [if_neg (by decide : ¬ (false = true))] at hpa ⊢
                                      have hst_pa : ProverAspis.r1_wire.SemanticTranscript.impl.state d1 t2 = ok t2.state := rfl
                                      have hst_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript.impl.state d2 (trSemanticTranscript h2 t2) = ok t2.state := rfl
                                      rw [hst_pa, bind_ok] at hpa
                                      rw [hst_x1, bind_ok]
                                      rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                                      -- circle_validated z0
                                      obtain ⟨⟨r6, t3⟩, hr6, hpa⟩ := ok_of_bind_ok_l hpa
                                      cases r6 with
                                      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                          core.convert.FromSame.from, bind_tc_ok] at hpa
                                      | Ok z0 =>
                                          obtain ⟨hr6_x1, hz0_c, ht3_h⟩ :=
                                            pa_circle_validated_lift hd t2 ht2_h vr25 (.Ok z0, t3) hr6
                                          dsimp only [mapCoreResult] at hr6_x1
                                          rw [hr6_x1, bind_ok]
                                          rw [let_prod_branch_ok_k] at hpa ⊢; dsimp only at hpa ⊢
                                          -- row 26 before_z1 + circle_validated z1
                                          obtain ⟨r7, hr7, hpa⟩ := ok_of_bind_ok_l hpa
                                          cases r7 with
                                          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                              core.convert.FromSame.from, bind_tc_ok] at hpa
                                          | Ok vr26 =>
                                              have hr7_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.validated_record (trPrefix p) 26#u8 =
                                                  ok (.Ok (trValidatedRecord vr26)) :=
                                                (pa_prefix_validated_record_lift p 26#u8 (.Ok vr26) hr7).1
                                              rw [hr7_x1, bind_ok]
                                              rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                                              obtain ⟨r8, hr8, hpa⟩ := ok_of_bind_ok_l hpa
                                              cases r8 with
                                              | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                  core.convert.FromSame.from, bind_tc_ok] at hpa
                                              | Ok bz1 =>
                                                  obtain ⟨hr8_x1, hbz1_idx⟩ := pa_decode_k_ok_implies_x1 29#usize vr26 0#usize bz1 (by decide) hr8
                                                  have hbz1_c : HasCanon.canon bz1 := by
                                                    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                                                    exact hbz1_idx j (by simpa using hj)
                                                  rw [hr8_x1, bind_ok]
                                                  rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                                                  rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                                                  obtain ⟨⟨r9, t4⟩, hr9, hpa⟩ := ok_of_bind_ok_l hpa
                                                  cases r9 with
                                                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                                                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                      core.convert.FromSame.from, bind_tc_ok] at hpa
                                                  | Ok z1 =>
                                                      obtain ⟨hr9_x1, hz1_c, ht4_h⟩ :=
                                                        pa_circle_validated_lift hd t3 ht3_h vr26 (.Ok z1, t4) hr9
                                                      dsimp only [mapCoreResult] at hr9_x1
                                                      rw [hr9_x1, bind_ok]
                                                      rw [let_prod_branch_ok_k] at hpa ⊢; dsimp only at hpa ⊢
                                                      obtain ⟨b1, hb1, hpa⟩ := ok_of_bind_ok_l hpa
                                                      rw [← pa_scp_eq_eq, hb1, bind_ok]
                                                      cases b1 with
                                                      | true => cases ok_inj_l hpa
                                                      | false =>
                                                          rw [if_neg (by decide : ¬ (false = true))] at hpa ⊢
                                                          obtain ⟨r10, hr10, hpa⟩ := ok_of_bind_ok_l hpa
                                                          cases r10 with
                                                          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                                                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                                              core.convert.FromSame.from, bind_tc_ok] at hpa
                                                          | Ok pay2 =>
                                                              have hr10_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix.payload (trPrefix p) 2#u8 =
                                                                  ok (.Ok pay2) := by
                                                                simpa [HasTr.tr, mapCoreResult, mapSlice_id] using (pa_prefix_payload_lift p 2#u8 (.Ok pay2) hr10).1
                                                              rw [hr10_x1, bind_ok]
                                                              rw [branch_ok_bind_k] at hpa ⊢; dsimp only at hpa ⊢
                                                              obtain ⟨r11, hr11, hpa⟩ := ok_of_bind_ok_l hpa
                                                              rw [hr11, bind_ok]
                                                              obtain ⟨a3, ha3, hpa⟩ := ok_of_bind_ok_l hpa
                                                              rw [ha3, bind_ok]
                                                              have hv_eq : ({
                                                                  roots := Array.make 2#usize [p.c1_root, a3]
                                                                  challenges := ch
                                                                  alpha := alpha
                                                                  claims := claims
                                                                  extra := extra
                                                                  before_z1 := bz1
                                                                  state_before_z0 := t2.state
                                                                  z := Array.make 2#usize [z0, z1]
                                                                  transcript := t4
                                                                  round_checks := rc
                                                                  terminal := term
                                                                  masked_terminal := mterm
                                                                } : ProverAspis.r1_semantic.Verified H1) = v := by
                                                                have := ok_inj_l hpa; injection this
                                                              subst hv_eq
                                                              refine ⟨?_, ⟨hch_c, halpha_c, hcl_c, hextra_c, hbz1_c, ?_⟩, ht4_h⟩
                                                              · apply congrArg ok; apply congrArg core.result.Result.Ok
                                                                unfold trVerified; congr 1
                                                              · intro zp hzp
                                                                have hzl : (Array.make 2#usize [z0, z1]).val = [z0, z1] := rfl
                                                                change zp ∈ (Array.make 2#usize [z0, z1]).val at hzp
                                                                rw [hzl] at hzp
                                                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
                                                                rcases hzp with rfl | rfl <;> assumption

#print axioms pa_expand_semantic_eq_x1
#print axioms pa_wide_view_lift
#print axioms pa_semantic_boundary_lift
#print axioms pa_semantic_value_lift
#print axioms pa_r1_semantic_verify_unobserved_ok_implies_x1

end CpLink.VerifyBridge
