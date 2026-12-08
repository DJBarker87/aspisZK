import FixWrapDigestParamBase

/-!
# FixWrapDigestParamA — Unconditional `Digest32` Parametricity (Part A: Defs 1–55)

Proves `Digest32` parametricity for `merkle`, `Profile21SourceExpander`,
`SeedExpander` / `state_only_hiding`, `multiproof`, and `host_commitment`
against any `(H, dg, h)` whose `dg.digest h` equals `dg0.digest ()`.
Zero new axioms, zero sorry.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

noncomputable section
namespace PTOP.R2L.FixWrap

open Aeneas Aeneas.Std Result ControlFlow ProverAspis

/-! ## Distributivity of `mapRes` over control constructs -/

theorem mapRes_ite {α β : Type} (f : α → β) (c : Prop) [Decidable c] (t e : Result α) :
    mapRes f (if c then t else e) = if c then mapRes f t else mapRes f e := by
  split <;> rfl

theorem mapRes_match_cf {α β γ δ : Type} (f : γ → δ)
    (cf : core.ops.control_flow.ControlFlow α β)
    (k₁ : β → Result γ) (k₂ : α → Result γ) :
    mapRes f (match cf with | .Continue v => k₁ v | .Break b => k₂ b) =
    match cf with | .Continue v => mapRes f (k₁ v) | .Break b => mapRes f (k₂ b) := by
  cases cf <;> rfl

theorem mapRes_match_option {α γ δ : Type} (f : γ → δ) (o : Option α)
    (k₁ : Result γ) (k₂ : α → Result γ) :
    mapRes f (match o with | none => k₁ | some a => k₂ a) =
    match o with | none => mapRes f k₁ | some a => mapRes f (k₂ a) := by
  cases o <;> rfl

theorem mapRes_match_res {α β γ δ : Type} (f : γ → δ) (r : core.result.Result α β)
    (k₁ : α → Result γ) (k₂ : β → Result γ) :
    mapRes f (match r with | .Ok a => k₁ a | .Err b => k₂ b) =
    match r with | .Ok a => mapRes f (k₁ a) | .Err b => mapRes f (k₂ b) := by
  cases r <;> rfl

theorem prod_casesOn_eq {α β γ : Type} (p : α × β) (k : α → β → γ) :
    Prod.casesOn p k = k p.1 p.2 := by
  cases p; rfl

theorem uncurry_eq {α β γ : Type} (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by
  cases p; rfl

theorem uncurry_eta {α β γ : Type} (f : α → β → γ) :
    Aeneas.Std.uncurry f = fun p => f p.1 p.2 := by
  funext ⟨a, b⟩; rfl

theorem bind_congr_right {α β : Type} (r : Result α) {k₁ k₂ : α → Result β}
    (hk : ∀ a, k₁ a = k₂ a) :
    Aeneas.Std.bind r k₁ = Aeneas.Std.bind r k₂ := by
  congr 1; funext a; exact hk a

theorem bind_congr_both {α β : Type} {r₁ r₂ : Result α} {k₁ k₂ : α → Result β}
    (hr : r₁ = r₂) (hk : ∀ a, k₁ a = k₂ a) :
    Aeneas.Std.bind r₁ k₁ = Aeneas.Std.bind r₂ k₂ := by
  subst hr; exact bind_congr_right r₁ hk

theorem bind_congr_prod3 {α β γ δ : Type} (r : Result (α × β × γ)) (k₁ k₂ : α × β × γ → Result δ)
    (hk : ∀ a b c, k₁ (a, b, c) = k₂ (a, b, c)) :
    Aeneas.Std.bind r k₁ = Aeneas.Std.bind r k₂ := by
  congr 1; funext ⟨a, b, c⟩; exact hk a b c

theorem bind_congr_prod2 {α β γ : Type} (r : Result (α × β)) (k₁ k₂ : α × β → Result γ)
    (hk : ∀ a b, k₁ (a, b) = k₂ (a, b)) :
    Aeneas.Std.bind r k₁ = Aeneas.Std.bind r k₂ := by
  congr 1; funext ⟨a, b⟩; exact hk a b

theorem bind_congr_cf {α β γ : Type} (r : Result (core.ops.control_flow.ControlFlow α β))
    (k₁ k₂ : core.ops.control_flow.ControlFlow α β → Result γ)
    (h1 : ∀ a, k₁ (.Break a) = k₂ (.Break a))
    (h2 : ∀ b, k₁ (.Continue b) = k₂ (.Continue b)) :
    Aeneas.Std.bind r k₁ = Aeneas.Std.bind r k₂ := by
  congr 1; funext x; cases x with | Break a => exact h1 a | Continue b => exact h2 b

theorem bind_congr_opt {α γ : Type} (r : Result (Option α))
    (k₁ k₂ : Option α → Result γ)
    (h1 : k₁ none = k₂ none) (h2 : ∀ a, k₁ (some a) = k₂ (some a)) :
    Aeneas.Std.bind r k₁ = Aeneas.Std.bind r k₂ := by
  congr 1; funext x; cases x with | none => exact h1 | some a => exact h2 a

theorem bind_congr_res {α β γ : Type} (r : Result (core.result.Result α β))
    (k₁ k₂ : core.result.Result α β → Result γ)
    (h1 : ∀ a, k₁ (.Ok a) = k₂ (.Ok a)) (h2 : ∀ b, k₁ (.Err b) = k₂ (.Err b)) :
    Aeneas.Std.bind r k₁ = Aeneas.Std.bind r k₂ := by
  congr 1; funext x; cases x with | Ok a => exact h1 a | Err b => exact h2 b

open Lean Meta Elab Tactic in
private def whnfMatch (e : Expr) : MetaM Expr :=
  withConfig (fun c => { c with zeta := true, zetaHave := true }) <|
    whnfHeadPred e fun e' => do
      let fn := e'.getAppFn
      if let .const n _ := fn then
        return (← isMatcher n) || isCasesOnRecursor (← getEnv) n || n == ``Prod.rec
      return false

open Lean Meta Elab Tactic in
elab "whnf_sides" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    let some (_, lhs, rhs) := t.eq? | return
    let lhs' ← whnfMatch lhs
    let rhs' ← match rhs.getAppFnArgs with
      | (``mapRes, #[α1, β1, f, r]) => do
          let r' ← whnfMatch r
          pure (mkApp4 (mkConst ``mapRes) α1 β1 f r')
      | _ => whnfMatch rhs
    if lhs' != lhs || rhs' != rhs then
      let g' ← g.replaceTargetDefEq (← mkEq lhs' rhs')
      replaceMainGoal [g']

macro "msimp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat (
      focus (
        try whnf_sides
        try simp +zetaHave only [Aeneas.Std.bind_tc_eq, mapRes_bind, bind_mapRes, mapRes_ok,
          mapRes_ite, mapRes_match_cf, mapRes_match_option, mapRes_match_res,
          Aeneas.Std.uncurry_apply_pair, uncurry_eq, prod_casesOn_eq,
          Prod.map, id, mapCF, $ts,*]
        first
        | done
        | rfl
        | (apply bind_congr_prod3; intro _ _ _)
        | (apply bind_congr_prod2; intro _ _)
        | (apply bind_congr_cf <;> intro _)
        | (apply bind_congr_opt; · skip; · intro _)
        | (apply bind_congr_res <;> intro _)
        | (apply bind_congr_right; intro _)
        | split))))

private theorem admissible_rel_apply3 {α β γ δ : Type} [Lean.Order.CCPO δ]
    (a : α) (b : β) (c : γ) (y : δ) :
    Lean.Order.admissible (fun f : α → β → γ → δ => Lean.Order.PartialOrder.rel (f a b c) y) := by
  refine Lean.Order.admissible_apply (fun _ (g : β → γ → δ) => Lean.Order.PartialOrder.rel (g b c) y) a ?_
  refine Lean.Order.admissible_apply (fun _ (g : γ → δ) => Lean.Order.PartialOrder.rel (g c) y) b ?_
  refine Lean.Order.admissible_apply (fun _ (r : δ) => Lean.Order.PartialOrder.rel r y) c ?_
  intro ch hch hle
  exact (Lean.Order.CCPO.csup_spec hch y).mpr hle

section DigestParamA

variable {H : Type}
  (dg : aspis_core.digest.Digest32 H)
  (dg0 : aspis_core.digest.Digest32 Unit)
  (h : H)
  (hdig : ∀ parts, dg.digest h parts = dg0.digest () parts)

include hdig

/-! ## Group 1: Merkle & `Profile21SourceExpander` (Defs 1–16) -/

theorem leaf_with_digest_congr (tag : Std.U8) (values : Slice Std.U8) :
    aspis_core.r0.merkle.leaf_with_digest dg h tag values =
    aspis_core.r0.merkle.leaf_with_digest dg0 () tag values := by
  unfold aspis_core.r0.merkle.leaf_with_digest
  simp only [hdig]

theorem private_leaf_hash_with_digest_congr
    (tree_tag : Std.U8) (value : Slice Std.U8) (salt : Array Std.U8 32#usize) :
    aspis_core.state_only_private_merkle.private_leaf_hash_with_digest dg h tree_tag value salt =
    aspis_core.state_only_private_merkle.private_leaf_hash_with_digest dg0 () tree_tag value salt := by
  unfold aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
  simp only [hdig]

theorem profile21_source_expander_block_congr
    (seed : Array Std.U8 32#usize) (counter : Std.U64) :
    aspis_prover.state_only_entropy.profile21_source_expander_block dg h seed counter =
    aspis_prover.state_only_entropy.profile21_source_expander_block dg0 () seed counter := by
  unfold aspis_prover.state_only_entropy.profile21_source_expander_block
  simp only [hdig]

theorem profile21_next_word_congr
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander Unit) :
    aspis_prover.state_only_entropy.Profile21SourceExpander.next_word dg (liftProf21 h s) =
    mapRes (Prod.map id (liftProf21 h))
      (aspis_prover.state_only_entropy.Profile21SourceExpander.next_word dg0 s) := by
  rcases s with ⟨⟨⟩, seed, counter, block, word⟩
  unfold aspis_prover.state_only_entropy.Profile21SourceExpander.next_word liftProf21
  msimp [profile21_source_expander_block_congr dg dg0 h hdig]

theorem profile21_m31_loop_body_congr
    (iter : core.ops.range.Range Std.I32)
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander Unit) :
    aspis_prover.state_only_entropy.Profile21SourceExpander.m31_loop.body dg iter (liftProf21 h s) =
    mapRes (mapCF (Prod.map id (liftProf21 h)) (Prod.map id (liftProf21 h)))
      (aspis_prover.state_only_entropy.Profile21SourceExpander.m31_loop.body dg0 iter s) := by
  unfold aspis_prover.state_only_entropy.Profile21SourceExpander.m31_loop.body
  msimp [profile21_next_word_congr dg dg0 h hdig]

theorem profile21_m31_loop_congr
    (iter : core.ops.range.Range Std.I32)
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander Unit) :
    aspis_prover.state_only_entropy.Profile21SourceExpander.m31_loop dg iter (liftProf21 h s) =
    mapRes (Prod.map id (liftProf21 h))
      (aspis_prover.state_only_entropy.Profile21SourceExpander.m31_loop dg0 iter s) := by
  unfold aspis_prover.state_only_entropy.Profile21SourceExpander.m31_loop
  exact loop_map_congr
    (fun (i, s1) => aspis_prover.state_only_entropy.Profile21SourceExpander.m31_loop.body dg i s1)
    (fun (i, s1) => aspis_prover.state_only_entropy.Profile21SourceExpander.m31_loop.body dg0 i s1)
    (Prod.map id (liftProf21 h)) (Prod.map id (liftProf21 h)) (Prod.map id forgetProf21)
    (fun ⟨_, s1⟩ => by simp [Prod.map])
    (fun ⟨i, s1⟩ => profile21_m31_loop_body_congr dg dg0 h hdig i s1)
    (iter, s)

theorem profile21_m31_congr
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander Unit) :
    aspis_prover.state_only_entropy.Profile21SourceExpander.m31 dg (liftProf21 h s) =
    mapRes (Prod.map id (liftProf21 h))
      (aspis_prover.state_only_entropy.Profile21SourceExpander.m31 dg0 s) :=
  profile21_m31_loop_congr dg dg0 h hdig _ s

omit hdig in
theorem profile21_new_congr (seed : Array Std.U8 32#usize) :
    aspis_prover.state_only_entropy.Profile21SourceExpander.new dg h seed =
    mapRes (liftProf21 h)
      (aspis_prover.state_only_entropy.Profile21SourceExpander.new dg0 () seed) := by
  unfold aspis_prover.state_only_entropy.Profile21SourceExpander.new liftProf21
  msimp []

theorem profile21_qm31_congr
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander Unit) :
    aspis_prover.state_only_entropy.Profile21SourceExpander.qm31 dg (liftProf21 h s) =
    mapRes (Prod.map id (liftProf21 h))
      (aspis_prover.state_only_entropy.Profile21SourceExpander.qm31 dg0 s) := by
  unfold aspis_prover.state_only_entropy.Profile21SourceExpander.qm31
  msimp [profile21_m31_congr dg dg0 h hdig]

theorem pool_v1_private_attempt_binding_with_digest_congr
    (precommit_binding : Array Std.U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) :
    aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest dg h precommit_binding context =
    aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest dg0 () precommit_binding context := by
  unfold aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest
  simp only [hdig]

theorem derive_pool_v1_leaf_salt_with_digest_congr
    (self : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (tree_tag : Std.U8) (leaf_index : Std.U32) :
    aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
      dg self h context tree_tag leaf_index =
    aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
      dg0 self () context tree_tag leaf_index := by
  unfold aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
  simp only [pool_v1_private_attempt_binding_with_digest_congr dg dg0 h hdig, hdig]

theorem sample_source_d_loop_body_congr
    (count : Std.Usize)
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.QM31) (index : Std.Usize) :
    aspis_prover.state_only_entropy.sample_source_d_loop.body dg count (liftProf21 h s) values index =
    mapRes
      (mapCF
        (fun (s1, v1, i1) => (liftProf21 h s1, v1, i1))
        (fun (r1, s1, v1) => (r1, liftProf21 h s1, v1)))
      (aspis_prover.state_only_entropy.sample_source_d_loop.body dg0 count s values index) := by
  unfold aspis_prover.state_only_entropy.sample_source_d_loop.body
  msimp [profile21_qm31_congr dg dg0 h hdig]

theorem sample_source_d_loop_congr
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.QM31) (count index : Std.Usize) :
    aspis_prover.state_only_entropy.sample_source_d_loop dg (liftProf21 h s) values count index =
    mapRes (fun (r1, s1, v1) => (r1, liftProf21 h s1, v1))
      (aspis_prover.state_only_entropy.sample_source_d_loop dg0 s values count index) := by
  unfold aspis_prover.state_only_entropy.sample_source_d_loop
  exact loop_map_congr
    (fun (s1, v1, i1) => aspis_prover.state_only_entropy.sample_source_d_loop.body dg count s1 v1 i1)
    (fun (s1, v1, i1) => aspis_prover.state_only_entropy.sample_source_d_loop.body dg0 count s1 v1 i1)
    (fun (s1, v1, i1) => (liftProf21 h s1, v1, i1))
    (fun (r1, s1, v1) => (r1, liftProf21 h s1, v1))
    (fun (r1, s1, v1) => (r1, forgetProf21 s1, v1))
    (fun ⟨_, s1, _⟩ => by simp)
    (fun ⟨s1, v1, i1⟩ => sample_source_d_loop_body_congr dg dg0 h hdig count s1 v1 i1)
    (s, values, index)

theorem sample_source_d_congr
    (s : aspis_prover.state_only_entropy.Profile21SourceExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.QM31) (count : Std.Usize) :
    aspis_prover.state_only_entropy.sample_source_d dg (liftProf21 h s) values count =
    mapRes (fun (r1, s1, v1) => (r1, liftProf21 h s1, v1))
      (aspis_prover.state_only_entropy.sample_source_d dg0 s values count) :=
  sample_source_d_loop_congr dg dg0 h hdig s values count 0#usize

theorem derive_pool_v1_zero_factor_d_congr
    (self : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (expected_factor_fingerprint : Std.U64) (active_masks : Array Std.U16 64#usize) :
    aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d
      dg self h context expected_factor_fingerprint active_masks =
    aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d
      dg0 self () context expected_factor_fingerprint active_masks := by
  unfold aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d
  simp +zetaHave only [Aeneas.Std.bind_tc_eq, bind_mapRes,
    Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, prod_casesOn_eq, Prod.map, id,
    pool_v1_private_attempt_binding_with_digest_congr dg dg0 h hdig, hdig,
    profile21_new_congr dg dg0 h, sample_source_d_congr dg dg0 h hdig]

theorem derive_pool_v1_pair_forest_zero_factor_d_with_digest_congr
    (self : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) :
    aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest
      dg self h context =
    aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest
      dg0 self () context := by
  unfold aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest
  simp only [derive_pool_v1_zero_factor_d_congr dg dg0 h hdig]
  rfl

/-! ## Group 2: `SeedExpander` & `state_only_hiding` (Defs 17–40) -/

omit hdig in
theorem seedExpander_new_congr (seed : Array Std.U8 32#usize) :
    aspis_prover.state_only_hiding.SeedExpander.new dg h seed =
    mapRes (liftSeedExp h) (aspis_prover.state_only_hiding.SeedExpander.new dg0 () seed) := by
  unfold aspis_prover.state_only_hiding.SeedExpander.new liftSeedExp
  msimp []

theorem derive_state_only_mask_seed_from_entropy_ref_congr
    (precommit_binding : Array Std.U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (private_entropy : Array Std.U8 32#usize) :
    aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref
      dg h precommit_binding context private_entropy =
    aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref
      dg0 () precommit_binding context private_entropy := by
  unfold aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref
  simp only [hdig]

theorem state_only_mask_expander_block_congr
    (seed : Array Std.U8 32#usize) (counter : Std.U64) :
    aspis_prover.state_only_hiding.state_only_mask_expander_block dg h seed counter =
    aspis_prover.state_only_hiding.state_only_mask_expander_block dg0 () seed counter := by
  unfold aspis_prover.state_only_hiding.state_only_mask_expander_block
  simp only [hdig]

theorem seedExpander_next_word_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit) :
    aspis_prover.state_only_hiding.SeedExpander.next_word dg (liftSeedExp h s) =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.SeedExpander.next_word dg0 s) := by
  rcases s with ⟨⟨⟩, seed, counter, block, word⟩
  unfold aspis_prover.state_only_hiding.SeedExpander.next_word liftSeedExp
  msimp [state_only_mask_expander_block_congr dg dg0 h hdig]

theorem seedExpander_m31_loop_body_congr
    (iter : core.ops.range.Range Std.Usize)
    (s : aspis_prover.state_only_hiding.SeedExpander Unit) :
    aspis_prover.state_only_hiding.SeedExpander.m31_loop.body dg iter (liftSeedExp h s) =
    mapRes (mapCF (Prod.map id (liftSeedExp h)) (Prod.map id (liftSeedExp h)))
      (aspis_prover.state_only_hiding.SeedExpander.m31_loop.body dg0 iter s) := by
  unfold aspis_prover.state_only_hiding.SeedExpander.m31_loop.body
  msimp [seedExpander_next_word_congr dg dg0 h hdig]

theorem seedExpander_m31_loop_congr
    (iter : core.ops.range.Range Std.Usize)
    (s : aspis_prover.state_only_hiding.SeedExpander Unit) :
    aspis_prover.state_only_hiding.SeedExpander.m31_loop dg iter (liftSeedExp h s) =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.SeedExpander.m31_loop dg0 iter s) := by
  unfold aspis_prover.state_only_hiding.SeedExpander.m31_loop
  exact loop_map_congr
    (fun (i, s1) => aspis_prover.state_only_hiding.SeedExpander.m31_loop.body dg i s1)
    (fun (i, s1) => aspis_prover.state_only_hiding.SeedExpander.m31_loop.body dg0 i s1)
    (Prod.map id (liftSeedExp h)) (Prod.map id (liftSeedExp h)) (Prod.map id forgetSeedExp)
    (fun ⟨_, s1⟩ => by simp [Prod.map])
    (fun ⟨i, s1⟩ => seedExpander_m31_loop_body_congr dg dg0 h hdig i s1)
    (iter, s)

theorem seedExpander_m31_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit) :
    aspis_prover.state_only_hiding.SeedExpander.m31 dg (liftSeedExp h s) =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.SeedExpander.m31 dg0 s) :=
  seedExpander_m31_loop_congr dg dg0 h hdig _ s

theorem sample_m31_into_loop_body_congr
    (count : Std.Usize)
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.M31) (index : Std.Usize) :
    aspis_prover.state_only_hiding.sample_m31_into_loop.body dg count (liftSeedExp h s) values index =
    mapRes
      (mapCF
        (fun (s1, v1, i1) => (liftSeedExp h s1, v1, i1))
        (fun (r1, s1, v1) => (r1, liftSeedExp h s1, v1)))
      (aspis_prover.state_only_hiding.sample_m31_into_loop.body dg0 count s values index) := by
  unfold aspis_prover.state_only_hiding.sample_m31_into_loop.body
  msimp [seedExpander_m31_congr dg dg0 h hdig]

theorem sample_m31_into_loop_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.M31) (count index : Std.Usize) :
    aspis_prover.state_only_hiding.sample_m31_into_loop dg (liftSeedExp h s) values count index =
    mapRes (fun (r1, s1, v1) => (r1, liftSeedExp h s1, v1))
      (aspis_prover.state_only_hiding.sample_m31_into_loop dg0 s values count index) := by
  unfold aspis_prover.state_only_hiding.sample_m31_into_loop
  exact loop_map_congr
    (fun (s1, v1, i1) => aspis_prover.state_only_hiding.sample_m31_into_loop.body dg count s1 v1 i1)
    (fun (s1, v1, i1) => aspis_prover.state_only_hiding.sample_m31_into_loop.body dg0 count s1 v1 i1)
    (fun (s1, v1, i1) => (liftSeedExp h s1, v1, i1))
    (fun (r1, s1, v1) => (r1, liftSeedExp h s1, v1))
    (fun (r1, s1, v1) => (r1, forgetSeedExp s1, v1))
    (fun ⟨_, s1, _⟩ => by simp)
    (fun ⟨s1, v1, i1⟩ => sample_m31_into_loop_body_congr dg dg0 h hdig count s1 v1 i1)
    (s, values, index)

theorem sample_m31_into_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.M31) (count : Std.Usize) :
    aspis_prover.state_only_hiding.sample_m31_into dg (liftSeedExp h s) values count =
    mapRes (fun (r1, s1, v1) => (r1, liftSeedExp h s1, v1))
      (aspis_prover.state_only_hiding.sample_m31_into dg0 s values count) :=
  sample_m31_into_loop_congr dg dg0 h hdig s values count 0#usize

theorem sample_mask_cells_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit) (count : Std.Usize) :
    aspis_prover.state_only_hiding.sample_mask_cells dg (liftSeedExp h s) count =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.sample_mask_cells dg0 s count) := by
  unfold aspis_prover.state_only_hiding.sample_mask_cells
  msimp [sample_m31_into_congr dg dg0 h hdig]

theorem sample_mask_column_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (active : Array Bool 1024#usize) (dependent : Std.Usize) :
    aspis_prover.state_only_hiding.sample_mask_column dg (liftSeedExp h s) active dependent =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.sample_mask_column dg0 s active dependent) := by
  unfold aspis_prover.state_only_hiding.sample_mask_column
  msimp [sample_m31_into_congr dg dg0 h hdig]

theorem sample_mask_columns_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (active : Array Bool 1024#usize) (dependent : Std.Usize) :
    aspis_prover.state_only_hiding.sample_mask_columns dg (liftSeedExp h s) active dependent =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.sample_mask_columns dg0 s active dependent) := by
  unfold aspis_prover.state_only_hiding.sample_mask_columns
  msimp [sample_mask_column_congr dg dg0 h hdig]

theorem seedExpander_qm31_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit) :
    aspis_prover.state_only_hiding.SeedExpander.qm31 dg (liftSeedExp h s) =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.SeedExpander.qm31 dg0 s) := by
  unfold aspis_prover.state_only_hiding.SeedExpander.qm31
  msimp [seedExpander_m31_congr dg dg0 h hdig]

theorem sample_qm31_into_loop_body_congr
    (count : Std.Usize)
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.QM31) (index : Std.Usize) :
    aspis_prover.state_only_hiding.sample_qm31_into_loop.body dg count (liftSeedExp h s) values index =
    mapRes
      (mapCF
        (fun (s1, v1, i1) => (liftSeedExp h s1, v1, i1))
        (fun (r1, s1, v1) => (r1, liftSeedExp h s1, v1)))
      (aspis_prover.state_only_hiding.sample_qm31_into_loop.body dg0 count s values index) := by
  unfold aspis_prover.state_only_hiding.sample_qm31_into_loop.body
  msimp [seedExpander_qm31_congr dg dg0 h hdig]

theorem sample_qm31_into_loop_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.QM31) (count index : Std.Usize) :
    aspis_prover.state_only_hiding.sample_qm31_into_loop dg (liftSeedExp h s) values count index =
    mapRes (fun (r1, s1, v1) => (r1, liftSeedExp h s1, v1))
      (aspis_prover.state_only_hiding.sample_qm31_into_loop dg0 s values count index) := by
  unfold aspis_prover.state_only_hiding.sample_qm31_into_loop
  exact loop_map_congr
    (fun (s1, v1, i1) => aspis_prover.state_only_hiding.sample_qm31_into_loop.body dg count s1 v1 i1)
    (fun (s1, v1, i1) => aspis_prover.state_only_hiding.sample_qm31_into_loop.body dg0 count s1 v1 i1)
    (fun (s1, v1, i1) => (liftSeedExp h s1, v1, i1))
    (fun (r1, s1, v1) => (r1, liftSeedExp h s1, v1))
    (fun (r1, s1, v1) => (r1, forgetSeedExp s1, v1))
    (fun ⟨_, s1, _⟩ => by simp)
    (fun ⟨s1, v1, i1⟩ => sample_qm31_into_loop_body_congr dg dg0 h hdig count s1 v1 i1)
    (s, values, index)

theorem sample_qm31_into_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.QM31) (count : Std.Usize) :
    aspis_prover.state_only_hiding.sample_qm31_into dg (liftSeedExp h s) values count =
    mapRes (fun (r1, s1, v1) => (r1, liftSeedExp h s1, v1))
      (aspis_prover.state_only_hiding.sample_qm31_into dg0 s values count) :=
  sample_qm31_into_loop_congr dg dg0 h hdig s values count 0#usize

theorem sample_mask_g_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (active : Array Bool 1024#usize) (dependent : Std.Usize) :
    aspis_prover.state_only_hiding.sample_mask_g dg (liftSeedExp h s) active dependent =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.sample_mask_g dg0 s active dependent) := by
  unfold aspis_prover.state_only_hiding.sample_mask_g
  msimp [sample_qm31_into_congr dg dg0 h hdig]

theorem sample_mask_h1_padding_row_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (row : Std.Usize) (is_active : Bool) (dependent : Std.Usize) :
    aspis_prover.state_only_hiding.sample_mask_h1_padding_row dg (liftSeedExp h s) row is_active dependent =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.sample_mask_h1_padding_row dg0 s row is_active dependent) := by
  unfold aspis_prover.state_only_hiding.sample_mask_h1_padding_row
  msimp [seedExpander_qm31_congr dg dg0 h hdig]

theorem sample_mask_h1_padding_from_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (values : alloc.vec.Vec aspis_core.field.QM31) (row : Std.Usize)
    (active : Array Bool 1024#usize) (dependent : Std.Usize) :
    aspis_prover.state_only_hiding.sample_mask_h1_padding_from dg (liftSeedExp h s) values row active dependent =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.sample_mask_h1_padding_from dg0 s values row active dependent) := by
  apply eq_mapRes_of_le (Prod.map id (liftSeedExp h)) (Prod.map id forgetSeedExp)
  · have h1 : ∀ s0 v0 r0,
        Lean.Order.PartialOrder.rel
          (aspis_prover.state_only_hiding.sample_mask_h1_padding_from dg (liftSeedExp h s0) v0 r0 active dependent)
          (mapRes (Prod.map id (liftSeedExp h))
            (aspis_prover.state_only_hiding.sample_mask_h1_padding_from dg0 s0 v0 r0 active dependent)) := by
      refine aspis_prover.state_only_hiding.sample_mask_h1_padding_from.fixpoint_induct dg active dependent
        (motive := fun f => ∀ s0 v0 r0,
          Lean.Order.PartialOrder.rel (f (liftSeedExp h s0) v0 r0)
            (mapRes (Prod.map id (liftSeedExp h))
              (aspis_prover.state_only_hiding.sample_mask_h1_padding_from dg0 s0 v0 r0 active dependent)))
        ?_ ?_
      · apply Lean.Order.admissible_pi; intro s0
        apply Lean.Order.admissible_pi; intro v0
        apply Lean.Order.admissible_pi; intro r0
        exact admissible_rel_apply3 (liftSeedExp h s0) v0 r0 _
      · intro f ih s0 v0 r0
        dsimp only
        conv_rhs => rw [aspis_prover.state_only_hiding.sample_mask_h1_padding_from]
        simp +zetaHave only [mapRes_bind, mapRes_ok]
        apply bind_mono_k; intro i
        rw [mapRes_ite]; split
        · rw [mapRes_ok]; exact Lean.Order.PartialOrder.rel_refl
        · simp +zetaHave only [mapRes_bind]
          apply bind_mono_k; intro b
          rw [sample_mask_h1_padding_row_congr dg dg0 h hdig s0 r0 b dependent, bind_mapRes]
          simp +zetaHave only [Aeneas.Std.uncurry_apply_pair, uncurry_eq, Prod.map, id, mapRes_bind]
          apply bind_mono_k; rintro ⟨r, s1⟩
          simp +zetaHave only [mapRes_bind]
          apply bind_mono_k; intro cf
          cases cf with
          | Break residual =>
            dsimp only; simp +zetaHave only [mapRes_bind, mapRes_ok]
            apply bind_mono_k; intro r1
            exact Lean.Order.PartialOrder.rel_refl
          | Continue val =>
            dsimp only; try simp +zetaHave only [mapRes_bind]
            apply bind_mono_k; intro v1
            try simp +zetaHave only [mapRes_bind]
            apply bind_mono_k; intro i1
            exact ih s1 v1 i1
    exact h1 s values row
  · have h2 : ∀ s0 v0 r0,
        Lean.Order.PartialOrder.rel
          (aspis_prover.state_only_hiding.sample_mask_h1_padding_from dg0 s0 v0 r0 active dependent)
          (mapRes (Prod.map id forgetSeedExp)
            (aspis_prover.state_only_hiding.sample_mask_h1_padding_from dg (liftSeedExp h s0) v0 r0 active dependent)) := by
      refine aspis_prover.state_only_hiding.sample_mask_h1_padding_from.fixpoint_induct dg0 active dependent
        (motive := fun g => ∀ s0 v0 r0,
          Lean.Order.PartialOrder.rel (g s0 v0 r0)
            (mapRes (Prod.map id forgetSeedExp)
              (aspis_prover.state_only_hiding.sample_mask_h1_padding_from dg (liftSeedExp h s0) v0 r0 active dependent)))
        ?_ ?_
      · apply Lean.Order.admissible_pi; intro s0
        apply Lean.Order.admissible_pi; intro v0
        apply Lean.Order.admissible_pi; intro r0
        exact admissible_rel_apply3 s0 v0 r0 _
      · intro g ih s0 v0 r0
        dsimp only
        conv_rhs => rw [aspis_prover.state_only_hiding.sample_mask_h1_padding_from]
        simp +zetaHave only [mapRes_bind, mapRes_ok]
        apply bind_mono_k; intro i
        rw [mapRes_ite]; split
        · rw [mapRes_ok]; simp only [Prod.map, id, forgetSeedExp_lift]; exact Lean.Order.PartialOrder.rel_refl
        · simp +zetaHave only [mapRes_bind]
          apply bind_mono_k; intro b
          rw [sample_mask_h1_padding_row_congr dg dg0 h hdig s0 r0 b dependent, bind_mapRes]
          simp +zetaHave only [Aeneas.Std.uncurry_apply_pair, uncurry_eq, Prod.map, id, mapRes_bind]
          apply bind_mono_k; rintro ⟨r, s1⟩
          simp +zetaHave only [mapRes_bind]
          apply bind_mono_k; intro cf
          cases cf with
          | Break residual =>
            dsimp only; simp +zetaHave only [mapRes_bind, mapRes_ok, Prod.map, id, forgetSeedExp_lift]
            apply bind_mono_k; intro r1
            exact Lean.Order.PartialOrder.rel_refl
          | Continue val =>
            dsimp only; try simp +zetaHave only [mapRes_bind]
            apply bind_mono_k; intro v1
            try simp +zetaHave only [mapRes_bind]
            apply bind_mono_k; intro i1
            exact ih s1 v1 i1
    exact h2 s values row

theorem sample_mask_h1_padding_congr
    (s : aspis_prover.state_only_hiding.SeedExpander Unit)
    (active : Array Bool 1024#usize) (dependent : Std.Usize) :
    aspis_prover.state_only_hiding.sample_mask_h1_padding dg (liftSeedExp h s) active dependent =
    mapRes (Prod.map id (liftSeedExp h))
      (aspis_prover.state_only_hiding.sample_mask_h1_padding dg0 s active dependent) := by
  unfold aspis_prover.state_only_hiding.sample_mask_h1_padding
  msimp [sample_mask_h1_padding_from_congr dg dg0 h hdig]

theorem build_mask_material_for_layout_congr
    {T1 : Type} (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T1)
    (precommit_binding : Array Std.U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (private_entropy : Array Std.U8 32#usize) (nonce_store : T1)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize) :
    aspis_prover.state_only_hiding.build_mask_material_for_layout
      dg st h precommit_binding context private_entropy nonce_store cells active =
    aspis_prover.state_only_hiding.build_mask_material_for_layout
      dg0 st () precommit_binding context private_entropy nonce_store cells active := by
  unfold aspis_prover.state_only_hiding.build_mask_material_for_layout
  simp +zetaHave only [Aeneas.Std.bind_tc_eq, bind_mapRes,
    Aeneas.Std.uncurry_apply_pair, uncurry_eq, uncurry_eta, prod_casesOn_eq, Prod.map, id,
    derive_state_only_mask_seed_from_entropy_ref_congr dg dg0 h hdig,
    seedExpander_new_congr dg dg0 h,
    sample_mask_cells_congr dg dg0 h hdig,
    sample_mask_columns_congr dg dg0 h hdig,
    sample_mask_g_congr dg dg0 h hdig,
    sample_mask_h1_padding_congr dg dg0 h hdig]

theorem build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_congr
    {T1 : Type} (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T1)
    (precommit_binding : Array Std.U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (private_entropy : Array Std.U8 32#usize) (nonce_store : T1) :
    aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
      dg st h precommit_binding context private_entropy nonce_store =
    aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
      dg0 st () precommit_binding context private_entropy nonce_store := by
  unfold aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
  simp only [build_mask_material_for_layout_congr dg dg0 h hdig]
  rfl

theorem reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest_congr
    {T1 : Type} (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T1)
    (self : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (precommit_binding : Array Std.U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (nonce_store : T1) :
    aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      dg st self h precommit_binding context nonce_store =
    aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      dg0 st self () precommit_binding context nonce_store := by
  unfold aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
  simp +zetaHave only [build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_congr dg dg0 h hdig, hdig]

/-! ## Group 3: `host_commitment` & `multiproof` (Defs 41–55) -/

theorem plain_leaves_loop_body_congr
    (tag : Std.U8) (lanes : Slice Std.Usize) (words : Slice host_commitment.Word)
    (leaves : Slice (Array Std.U8 32#usize)) (u : Std.Usize) :
    host_commitment.plain_leaves_loop.body dg h tag lanes words leaves u =
    host_commitment.plain_leaves_loop.body dg0 () tag lanes words leaves u := by
  unfold host_commitment.plain_leaves_loop.body
  simp only [leaf_with_digest_congr dg dg0 h hdig]

theorem plain_leaves_loop_congr
    (tag : Std.U8) (lanes : Slice Std.Usize) (words : Slice host_commitment.Word)
    (leaves : Slice (Array Std.U8 32#usize)) (u : Std.Usize) :
    host_commitment.plain_leaves_loop dg h tag lanes words leaves u =
    host_commitment.plain_leaves_loop dg0 () tag lanes words leaves u := by
  unfold host_commitment.plain_leaves_loop
  exact loop_eq_congr _ _ (fun ⟨l, u1⟩ => plain_leaves_loop_body_congr dg dg0 h hdig tag lanes words l u1) _

theorem plain_leaves_congr
    (tag : Std.U8) (lanes : Slice Std.Usize) (words : Slice host_commitment.Word)
    (leaves : Slice (Array Std.U8 32#usize)) :
    host_commitment.plain_leaves dg h tag lanes words leaves =
    host_commitment.plain_leaves dg0 () tag lanes words leaves :=
  plain_leaves_loop_congr dg dg0 h hdig tag lanes words leaves 0#usize

theorem salted_leaves_loop_body_congr
    (tag : Std.U8) (lanes : Slice Std.Usize) (words : Slice host_commitment.Word)
    (salts : host_commitment.PrivateSalts) (leaves : Slice (Array Std.U8 32#usize)) (u : Std.Usize) :
    host_commitment.salted_leaves_loop.body dg h tag lanes words salts leaves u =
    host_commitment.salted_leaves_loop.body dg0 () tag lanes words salts leaves u := by
  unfold host_commitment.salted_leaves_loop.body
  simp only [private_leaf_hash_with_digest_congr dg dg0 h hdig]

theorem salted_leaves_loop_congr
    (tag : Std.U8) (lanes : Slice Std.Usize) (words : Slice host_commitment.Word)
    (salts : host_commitment.PrivateSalts) (leaves : Slice (Array Std.U8 32#usize)) (u : Std.Usize) :
    host_commitment.salted_leaves_loop dg h tag lanes words salts leaves u =
    host_commitment.salted_leaves_loop dg0 () tag lanes words salts leaves u := by
  unfold host_commitment.salted_leaves_loop
  exact loop_eq_congr _ _ (fun ⟨l, u1⟩ => salted_leaves_loop_body_congr dg dg0 h hdig tag lanes words salts l u1) _

theorem salted_leaves_congr
    (tag : Std.U8) (lanes : Slice Std.Usize) (words : Slice host_commitment.Word)
    (salts : host_commitment.PrivateSalts) (leaves : Slice (Array Std.U8 32#usize)) :
    host_commitment.salted_leaves dg h tag lanes words salts leaves =
    host_commitment.salted_leaves dg0 () tag lanes words salts leaves :=
  salted_leaves_loop_congr dg dg0 h hdig tag lanes words salts leaves 0#usize

theorem binary_parent_congr (left right : Array Std.U8 32#usize) :
    multiproof.binary_parent dg h left right =
    multiproof.binary_parent dg0 () left right := by
  unfold multiproof.binary_parent
  simp only [hdig]

theorem binary_parent_level_loop_body_congr
    (level : Slice (Array Std.U8 32#usize))
    (next : alloc.vec.Vec (Array Std.U8 32#usize)) (i : Std.Usize) :
    multiproof.binary_parent_level_loop.body dg h level next i =
    multiproof.binary_parent_level_loop.body dg0 () level next i := by
  unfold multiproof.binary_parent_level_loop.body
  simp only [binary_parent_congr dg dg0 h hdig]

theorem binary_parent_level_loop_congr
    (level : Slice (Array Std.U8 32#usize))
    (next : alloc.vec.Vec (Array Std.U8 32#usize)) (i : Std.Usize) :
    multiproof.binary_parent_level_loop dg h level next i =
    multiproof.binary_parent_level_loop dg0 () level next i := by
  unfold multiproof.binary_parent_level_loop
  exact loop_eq_congr _ _ (fun ⟨n, i1⟩ => binary_parent_level_loop_body_congr dg dg0 h hdig level n i1) _

theorem binary_parent_level_congr (level : Slice (Array Std.U8 32#usize)) :
    multiproof.binary_parent_level dg h level =
    multiproof.binary_parent_level dg0 () level := by
  unfold multiproof.binary_parent_level
  simp only [binary_parent_level_loop_congr dg dg0 h hdig]

theorem binaryTree_new_loop_body_congr
    (iter : core.ops.range.Range Std.Usize)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) :
    multiproof.BinaryTree.new_loop.body dg h iter levels =
    multiproof.BinaryTree.new_loop.body dg0 () iter levels := by
  unfold multiproof.BinaryTree.new_loop.body
  simp only [binary_parent_level_congr dg dg0 h hdig]

theorem binaryTree_new_loop_congr
    (iter : core.ops.range.Range Std.Usize)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) :
    multiproof.BinaryTree.new_loop dg iter h levels =
    multiproof.BinaryTree.new_loop dg0 iter () levels := by
  unfold multiproof.BinaryTree.new_loop
  exact loop_eq_congr _ _ (fun ⟨it, lv⟩ => binaryTree_new_loop_body_congr dg dg0 h hdig it lv) _

theorem binaryTree_new_congr (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) :
    multiproof.BinaryTree.new dg h leaves =
    multiproof.BinaryTree.new dg0 () leaves := by
  unfold multiproof.BinaryTree.new
  simp only [binaryTree_new_loop_congr dg dg0 h hdig]

theorem commitment_build_congr
    (domain : host_commitment.EncodingDomain) (time : host_commitment.CommitmentTime)
    (messages : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (variant : transport.Variant) (private_salts : Option host_commitment.PrivateSalts) :
    host_commitment.Commitment.build dg h domain time messages variant private_salts =
    host_commitment.Commitment.build dg0 () domain time messages variant private_salts := by
  unfold host_commitment.Commitment.build
  simp only [plain_leaves_congr dg dg0 h hdig, salted_leaves_congr dg dg0 h hdig,
    binaryTree_new_congr dg dg0 h hdig]
  rfl

theorem commitment_new_salted_congr
    (domain : host_commitment.EncodingDomain) (time : host_commitment.CommitmentTime)
    (messages : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (variant : transport.Variant) (salts : host_commitment.PrivateSalts) :
    host_commitment.Commitment.new_salted dg h domain time messages variant salts =
    host_commitment.Commitment.new_salted dg0 () domain time messages variant salts := by
  unfold host_commitment.Commitment.new_salted
  exact commitment_build_congr dg dg0 h hdig domain time messages variant (some salts)

end DigestParamA

end PTOP.R2L.FixWrap
