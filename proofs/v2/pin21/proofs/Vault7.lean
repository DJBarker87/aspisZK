import AspisV2Pool.Funs

noncomputable section
namespace V2.Pin7
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

-- Local inversion rules from funds11/OrderedHistory.lean.
private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let x ← m; f x) = Result.ok b) : ∃ a, m = Result.ok a ∧ f a = Result.ok b := by
  cases hm : m.match with
  | ok a =>
    have hm' : m = .ok a := Result.match.isOk.mp hm
    exact ⟨a, hm', by rw [hm', Aeneas.Std.bind_ok] at h; exact h⟩
  | vis e k =>
    have hm' : m = .vis e k := Result.match.isVis.mp hm
    rw [hm', Aeneas.Std.bind_vis] at h; simp at h
  | div =>
    have hm' : m = .div := Result.match.isDiv.mp hm
    rw [hm', Aeneas.Std.bind_div] at h; simp at h

private theorem ok_err_ne_ok {α ε : Type} {e : ε} {a : α}
    (h : (Result.ok (core.result.Result.Err e) : Result (core.result.Result α ε)) =
      Result.ok (core.result.Result.Ok a)) : False := by
  have hEq := Result.ok_injective h
  cases hEq

private theorem from_residual_ne_ok {α ε₁ ε₂ : Type}
    (inst : core.convert.From ε₂ ε₁) (e : ε₁) (a : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst (.Err e) ≠
      Result.ok (core.result.Result.Ok a) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  intro h
  obtain ⟨_, _, h2⟩ := bind_ok_inv h
  exact ok_err_ne_ok h2

private theorem try_branch_cases {α ε : Type}
    {r : core.result.Result α ε}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = Result.ok cf) :
    (∃ a, r = core.result.Result.Ok a ∧ cf = core.ops.control_flow.ControlFlow.Continue a) ∨
    (∃ err, r = core.result.Result.Err err ∧
      cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err err)) := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inl ⟨a, rfl, (Result.ok_injective h).symm⟩
  | Err err =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inr ⟨err, rfl, (Result.ok_injective h).symm⟩

macro "stepVaultTry" h:ident val:ident hOk:ident : tactic => `(tactic| (
  obtain ⟨cf__, hBr__, $h:ident⟩ := bind_ok_inv $h:ident
  rcases try_branch_cases hBr__ with ⟨$val:ident, $hOk:ident, hCf__⟩ | ⟨err__, _, hCf__⟩
  swap
  · rw [hCf__] at $h:ident
    dsimp only at $h:ident
    exact False.elim (from_residual_ne_ok _ err__ _ $h:ident)
  rw [hCf__] at $h:ident
  dsimp only at $h:ident))

macro "vaultLane" h:ident : tactic => `(tactic| (
  obtain ⟨_, _, $h:ident⟩ := bind_ok_inv $h:ident
  obtain ⟨r__, _, $h:ident⟩ := bind_ok_inv $h:ident
  rcases r__ with ⟨_, _⟩ | e__
  swap
  · exact False.elim (ok_err_ne_ok $h:ident)))

/-- The SPL branch passes the key returned by the canonical search to the vault
planner and records the same key and bump in its successful plan. -/
theorem init_authority {p a mint idx rent plan}
    (h : plan_initialize_accounts_24 p a mint false idx rent = .ok (.Ok plan)) :
    pair_forest.pool_v1_pair_forest_master_address p mint =
      .ok (plan.expected_master, plan.master_bump) ∧
    vault.pool_v1_vault_authority_address p plan.expected_master =
      .ok (plan.vault_authority, plan.vault_authority_bump) ∧
    ∃ ai, Slice.index_usize a idx = .ok ai ∧
      processor.plan_vault_initialization p plan.expected_master mint ai plan.vault_authority =
        .ok (.Ok plan.vault_prep) := by
  unfold plan_initialize_accounts_24 at h
  obtain ⟨⟨master, mb⟩, hm, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  stepVaultTry h _prep _hprep
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨auth, bump⟩, ha, h⟩ := bind_ok_inv h
  obtain ⟨ai, hi, h⟩ := bind_ok_inv h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  stepVaultTry h vp hv
  iterate 8 vaultLane h
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  exact ⟨hm, ha, ai, hi, hv ▸ hr⟩

theorem init_native_zero {p a mint idx rent plan}
    (h : plan_initialize_accounts_24 p a mint true idx rent = .ok (.Ok plan)) :
    plan.vault_authority_bump = 0#u8 := by
  unfold plan_initialize_accounts_24 at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  stepVaultTry h _prep _hprep
  simp only [↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  stepVaultTry h _vp _hv
  iterate 8 vaultLane h
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  rfl

theorem registry_match {seeds p k}
    (h : registry.stored_bump_address_matches seeds p k = .ok true) :
    ∃ addr, AspisV2Pool.solana_pubkey.Pubkey.create_program_address seeds p = .ok (.Ok addr) ∧
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq addr k = .ok true := by
  unfold registry.stored_bump_address_matches at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok addr => exact ⟨addr, hr, h⟩

macro "vaultGuard" h:ident : tactic => `(tactic| (
  split at $h:ident
  · obtain ⟨_, _, $h:ident⟩ := bind_ok_inv $h:ident
    exact False.elim (ok_err_ne_ok $h:ident)))

theorem withdrawal_authority {p master key owner exe signer writable empty hints b addr used}
    (h : vault.withdrawal_vault_authority_v1 p master key owner exe signer writable empty
      (some hints) b = .ok (.Ok (addr, used))) :
    hints.vault_authority = b ∧ used = b ∧ vault.stored_vault_authority p master b = .ok (.Ok addr) ∧
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
      key addr = .ok false ∧ exe = false ∧ signer = false ∧ writable = false ∧ empty = true := by
  unfold vault.withdrawal_vault_authority_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  stepVaultTry h val hv
  vaultGuard h
  rename_i heq
  obtain ⟨ne, hn, h⟩ := bind_ok_inv h
  vaultGuard h
  rename_i he
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  vaultGuard h
  vaultGuard h
  vaultGuard h
  vaultGuard h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))
    refine ⟨?_, rfl, hv ▸ hr, ?_, ?_, ?_, ?_, by assumption⟩
    · simpa only [bne_iff_ne, not_not] using heq
    · simpa [show ne = false by simpa using he] using hn
    all_goals simp_all only [Bool.not_eq_true]
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact False.elim (ok_err_ne_ok h)

#print axioms init_authority
#print axioms init_native_zero
#print axioms registry_match
#print axioms withdrawal_authority
end V2.Pin7
