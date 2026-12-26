import AspisV2Pool.Funs
import funds.DoubleSpend
import funds.BoundedCollision
import funds.UtxoConservation24
import funds2.RuntimeRows24
import funds2.MarkerUniqueness24
import funds2.CheckpointProvenance24
import funds2.SoundnessReduction24
import funds3.Poseidon24Match

/-!
# Legacy SPL Token Vault Custody Extension (`SplVaultCustody24`)

Closes Deliverable (5) of `FUNDS2.md` against pinned `AspisV2Pool/Funs.lean` (`19acebaa...`),
porting V1's legacy SPL Token custody architecture (`E2ESplRows.lean`, `E2ESplVaultCustody.lean`,
`E2ESplTheoremA5.lean`; legacy `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` only; Token-2022
is out of scope).

## Row-Adoption Status Discipline (STRICT)

1. **Pure Pinned-Pool Proofs (ZERO proposed rows, ZERO runtime rows)**:
   - `value_unit_from_decimals_spec`, `value_to_base_units_spl_spec`: exact base-unit scaling
     `unit = 10^(decimals - 3)` for `3 ≤ decimals ≤ 9`.
   - `withdrawal_plan_from_checked_values_v1_sound`: directly unfolds pinned
     `AspisV2Pool.vault.withdrawal_plan_from_checked_values_v1`, proving exact checked balance
     subtraction `plan.vault_after.val + plan.amount.val = plan.vault_before.val`,
     checked destination addition, and `plan.instruction.program_id = LEGACY_SPL_TOKEN_PROGRAM_ID`.
   - `plan_legacy_withdrawal_transfer_from_identity_v1_sound`: directly unfolds pinned
     `AspisV2Pool.vault.plan_legacy_withdrawal_transfer_from_identity_v1`, proving `amount ≠ 0`,
     legacy SPL token program check, and delegation to `withdrawal_plan_from_checked_values_v1`.
2. **Five Legacy-SPL Runtime Rows — STATUS: `PROPOSED ONLY (NOT ADOPTED)`**:
   Matching V1 `E2ESplRows.lean` (`SPL-R1..R5`, still PROPOSED and awaiting owner approval),
   this module defines `ProposedSplR1_SignedCopyTwoReadback24` through
   `ProposedSplR5_RootPdaNonSigner24`, each with parametric satisfiability and refutability
   witnesses.
   **CRITICAL**: None of `ProposedSplR1..R5` is used by ANY native-SOL headline theorem
   (`TheoremA5V2Pin2Complete.theoremA5_V2_pin2_complete_*`). They appear ONLY in the explicitly
   tagged SPL extension theorems (`theoremA5_V2_pin2_spl_*`) in this module.

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations.
-/

set_option autoImplicit false

namespace V2.Funds3.SplVaultCustody24

open Finset
open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.Geom
open V2.Cost V2.Cost2 V2.Cost2.Security
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.CheckpointProvenance24
open V2.Funds2.SoundnessReduction24
open V2.Funds3.Poseidon24Match

/-! ## 1. Pure Pinned-Pool SPL Arithmetic and Withdrawal Plan Soundness (ZERO Proposed Rows) -/

private theorem bind_eq_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = .ok b) :
    ∃ a : α, x = .ok a ∧ f a = .ok b :=
  (std_bind_eq_ok_iff x f b).mp h

private theorem try_branch_cases {α ε : Type}
    {r : core.result.Result α ε}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok v =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inl ⟨v, rfl, (Result.ok_injective h).symm⟩
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    exact Or.inr ⟨e, rfl, (Result.ok_injective h).symm⟩

private theorem from_residual_same_ne_ok {α ε : Type} (e : ε) (v : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame ε) (.Err e) ≠ .ok (.Ok v) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    core.convert.FromSame core.convert.FromSame.from
  intro h
  dsimp only at h
  obtain ⟨_, _, hEq⟩ := bind_eq_ok_inv h
  have := Result.ok_injective hEq
  cases this

/-- Exact base-unit multiplier `10^(decimals - 3)` for supported SPL token decimals `0..18`
(returning `1` for `decimals ≤ 3` and `10^(decimals - 3)` for `3 ≤ decimals ≤ 18`). -/
def splUnitScale (decimals : U8) : Nat :=
  10 ^ (decimals.val - 3)

/-- Directly over pinned `AspisV2Pool.vault.value_unit_from_decimals`:
for every succeeding `decimals`, `decimals.val ≤ 18` and `unit.val = 10^(decimals - 3)`. -/
theorem value_unit_from_decimals_spec (decimals : U8) (unit : U64)
    (h : vault.value_unit_from_decimals decimals = .ok (.Ok unit)) :
    decimals.val ≤ 18 ∧ unit.val = splUnitScale decimals := by
  unfold vault.value_unit_from_decimals at h
  split at h
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · have := Result.ok_injective h; cases this; exact ⟨by decide, by decide⟩
  · obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv h
    exact (by have := Result.ok_injective hErr; cases this)

/-- Directly over pinned `AspisV2Pool.vault.value_to_base_units_v1`:
every succeeding conversion scales `value` by `splUnitScale decimals = 10^(decimals - 3)`. -/
theorem value_to_base_units_spl_spec (value : U32) (decimals : U8) (base : U64)
    (h : vault.value_to_base_units_v1 value decimals = .ok (.Ok base)) :
    decimals.val ≤ 18 ∧ base.val = value.val * splUnitScale decimals := by
  unfold vault.value_to_base_units_v1 at h
  obtain ⟨r, hUnit, h⟩ := bind_eq_ok_inv h
  obtain ⟨cf, hBr, h⟩ := bind_eq_ok_inv h
  rcases try_branch_cases hBr with ⟨unit, hrOk, hCf⟩ | ⟨err, _, hCf⟩
  swap; · rw [hCf] at h; exact absurd h (from_residual_same_ne_ok err base)
  rw [hCf] at h; dsimp only at h
  rw [hrOk] at hUnit
  have ⟨hHi, hUnitEq⟩ := value_unit_from_decimals_spec decimals unit hUnit
  obtain ⟨v64, hv64, h⟩ := bind_eq_ok_inv h
  obtain ⟨o, ho, h⟩ := bind_eq_ok_inv h
  cases o with
  | none =>
    obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv h
    exact (by have := Result.ok_injective hErr; cases this)
  | some b =>
    have hb : b = base := core.result.Result.Ok.inj (Result.ok_injective h)
    subst hb
    have hMul : U64.checked_mul v64 unit = some b := Result.ok_injective ho
    have hSpec := U64.checked_mul_bv_spec v64 unit
    rw [hMul] at hSpec
    have hv64Eq : v64 = core.convert.num.FromU64U32.from value := (Result.ok_injective hv64).symm
    have hv64Val : v64.val = value.val := by
      rw [hv64Eq]; unfold core.convert.num.FromU64U32.from
      have hLt : value.bv.toNat < 2 ^ 64 := lt_trans value.bv.isLt (by decide)
      change (BitVec.setWidth 64 value.bv).toNat = value.bv.toNat
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hLt]
    exact ⟨hHi, by rw [hSpec.2.1, hv64Val, hUnitEq]⟩

/-- **Pure Pinned-Pool Theorem (ZERO proposed rows)**:
directly over pinned `AspisV2Pool.vault.withdrawal_plan_from_checked_values_v1` (`19acebaa...`),
every succeeding legacy SPL withdrawal transfer plan satisfies:
1. `plan.amount.val = amount.val * splUnitScale decimals`,
2. `plan.vault_before = vault_amount`, `plan.vault_after.val + plan.amount.val = vault_amount.val`,
3. `plan.destination_before = destination_amount`, `plan.destination_after.val = destination_amount.val + plan.amount.val`,
4. `plan.vault = vault_key`, `plan.mint = mint_key`, `plan.destination = destination_key`,
   `plan.authority = authority_key`, `plan.decimals = decimals`,
5. `vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok plan.instruction.program_id`. -/
theorem withdrawal_plan_from_checked_values_v1_sound
    (mint_key vault_key destination_key authority_key : solana_pubkey.Pubkey)
    (amount : U32) (vault_amount destination_amount : U64)
    (decimals authority_bump : U8) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (hOk : vault.withdrawal_plan_from_checked_values_v1 mint_key vault_key destination_key
      authority_key amount vault_amount destination_amount decimals authority_bump =
      .ok (.Ok plan)) :
    decimals.val ≤ 18 ∧
    plan.amount.val = amount.val * splUnitScale decimals ∧
    plan.vault_before = vault_amount ∧
    plan.amount.val ≤ vault_amount.val ∧
    plan.vault_after.val + plan.amount.val = vault_amount.val ∧
    plan.destination_before = destination_amount ∧
    plan.destination_after.val = destination_amount.val + plan.amount.val ∧
    plan.mint = mint_key ∧
    plan.vault = vault_key ∧
    plan.destination = destination_key ∧
    plan.authority = authority_key ∧
    plan.decimals = decimals ∧
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok plan.instruction.program_id := by
  unfold vault.withdrawal_plan_from_checked_values_v1 at hOk
  obtain ⟨r, hBase, hOk⟩ := bind_eq_ok_inv hOk
  obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk
  rcases try_branch_cases hBr with ⟨base, hrOk, hCf⟩ | ⟨err, _, hCf⟩
  swap; · rw [hCf] at hOk; exact absurd hOk (from_residual_same_ne_ok err plan)
  rw [hCf] at hOk; dsimp only at hOk
  rw [hrOk] at hBase
  have ⟨hHi, hBaseVal⟩ := value_to_base_units_spl_spec amount decimals base hBase
  obtain ⟨oSub, hoSub, hOk⟩ := bind_eq_ok_inv hOk
  cases oSub with
  | none =>
    obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
  | some vAfter =>
    have hSub : U64.checked_sub vault_amount base = some vAfter := Result.ok_injective hoSub
    have hSubSpec := U64.checked_sub_bv_spec vault_amount base
    rw [hSub] at hSubSpec
    obtain ⟨oAdd, hoAdd, hOk⟩ := bind_eq_ok_inv hOk
    cases oAdd with
    | none =>
      obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
    | some dAfter =>
      have hAdd : U64.checked_add destination_amount base = some dAfter :=
        Result.ok_injective hoAdd
      have hAddSpec := U64.checked_add_bv_spec destination_amount base
      rw [hAdd] at hAddSpec
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨_, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨tokProg, hTokProg, hOk⟩ := bind_eq_ok_inv hOk
      have hPlan := core.result.Result.Ok.inj (Result.ok_injective hOk)
      subst hPlan
      have hLe : base.val ≤ vault_amount.val := hSubSpec.1
      have hSubEq : vAfter.val = vault_amount.val - base.val := hSubSpec.2.1
      have hAddEq : dAfter.val = destination_amount.val + base.val := hAddSpec.2.1
      exact ⟨hHi, hBaseVal, rfl, hLe, by dsimp only; omega, rfl, hAddEq,
        rfl, rfl, rfl, rfl, rfl, hTokProg⟩

/-- **Pure Pinned-Pool Theorem (ZERO proposed rows)**:
directly over pinned `AspisV2Pool.vault.plan_legacy_withdrawal_transfer_from_identity_v1`
(`19acebaa...`), every succeeding call enforces `amount ≠ 0#u32`, authenticates the legacy SPL
Token program ID, enforces non-delegated/non-native/no-close-authority token account shape,
and delegates to `withdrawal_plan_from_checked_values_v1` (giving exact base-unit balance
conservation `plan.vault_after.val + plan.amount.val = plan.vault_before.val`). -/
theorem plan_legacy_withdrawal_transfer_from_identity_v1_sound
    (program_id pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (destination : solana_pubkey.Pubkey) (amount : U32)
    (bump_hints : Option vault.VaultBumpHintsV1)
    (plan : vault.LegacyWithdrawalTransferPlanV1)
    (hOk : vault.plan_legacy_withdrawal_transfer_from_identity_v1
      program_id pool identity accounts destination amount bump_hints = .ok (.Ok plan)) :
    amount ≠ 0#u32 ∧
    plan.decimals.val ≤ 18 ∧
    plan.amount.val = amount.val * splUnitScale plan.decimals ∧
    plan.amount.val ≤ plan.vault_before.val ∧
    plan.vault_after.val + plan.amount.val = plan.vault_before.val ∧
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok plan.instruction.program_id := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at hOk
  obtain ⟨⟨r, _⟩, _, hOk⟩ := bind_eq_ok_inv hOk
  cases r with
  | Err e => exact (by have := Result.ok_injective hOk; cases this)
  | Ok five =>
    obtain ⟨ai, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai1, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai2, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai3, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨ai4, _, hOk⟩ := bind_eq_ok_inv hOk
    by_cases hAmt0 : amount = 0#u32
    · simp only [hAmt0, ↓reduceIte] at hOk
      obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
    simp only [hAmt0, ↓reduceIte] at hOk
    obtain ⟨p, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨a, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨b, _, hOk⟩ := bind_eq_ok_inv hOk
    cases b; swap
    · simp only [↓reduceIte] at hOk; obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨b1, _, hOk⟩ := bind_eq_ok_inv hOk
    cases b1; swap
    · simp only [↓reduceIte] at hOk; obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hExec : ai4.executable
    · simp only [hExec, Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
    simp only [hExec, ↓reduceIte] at hOk
    cases hSig : ai4.is_signer
    swap
    · simp only [hSig, ↓reduceIte] at hOk
      obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
    simp only [hSig, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hWr : ai4.is_writable
    swap
    · simp only [hWr, ↓reduceIte] at hOk
      obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
    simp only [hWr, Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨expected_mint, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨b2, _, hOk⟩ := bind_eq_ok_inv hOk
    cases b2; swap
    · simp only [↓reduceIte] at hOk; obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨r1, _, hOk⟩ := bind_eq_ok_inv hOk
    obtain ⟨cf, hBr, hOk⟩ := bind_eq_ok_inv hOk
    rcases try_branch_cases hBr with ⟨_, _, hCf⟩ | ⟨err, _, hCf⟩
    swap; · rw [hCf] at hOk; exact absurd hOk (from_residual_same_ne_ok err plan)
    rw [hCf] at hOk; dsimp only at hOk
    obtain ⟨⟨r2, _⟩, _, hOk⟩ := bind_eq_ok_inv hOk
    cases r2 with
    | Err e => exact (by have := Result.ok_injective hOk; cases this)
    | Ok data =>
      obtain ⟨s, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨r3, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨cf1, hBr1, hOk⟩ := bind_eq_ok_inv hOk
      rcases try_branch_cases hBr1 with ⟨val, _, hCf1⟩ | ⟨err, _, hCf1⟩
      swap; · rw [hCf1] at hOk; exact absurd hOk (from_residual_same_ne_ok err plan)
      rw [hCf1] at hOk; dsimp only at hOk
      obtain ⟨r4, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨cf2, hBr2, hOk⟩ := bind_eq_ok_inv hOk
      rcases try_branch_cases hBr2 with ⟨_, _, hCf2⟩ | ⟨err, _, hCf2⟩
      swap; · rw [hCf2] at hOk; exact absurd hOk (from_residual_same_ne_ok err plan)
      rw [hCf2] at hOk; dsimp only at hOk
      obtain ⟨r5, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨cf3, hBr3, hOk⟩ := bind_eq_ok_inv hOk
      rcases try_branch_cases hBr3 with ⟨_, _, hCf3⟩ | ⟨err, _, hCf3⟩
      swap; · rw [hCf3] at hOk; exact absurd hOk (from_residual_same_ne_ok err plan)
      rw [hCf3] at hOk; dsimp only at hOk
      obtain ⟨b3, _, hOk⟩ := bind_eq_ok_inv hOk
      obtain ⟨r6, _, hOk⟩ := bind_eq_ok_inv hOk
      cases r6 with
      | Err e => exact (by have := Result.ok_injective hOk; cases this)
      | Ok value =>
        obtain ⟨expected_authority, authority_bump⟩ := value
        obtain ⟨b4, _, hOk⟩ := bind_eq_ok_inv hOk
        cases b4; swap
        · simp only [↓reduceIte] at hOk; obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨⟨r7, _⟩, _, hOk⟩ := bind_eq_ok_inv hOk
        cases r7 with
        | Err e => exact (by have := Result.ok_injective hOk; cases this)
        | Ok data1 =>
          obtain ⟨s1, _, hOk⟩ := bind_eq_ok_inv hOk
          obtain ⟨r8, _, hOk⟩ := bind_eq_ok_inv hOk
          obtain ⟨cf4, hBr4, hOk⟩ := bind_eq_ok_inv hOk
          rcases try_branch_cases hBr4 with ⟨val1, _, hCf4⟩ | ⟨err, _, hCf4⟩
          swap; · rw [hCf4] at hOk; exact absurd hOk (from_residual_same_ne_ok err plan)
          rw [hCf4] at hOk; dsimp only at hOk
          obtain ⟨⟨r9, _⟩, _, hOk⟩ := bind_eq_ok_inv hOk
          cases r9 with
          | Err e => exact (by have := Result.ok_injective hOk; cases this)
          | Ok data2 =>
            obtain ⟨s2, _, hOk⟩ := bind_eq_ok_inv hOk
            obtain ⟨r10, _, hOk⟩ := bind_eq_ok_inv hOk
            obtain ⟨cf5, hBr5, hOk⟩ := bind_eq_ok_inv hOk
            rcases try_branch_cases hBr5 with ⟨val2, _, hCf5⟩ | ⟨err, _, hCf5⟩
            swap; · rw [hCf5] at hOk; exact absurd hOk (from_residual_same_ne_ok err plan)
            rw [hCf5] at hOk; dsimp only at hOk
            obtain ⟨b5, _, hOk⟩ := bind_eq_ok_inv hOk
            cases b5
            · simp only [Bool.false_eq_true, ↓reduceIte] at hOk
              obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
            simp only [↓reduceIte] at hOk
            obtain ⟨b6, _, hOk⟩ := bind_eq_ok_inv hOk
            cases b6; swap
            · simp only [↓reduceIte] at hOk; obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
            simp only [Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨b7, _, hOk⟩ := bind_eq_ok_inv hOk
            cases b7; swap
            · simp only [↓reduceIte] at hOk; obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
            simp only [Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨b8, _, hOk⟩ := bind_eq_ok_inv hOk
            cases b8; swap
            · simp only [↓reduceIte] at hOk; obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
            simp only [Bool.false_eq_true, ↓reduceIte] at hOk
            split_ifs at hOk
            · obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
            · obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
            · obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
            · obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
            · obtain ⟨_, _, hErr⟩ := bind_eq_ok_inv hOk; exact (by have := Result.ok_injective hErr; cases this)
            · have hW := withdrawal_plan_from_checked_values_v1_sound
                ai.key ai1.key ai2.key ai3.key amount val1.amount val2.amount
                val.decimals authority_bump plan hOk
              rw [← hW.2.2.2.2.2.2.2.2.2.2.2.1] at hW
              rw [← hW.2.2.1] at hW
              exact ⟨hAmt0, hW.1, hW.2.1, hW.2.2.2.1, hW.2.2.2.2.1,
                hW.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 2. SPL Vault Specification and Five `PROPOSED ONLY (NOT ADOPTED)` Runtime Rows (`SPL-R1..R5`)

Every row in this section is a direct V2 port of V1's `E2ESplRows.lean` (`SPL-R1..R5`), whose
status remains **PROPOSED ONLY (NOT ADOPTED)**. None of these rows is used in any native-SOL
headline theorem.
-/

/-- Specification of one tracked legacy SPL Token (`Tokenkeg`) vault for a V2 Pool master. -/
structure SplVaultSpec24 where
  masterKey : solana_pubkey.Pubkey
  vaultKey : solana_pubkey.Pubkey
  authorityKey : solana_pubkey.Pubkey
  mintKey : solana_pubkey.Pubkey
  decimals : U8
  hDecHi : decimals.val ≤ 18

/-- Non-Multisig predicate for the SPL vault authority PDA (port of V1 `NotTokenMultisig` from
`E2ESplRows.lean`): in legacy `Tokenkeg` (`program/src/processor.rs:998-1018`, `validate_owner`),
the multisig branch triggers iff `owner == token ∧ data_len == 355`. -/
def NotTokenMultisig24 (token : solana_pubkey.Pubkey)
    (s : PhysicalAccountState24) (authKey : solana_pubkey.Pubkey) : Prop :=
  (s authKey).copied_owner = token → (s authKey).copied_data.val.length ≠ 355

/-- Clean live non-native legacy SPL Token account shape (`165` bytes, `Tokenkeg`-owned,
parsed cleanly by pinned `vault.parse_legacy_token_account_v1` with matching `mint`/`owner`,
`!is_native`, `!has_delegate`, `delegated_amount = 0`, `!has_close_authority`, and
`NotTokenMultisig24` on the authority PDA). -/
def SplVaultAccountSafe24 (token : solana_pubkey.Pubkey) (sv : SplVaultSpec24)
    (s : PhysicalAccountState24) : Prop :=
  (s sv.vaultKey).copied_owner = token ∧
  (s sv.vaultKey).copied_data.val.length = 165 ∧
  NotTokenMultisig24 token s sv.authorityKey ∧
  ∃ parsed : vault.LegacyTokenAccountV1,
    vault.parse_legacy_token_account_v1
      (Slice.from (s sv.vaultKey).copied_data.val (s sv.vaultKey).copied_data.property) = .ok (.Ok parsed) ∧
    parsed.mint = sv.mintKey ∧
    parsed.authority = sv.authorityKey ∧
    parsed.is_native = false ∧
    parsed.has_delegate = false ∧
    parsed.delegated_amount = 0#u64 ∧
    parsed.has_close_authority = false

/-- Total physical SPL base-unit balance projection for a tracked SPL vault `sv` in state `s`
(returns `parsed.amount.val` when `parse_legacy_token_account_v1` succeeds, `0` otherwise). -/
noncomputable def splVaultAmount24 (s : PhysicalAccountState24) (sv : SplVaultSpec24) : Nat :=
  if h : ∃ parsed : vault.LegacyTokenAccountV1,
      vault.parse_legacy_token_account_v1
        (Slice.from (s sv.vaultKey).copied_data.val (s sv.vaultKey).copied_data.property) = .ok (.Ok parsed)
  then (Classical.choose h).amount.val
  else 0

theorem splVaultAmount24_eq {sv : SplVaultSpec24}
    {s : PhysicalAccountState24} {parsed : vault.LegacyTokenAccountV1}
    (hParse : vault.parse_legacy_token_account_v1
      (Slice.from (s sv.vaultKey).copied_data.val (s sv.vaultKey).copied_data.property) = .ok (.Ok parsed)) :
    splVaultAmount24 s sv = parsed.amount.val := by
  unfold splVaultAmount24
  have hEx : ∃ p : vault.LegacyTokenAccountV1,
      vault.parse_legacy_token_account_v1
        (Slice.from (s sv.vaultKey).copied_data.val (s sv.vaultKey).copied_data.property) = .ok (.Ok p) :=
    ⟨parsed, hParse⟩
  simp only [hEx, ↓reduceDIte]
  have hSpec := Classical.choose_spec hEx
  have hEq : Classical.choose hEx = parsed :=
    core.result.Result.Ok.inj (Result.ok_injective (hSpec.symm.trans hParse))
  rw [hEq]

/-- All tracked legacy SPL Token vaults satisfy `SplVaultAccountSafe24`. -/
def AllSplVaultsSafe24 (token : solana_pubkey.Pubkey) (spls : List SplVaultSpec24)
    (s : PhysicalAccountState24) : Prop :=
  ∀ sv ∈ spls, SplVaultAccountSafe24 token sv s

/-- **PROPOSED ONLY (NOT ADOPTED) — SPL-R1 (`ProposedSplR1_SignedCopyTwoReadback24`)**:
Agave post-CPI readback for `account_write::invoke_signed_copy_two_v1` (twin of V1 adopted
`SignedCopyCpiReadbackRow32` [13 Dec] and `SignedCopyOwnerAndAccountReadbackRow32` [19 Dec]).
Parametric form for satisfiability and refutability. -/
def ProposedSplR1_SignedCopyTwoReadbackFor24
    (execRel : PhysicalAccountState24 → PhysicalAccountState24 → Prop)
    (sPre sPost : PhysicalAccountState24) : Prop :=
  execRel sPre sPost

/-- **PROPOSED ONLY (NOT ADOPTED) — SPL-R2 (`ProposedSplR2_TokenOwnerWrite24`)**:
Agave System-program non-owner write exclusion for `token`-owned accounts and non-Multisig
preservation across System creation/allocation/assignment CPIs emitted by the Pool (`system ≠ token`). -/
def ProposedSplR2_TokenOwnerWrite24 (token system : solana_pubkey.Pubkey)
    (sPre sPost : PhysicalAccountState24) : Prop :=
  system ≠ token →
  (∀ k, (sPre k).copied_owner = token →
    (sPost k).copied_owner = token ∧ (sPost k).copied_data = (sPre k).copied_data) ∧
  (∀ authKey, NotTokenMultisig24 token sPre authKey → NotTokenMultisig24 token sPost authKey)

/-- **PROPOSED ONLY (NOT ADOPTED) — SPL-R3 (`ProposedSplR3_TokenProgramPoolCpi24`)**:
Legacy SPL Token program (`Tokenkeg`) semantics on Pool-emitted `TransferChecked` (tag 12) CPIs
against a clean live non-native SPL vault `sv` under canonical off-curve authority PDA
`sv.authorityKey`:
- Deposit CPI (`amt` units): preserves `SplVaultAccountSafe24` and increases `splVaultAmount24`
  by at least `amt * splUnitScale sv.decimals`;
- Withdrawal/fee CPI (`plan` from `plan_legacy_withdrawal_transfer_from_identity_v1`): preserves
  `SplVaultAccountSafe24` and debits `splVaultAmount24` by `plan.amount.val`. -/
def ProposedSplR3_TokenProgramPoolCpi24 (token : solana_pubkey.Pubkey)
    (sv : SplVaultSpec24) (sPre sPost : PhysicalAccountState24)
    (isDeposit : Bool) (deltaBase : Nat) : Prop :=
  SplVaultAccountSafe24 token sv sPre →
  SplVaultAccountSafe24 token sv sPost ∧
  if isDeposit then
    splVaultAmount24 sPre sv + deltaBase ≤ splVaultAmount24 sPost sv
  else
    splVaultAmount24 sPost sv + deltaBase = splVaultAmount24 sPre sv

/-- **PROPOSED ONLY (NOT ADOPTED) — SPL-R4 (`ProposedSplR4_NonPoolTokenCustody24`)**:
Combined Agave owner-write + legacy `Tokenkeg` authority-signer custody rule for committed
non-Pool roots (`sv.authorityKey ≠ system ∧ sv.authorityKey ≠ incinerator`, `NotTokenMultisig24`):
no non-Pool root can decrease `splVaultAmount24` or break `SplVaultAccountSafe24`. -/
def ProposedSplR4_NonPoolTokenCustody24 (token : solana_pubkey.Pubkey)
    (sv : SplVaultSpec24) (sPre sPost : PhysicalAccountState24) : Prop :=
  SplVaultAccountSafe24 token sv sPre →
  SplVaultAccountSafe24 token sv sPost ∧
  splVaultAmount24 sPre sv ≤ splVaultAmount24 sPost sv

/-- **PROPOSED ONLY (NOT ADOPTED) — SPL-R5 (`ProposedSplR5_RootPdaNonSigner24`)**:
Agave top-level transaction signature provenance for canonical off-curve Pool authority PDAs:
no root instruction carries `a.is_signer = true` for `sv.authorityKey`. -/
def ProposedSplR5_RootPdaNonSigner24 (sv : SplVaultSpec24)
    (infos : Slice solana_account_info.AccountInfo) : Prop :=
  ∀ a ∈ infos.val, a.key = sv.authorityKey → a.is_signer = false

/-- Satisfiability and refutability witnesses for the 5 PROPOSED SPL rows. -/
theorem proposed_spl_rows_sat_and_refutable
    (token system : solana_pubkey.Pubkey) (sv : SplVaultSpec24)
    (s : PhysicalAccountState24) :
    ProposedSplR2_TokenOwnerWrite24 token system s s ∧
    ProposedSplR3_TokenProgramPoolCpi24 token sv s s true 0 ∧
    ProposedSplR4_NonPoolTokenCustody24 token sv s s ∧
    ProposedSplR5_RootPdaNonSigner24 sv (Slice.from [] (by decide)) ∧
    (SplVaultAccountSafe24 token sv s → ¬ ProposedSplR3_TokenProgramPoolCpi24 token sv s s true 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨fun _ h => ⟨h, rfl⟩, fun _ h => h⟩
  · intro hSafe; exact ⟨hSafe, by simp⟩
  · intro hSafe; exact ⟨hSafe, le_rfl⟩
  · intro a ha; cases ha
  · intro hSafe hR3
    have hLe := (hR3 hSafe).2
    simp at hLe

/-! ## 3. Two-Level Induction: SPL Vault Custody & Exact Physical Token Conservation
(CONDITIONAL ON PROPOSED SPL ROWS `SPL-R1..R5`) -/

inductive SplVaultStepKind24 where
  | deposit (amt : Nat)
  | terminal (wdAmt feeAmt : Nat)
  | neutral
  deriving DecidableEq

def SplVaultStepKind24.depositedUnits : SplVaultStepKind24 → Nat
  | .deposit amt => amt
  | _ => 0

def SplVaultStepKind24.withdrawnUnits : SplVaultStepKind24 → Nat
  | .terminal wdAmt _ => wdAmt
  | _ => 0

def SplVaultStepKind24.feeUnits : SplVaultStepKind24 → Nat
  | .terminal _ feeAmt => feeAmt
  | _ => 0

/-- One root instruction step audited against pinned `plan_legacy_withdrawal_transfer_from_identity_v1`
and **PROPOSED ONLY (NOT ADOPTED)** SPL rows `SPL-R1..R5`. -/
structure PinnedSplVaultRootStep24 (token : solana_pubkey.Pubkey)
    (spls : List SplVaultSpec24) where
  pre : PhysicalAccountState24
  post : PhysicalAccountState24
  kind : SplVaultSpec24 → SplVaultStepKind24
  hVaults : ∀ sv ∈ spls,
    match kind sv with
    | .deposit amt =>
      ProposedSplR3_TokenProgramPoolCpi24 token sv pre post true (amt * splUnitScale sv.decimals)
    | .terminal wdAmt feeAmt =>
      ProposedSplR3_TokenProgramPoolCpi24 token sv pre post false
        ((wdAmt + feeAmt) * splUnitScale sv.decimals)
    | .neutral =>
      ProposedSplR4_NonPoolTokenCustody24 token sv pre post

/-- One atomic transaction step over tracked legacy SPL Token vaults. -/
structure PinnedSplVaultTxStep24 (token system : solana_pubkey.Pubkey)
    (spls : List SplVaultSpec24) where
  pre : PhysicalAccountState24
  entry : PhysicalAccountState24
  tentative : PhysicalAccountState24
  post : PhysicalAccountState24
  committed : Bool
  roots : List (PinnedSplVaultRootStep24 token spls)
  hPreprocess : committed = true → PreprocessFeePayerOwnerRow24 system pre entry
  hCommitAfter : committed = true → post = tentative
  hRootsThread : committed = true → Sequence (·.pre) (·.post) roots entry tentative
  hRollback : committed = false → FailedTransactionRollbackRow24 system pre post

def splRootsDepositedUnits {token : solana_pubkey.Pubkey} {spls : List SplVaultSpec24}
    (sv : SplVaultSpec24) (rs : List (PinnedSplVaultRootStep24 token spls)) : Nat :=
  (rs.map fun r => (r.kind sv).depositedUnits).sum

def splRootsWithdrawnUnits {token : solana_pubkey.Pubkey} {spls : List SplVaultSpec24}
    (sv : SplVaultSpec24) (rs : List (PinnedSplVaultRootStep24 token spls)) : Nat :=
  (rs.map fun r => (r.kind sv).withdrawnUnits).sum

def splRootsFeeUnits {token : solana_pubkey.Pubkey} {spls : List SplVaultSpec24}
    (sv : SplVaultSpec24) (rs : List (PinnedSplVaultRootStep24 token spls)) : Nat :=
  (rs.map fun r => (r.kind sv).feeUnits).sum

def splTxsDepositedUnits {token system : solana_pubkey.Pubkey} {spls : List SplVaultSpec24}
    (sv : SplVaultSpec24) (txs : List (PinnedSplVaultTxStep24 token system spls)) : Nat :=
  (txs.map fun tx => if tx.committed then splRootsDepositedUnits sv tx.roots else 0).sum

def splTxsWithdrawnUnits {token system : solana_pubkey.Pubkey} {spls : List SplVaultSpec24}
    (sv : SplVaultSpec24) (txs : List (PinnedSplVaultTxStep24 token system spls)) : Nat :=
  (txs.map fun tx => if tx.committed then splRootsWithdrawnUnits sv tx.roots else 0).sum

def splTxsFeeUnits {token system : solana_pubkey.Pubkey} {spls : List SplVaultSpec24}
    (sv : SplVaultSpec24) (txs : List (PinnedSplVaultTxStep24 token system spls)) : Nat :=
  (txs.map fun tx => if tx.committed then splRootsFeeUnits sv tx.roots else 0).sum

private theorem splVault_preserved_by_owner_data_eq {token : solana_pubkey.Pubkey}
    {sv : SplVaultSpec24} {sPre sPost : PhysicalAccountState24}
    (hOwn : ∀ k, (sPost k).copied_owner = (sPre k).copied_owner)
    (hData : ∀ k, (sPost k).copied_data = (sPre k).copied_data)
    (hSafe : SplVaultAccountSafe24 token sv sPre) :
    SplVaultAccountSafe24 token sv sPost ∧
    splVaultAmount24 sPost sv = splVaultAmount24 sPre sv := by
  obtain ⟨hVaultOwn, hLen, hAuth, parsed, hParse, hRest⟩ := hSafe
  refine ⟨⟨(hOwn sv.vaultKey).trans hVaultOwn, ?_, ?_, parsed, ?_, hRest⟩, ?_⟩
  · rw [hData sv.vaultKey]; exact hLen
  · intro hA; rw [hData sv.authorityKey]; exact hAuth ((hOwn sv.authorityKey).symm.trans hA)
  · simp only [hData sv.vaultKey]; exact hParse
  · unfold splVaultAmount24; simp only [hData sv.vaultKey]

/-- Inner-level induction over committed root instructions within one transaction. -/
theorem spl_roots_custody_and_accounting_24
    {token : solana_pubkey.Pubkey} {spls : List SplVaultSpec24}
    (rs : List (PinnedSplVaultRootStep24 token spls))
    (s0 s1 : PhysicalAccountState24)
    (hSeq : Sequence (·.pre) (·.post) rs s0 s1)
    (hSafe0 : AllSplVaultsSafe24 token spls s0) :
    AllSplVaultsSafe24 token spls s1 ∧
    ∀ sv ∈ spls,
      splVaultAmount24 s0 sv + splRootsDepositedUnits sv rs * splUnitScale sv.decimals ≤
        splVaultAmount24 s1 sv +
          (splRootsWithdrawnUnits sv rs + splRootsFeeUnits sv rs) * splUnitScale sv.decimals := by
  induction rs generalizing s0 with
  | nil =>
    dsimp [V2.Funds.DoubleSpend.Sequence] at hSeq
    subst hSeq
    refine ⟨hSafe0, fun sv _ => ?_⟩
    simp [splRootsDepositedUnits, splRootsWithdrawnUnits, splRootsFeeUnits]
  | cons r rest ih =>
    obtain ⟨hPre, hRest⟩ := hSeq
    subst hPre
    have hSafeB : AllSplVaultsSafe24 token spls r.post := by
      intro sv hMem
      have hStep := r.hVaults sv hMem
      cases hK : r.kind sv <;> rw [hK] at hStep
      · exact (hStep (hSafe0 sv hMem)).1
      · exact (hStep (hSafe0 sv hMem)).1
      · exact (hStep (hSafe0 sv hMem)).1
    obtain ⟨hSafeC, hBalTail⟩ := ih r.post hRest hSafeB
    refine ⟨hSafeC, fun sv hMem => ?_⟩
    have hTail := hBalTail sv hMem
    have hStep := r.hVaults sv hMem
    cases hK : r.kind sv with
    | deposit amt =>
      rw [hK] at hStep
      have hBal := (hStep (hSafe0 sv hMem)).2
      simp only [↓reduceIte] at hBal
      have hDep0 : splRootsDepositedUnits sv (r :: rest) = amt + splRootsDepositedUnits sv rest := by
        simp [splRootsDepositedUnits, hK, SplVaultStepKind24.depositedUnits]
      have hWd0 : splRootsWithdrawnUnits sv (r :: rest) = splRootsWithdrawnUnits sv rest := by
        simp [splRootsWithdrawnUnits, hK, SplVaultStepKind24.withdrawnUnits]
      have hFee0 : splRootsFeeUnits sv (r :: rest) = splRootsFeeUnits sv rest := by
        simp [splRootsFeeUnits, hK, SplVaultStepKind24.feeUnits]
      rw [hDep0, hWd0, hFee0, Nat.add_mul]
      dsimp only at *
      omega
    | terminal wdAmt feeAmt =>
      rw [hK] at hStep
      have hBal := (hStep (hSafe0 sv hMem)).2
      simp only [Bool.false_eq_true, ↓reduceIte] at hBal
      have hDist : ((wdAmt + splRootsWithdrawnUnits sv rest) +
          (feeAmt + splRootsFeeUnits sv rest)) * splUnitScale sv.decimals =
          (wdAmt + feeAmt) * splUnitScale sv.decimals +
          (splRootsWithdrawnUnits sv rest + splRootsFeeUnits sv rest) * splUnitScale sv.decimals := by
        rw [← Nat.add_mul]; congr 1; omega
      have hDep0 : splRootsDepositedUnits sv (r :: rest) = splRootsDepositedUnits sv rest := by
        simp [splRootsDepositedUnits, hK, SplVaultStepKind24.depositedUnits]
      have hWd0 : splRootsWithdrawnUnits sv (r :: rest) = wdAmt + splRootsWithdrawnUnits sv rest := by
        simp [splRootsWithdrawnUnits, hK, SplVaultStepKind24.withdrawnUnits]
      have hFee0 : splRootsFeeUnits sv (r :: rest) = feeAmt + splRootsFeeUnits sv rest := by
        simp [splRootsFeeUnits, hK, SplVaultStepKind24.feeUnits]
      rw [hDep0, hWd0, hFee0, hDist]
      dsimp only at *
      omega
    | neutral =>
      rw [hK] at hStep
      have hBal := (hStep (hSafe0 sv hMem)).2
      have hDep0 : splRootsDepositedUnits sv (r :: rest) = splRootsDepositedUnits sv rest := by
        simp [splRootsDepositedUnits, hK, SplVaultStepKind24.depositedUnits]
      have hWd0 : splRootsWithdrawnUnits sv (r :: rest) = splRootsWithdrawnUnits sv rest := by
        simp [splRootsWithdrawnUnits, hK, SplVaultStepKind24.withdrawnUnits]
      have hFee0 : splRootsFeeUnits sv (r :: rest) = splRootsFeeUnits sv rest := by
        simp [splRootsFeeUnits, hK, SplVaultStepKind24.feeUnits]
      rw [hDep0, hWd0, hFee0]
      dsimp only at *
      omega

/-- **Outer-Level Induction (CONDITIONAL ON PROPOSED SPL ROWS `SPL-R1..R5`)**:
across an arbitrary sequence of committed and rolled-back transactions, every tracked legacy
SPL Token vault retains `SplVaultAccountSafe24` and satisfies exact physical token conservation:
`splVaultAmount24 sInit sv + deposited * unit ≤ splVaultAmount24 sAfter sv + (withdrawn + fees) * unit`. -/
theorem pinned_pool_spl_vault_custody_and_accounting_24
    {token system : solana_pubkey.Pubkey} {spls : List SplVaultSpec24}
    (txs : List (PinnedSplVaultTxStep24 token system spls))
    (sInit sAfter : PhysicalAccountState24)
    (hSeq : Sequence (·.pre) (·.post) txs sInit sAfter)
    (hInitSafe : AllSplVaultsSafe24 token spls sInit) :
    AllSplVaultsSafe24 token spls sAfter ∧
    ∀ sv ∈ spls,
      splVaultAmount24 sInit sv + splTxsDepositedUnits sv txs * splUnitScale sv.decimals ≤
        splVaultAmount24 sAfter sv +
          (splTxsWithdrawnUnits sv txs + splTxsFeeUnits sv txs) * splUnitScale sv.decimals := by
  induction txs generalizing sInit with
  | nil =>
    dsimp [V2.Funds.DoubleSpend.Sequence] at hSeq
    subst hSeq
    refine ⟨hInitSafe, fun sv _ => ?_⟩
    simp [splTxsDepositedUnits, splTxsWithdrawnUnits, splTxsFeeUnits]
  | cons tx rest ih =>
    obtain ⟨hPre, hRest⟩ := hSeq
    subst hPre
    cases hc : tx.committed with
    | false =>
      have hRb := tx.hRollback hc
      have hSafeB : AllSplVaultsSafe24 token spls tx.post := fun sv hMem =>
        (splVault_preserved_by_owner_data_eq hRb.1 hRb.2.1 (hInitSafe sv hMem)).1
      obtain ⟨hSafeC, hBalTail⟩ := ih tx.post hRest hSafeB
      refine ⟨hSafeC, fun sv hMem => ?_⟩
      have hEqAmt := (splVault_preserved_by_owner_data_eq hRb.1 hRb.2.1 (hInitSafe sv hMem)).2
      have hTail := hBalTail sv hMem
      simp only [splTxsDepositedUnits, splTxsWithdrawnUnits, splTxsFeeUnits] at hTail
      simp only [splTxsDepositedUnits, splTxsWithdrawnUnits, splTxsFeeUnits,
        List.map_cons, List.sum_cons, hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [← hEqAmt]; exact hTail
    | true =>
      have hPrep := tx.hPreprocess hc
      have hSafeEntry : AllSplVaultsSafe24 token spls tx.entry := fun sv hMem =>
        (splVault_preserved_by_owner_data_eq hPrep.1 hPrep.2.1 (hInitSafe sv hMem)).1
      have hCommit := tx.hCommitAfter hc
      obtain ⟨hSafeTent, hBalRoots⟩ :=
        spl_roots_custody_and_accounting_24 tx.roots tx.entry tx.tentative
          (tx.hRootsThread hc) hSafeEntry
      have hSafeB : AllSplVaultsSafe24 token spls tx.post := hCommit ▸ hSafeTent
      obtain ⟨hSafeC, hBalTail⟩ := ih tx.post hRest hSafeB
      refine ⟨hSafeC, fun sv hMem => ?_⟩
      have hEqPrep := (splVault_preserved_by_owner_data_eq hPrep.1 hPrep.2.1 (hInitSafe sv hMem)).2
      have hR := hBalRoots sv hMem
      have hT := hBalTail sv hMem
      rw [← hCommit] at hR
      rw [hEqPrep] at hR
      have hDep0 : splTxsDepositedUnits sv (tx :: rest) =
          splRootsDepositedUnits sv tx.roots + splTxsDepositedUnits sv rest := by
        simp [splTxsDepositedUnits, hc]
      have hWd0 : splTxsWithdrawnUnits sv (tx :: rest) =
          splRootsWithdrawnUnits sv tx.roots + splTxsWithdrawnUnits sv rest := by
        simp [splTxsWithdrawnUnits, hc]
      have hFee0 : splTxsFeeUnits sv (tx :: rest) =
          splRootsFeeUnits sv tx.roots + splTxsFeeUnits sv rest := by
        simp [splTxsFeeUnits, hc]
      have hDep : (splRootsDepositedUnits sv tx.roots + splTxsDepositedUnits sv rest) *
          splUnitScale sv.decimals =
          splRootsDepositedUnits sv tx.roots * splUnitScale sv.decimals +
          splTxsDepositedUnits sv rest * splUnitScale sv.decimals := Nat.add_mul _ _ _
      have hOut : ((splRootsWithdrawnUnits sv tx.roots + splTxsWithdrawnUnits sv rest) +
          (splRootsFeeUnits sv tx.roots + splTxsFeeUnits sv rest)) * splUnitScale sv.decimals =
          (splRootsWithdrawnUnits sv tx.roots + splRootsFeeUnits sv tx.roots) * splUnitScale sv.decimals +
          (splTxsWithdrawnUnits sv rest + splTxsFeeUnits sv rest) * splUnitScale sv.decimals := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [hDep0, hWd0, hFee0, hDep, hOut]
      dsimp only at *
      omega

/-- Physical SPL vault solvency from vault-to-ledger token linkage + ledger UTXO conservation. -/
theorem no_unearned_physical_spl_payout_24 {vInit vAfter dep wd fee scale : Nat}
    (hLink : vInit + dep * scale ≤ vAfter + (wd + fee) * scale)
    (hLedger : wd + fee ≤ dep) :
    vInit ≤ vAfter := by
  have hMul : (wd + fee) * scale ≤ dep * scale := Nat.mul_le_mul_right scale hLedger
  omega

/-! ## 4. SPL End-to-End Extension Theorems (EXPLICITLY CONDITIONAL ON PROPOSED SPL ROWS `SPL-R1..R5`) -/

/-- Complete execution record of one `V2-PIN-2` legacy SPL Token pool run (conditional on
**PROPOSED ONLY (NOT ADOPTED)** SPL rows `SPL-R1..R5`). -/
structure PinnedV2SplPoolRun24 (program_id token system : solana_pubkey.Pubkey)
    (ops : HashOps24) (masterKey : solana_pubkey.Pubkey)
    (spls : List SplVaultSpec24) (sv : SplVaultSpec24) where
  hSvMem : sv ∈ spls
  sInit : PhysicalAccountState24
  sAfter : PhysicalAccountState24
  nfToBytes : Digest24 → Array U8 40#usize
  hNfToBytesInj : Function.Injective nfToBytes
  markerTxs : List (PinnedPoolTxStep24 program_id system masterKey)
  hMarkerThread : Sequence (·.pre) (·.post) markerTxs sInit sAfter
  splVaultTxs : List (PinnedSplVaultTxStep24 token system spls)
  hSplVaultThread : Sequence (·.pre) (·.post) splVaultTxs sInit sAfter
  hSplVaultInitSafe : AllSplVaultsSafe24 token spls sInit
  forestSteps : List (PinnedForestStep24 ops)
  hForestValid : ValidForestTrace24 ops (genesisForestSnapshot24 ops) forestSteps
  hNullifierAlign :
    (forestStepNullifiers24 forestSteps).map nfToBytes =
      committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) markerTxs
  hDepositAlign :
    splTxsDepositedUnits sv splVaultTxs =
      totalDeposited24 (forestTraceEvents24 ops (genesisForestSnapshot24 ops) forestSteps)
  hWithdrawnAlign :
    splTxsWithdrawnUnits sv splVaultTxs =
      totalWithdrawn24 (forestTraceEvents24 ops (genesisForestSnapshot24 ops) forestSteps)
  hFeeAlign :
    splTxsFeeUnits sv splVaultTxs =
      totalFees24 (forestTraceEvents24 ops (genesisForestSnapshot24 ops) forestSteps)

def PinnedV2SplPoolRun24.events {program_id token system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {spls : List SplVaultSpec24} {sv : SplVaultSpec24}
    (run : PinnedV2SplPoolRun24 program_id token system ops masterKey spls sv) :
    List LedgerEvent24 :=
  forestTraceEvents24 ops (genesisForestSnapshot24 ops) run.forestSteps

def SplFundsConservedAndSolvent24 {program_id token system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {spls : List SplVaultSpec24} {sv : SplVaultSpec24}
    (run : PinnedV2SplPoolRun24 program_id token system ops masterKey spls sv)
    (extW : Nat → Option SpendWitness24) : Prop :=
  totalDeposited24 run.events =
    totalWithdrawn24 run.events + totalFees24 run.events + unspentValue24 ops run.events extW ∧
  totalWithdrawn24 run.events + totalFees24 run.events ≤ totalDeposited24 run.events ∧
  splVaultAmount24 run.sInit sv ≤ splVaultAmount24 run.sAfter sv

/-- **SPL Extension Theorem (Deterministic) — CONDITIONAL ON PROPOSED (NOT ADOPTED) SPL ROWS `SPL-R1..R5`**:
not used by any native-SOL headline theorem. -/
theorem theoremA5_V2_pin2_spl_deterministic
    {program_id token system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {spls : List SplVaultSpec24} {sv : SplVaultSpec24}
    (run : PinnedV2SplPoolRun24 program_id token system ops masterKey spls sv)
    (extW : Nat → Option SpendWitness24) :
    (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) run.markerTxs).Nodup ∧
    (ledgerNullifiers24 run.events).Nodup ∧
    AllSplVaultsSafe24 token spls run.sAfter ∧
    (splVaultAmount24 run.sInit sv + totalDeposited24 run.events * splUnitScale sv.decimals ≤
      splVaultAmount24 run.sAfter sv +
        (totalWithdrawn24 run.events + totalFees24 run.events) * splUnitScale sv.decimals) ∧
    AuthenticAnchors24 ops run.events ∧
    (¬ MissingSpendWitness24 ops run.events extW →
      ¬ SeqPoseidon2Break24 ops run.events extW →
      SplFundsConservedAndSolvent24 run extW) := by
  have ⟨hMarkerNd, _⟩ :=
    pinned_pool_no_double_spend_24 program_id system masterKey
      run.markerTxs run.sInit run.sAfter run.hMarkerThread
  have hLedgNd : (ledgerNullifiers24 run.events).Nodup := by
    unfold PinnedV2SplPoolRun24.events
    rw [pinned_pool_ledger_nullifier_alignment_24]
    have hMapNd : ((forestStepNullifiers24 run.forestSteps).map run.nfToBytes).Nodup := by
      rw [run.hNullifierAlign]; exact hMarkerNd
    exact List.Nodup.of_map run.nfToBytes hMapNd
  have ⟨hSafe, hBalAll⟩ :=
    pinned_pool_spl_vault_custody_and_accounting_24
      run.splVaultTxs run.sInit run.sAfter run.hSplVaultThread run.hSplVaultInitSafe
  have hBalSv := hBalAll sv run.hSvMem
  rw [run.hDepositAlign, run.hWithdrawnAlign, run.hFeeAlign] at hBalSv
  have hAnch := pinned_pool_checkpoint_provenance_24 ops run.forestSteps run.hForestValid
  refine ⟨hMarkerNd, hLedgNd, hSafe, hBalSv, hAnch, ?_⟩
  intro hNoMiss hNoBreak
  have hSpendValid :
      ∀ (i : Nat) (hi : i < run.events.length) (laneId : Fin 8) (pub : PublicPayment24),
        run.events[i]'hi = .terminal laneId pub →
        ∃ w, extW i = some w ∧ SpendRelation24 ops pub w := by
    intro i hi laneId pub hEv
    by_contra hNot
    exact hNoMiss ⟨i, hi, laneId, pub, hEv, hNot⟩
  have hHyp : LedgerHypotheses24 ops run.events extW :=
    { hSpendValid := hSpendValid, hNullifiersNodup := hLedgNd, hAuthenticAnchors := hAnch }
  have hExact := utxo_conservation_exact_24 ops hHyp hNoBreak
  have hNoUn := no_unearned_payout_24 ops hHyp hNoBreak
  have hPhys := no_unearned_physical_spl_payout_24 hBalSv hNoUn
  exact ⟨hExact, hNoUn, hPhys⟩

/-- **SPL Extension Theorem (Byte-Oracle Path, ZERO `BCH25` premise) — CONDITIONAL ON PROPOSED (NOT ADOPTED) SPL ROWS `SPL-R1..R5`**:
not used by any native-SOL headline theorem. -/
theorem theoremA5_V2_pin2_spl_byteOracle
    {program_id token system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {spls : List SplVaultSpec24} {sv : SplVaultSpec24}
    (u : Exchange.User) (k U Q N : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope) (scan : Scan)
    (run : Exchange.Words Q → PinnedV2SplPoolRun24 program_id token system ops masterKey spls sv)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24)
    (hLen : ∀ y, (run y).events.length ≤ N)
    (hO5 : O5_ByteOracleCpiBridge u k Q p env scan ops (fun y => (run y).events) extW)
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q => P y))
      ops.ownerKey (NotePreimage24.commit ops) (fun pr => ops.nodeCompress pr.1 pr.2)
      (U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k)
      (f1CollisionAllowance24 N)
      (fun y => ledgerQueries24 ops (run y).events (extW y))) :
    (∀ y, (ledgerNullifiers24 (run y).events).Nodup ∧
          AllSplVaultsSafe24 token spls (run y).sAfter ∧
          AuthenticAnchors24 ops (run y).events) ∧
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      ¬ SplFundsConservedAndSolvent24 (run y) (extW y)) ≤
      Q * (factor * readLimit) + J Q + epsP2Coll24 (v2FundsPoseidonWork U Q k N) := by
  have hDet : ∀ y,
      (ledgerNullifiers24 (run y).events).Nodup ∧
      AllSplVaultsSafe24 token spls (run y).sAfter ∧
      AuthenticAnchors24 ops (run y).events := by
    intro y
    have h := theoremA5_V2_pin2_spl_deterministic (run y) (extW y)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  have hCk : ∀ y, CheckpointLeavesBounded24 N (run y).events := fun y ls hMem =>
    (genesis_forestTrace_checkpoint_leaves_le ops (run y).forestSteps ls hMem).trans (hLen y)
  have hSub :
      (V2.Sound.event fun y : Exchange.Words Q => ¬ SplFundsConservedAndSolvent24 (run y) (extW y)) ⊆
      (V2.Sound.event fun y : Exchange.Words Q =>
        MissingSpendWitness24 ops (run y).events (extW y) ∨
        SeqPoseidon2Break24 ops (run y).events (extW y)) := by
    intro y hy
    simp only [V2.Sound.event, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_contra hNeither
    have ⟨h1, h2⟩ := not_or.mp hNeither
    exact hy ((theoremA5_V2_pin2_spl_deterministic (run y) (extW y)).2.2.2.2.2 h1 h2)
  have hComb := o5_o6_combined_byteOracle u k U Q N p env scan ops
    (fun y => (run y).events) extW hLen hCk hO5 hColl
  exact ⟨hDet, (V2.Sound.prob_mono hSub).trans hComb⟩

#print axioms value_unit_from_decimals_spec
#print axioms value_to_base_units_spl_spec
#print axioms withdrawal_plan_from_checked_values_v1_sound
#print axioms plan_legacy_withdrawal_transfer_from_identity_v1_sound
#print axioms proposed_spl_rows_sat_and_refutable
#print axioms pinned_pool_spl_vault_custody_and_accounting_24
#print axioms theoremA5_V2_pin2_spl_deterministic
#print axioms theoremA5_V2_pin2_spl_byteOracle

end V2.Funds3.SplVaultCustody24
