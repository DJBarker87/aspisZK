import contracts.NativeSolRuntimeBoundaryV2

/-! Native-SOL vault invariant and arithmetic preservation lemmas against the
NEW Pool emission (`pool-native-sol-20261202`).

For a native-SOL Pool, SOL is held directly as lamports in a 0-byte Pool-owned PDA.
Let `rentMin = rent.minimum_balance(0)` and `outstandingNotes` be the total unspent
note value in note units (each unit = `10^6` lamports for `NATIVE_SOL_DECIMALS = 9`).
The vault invariant is:
  `NativeVaultSolvency pool rentMin outstandingNotes a`:
    `a.copied_owner = pool ∧ a.copied_data.deref.val = [] ∧`
    `rentMin + outstandingNotes * 1000000 ≤ a.copied_lamports.val`.

Outside lamport transfers to a Pool-owned PDA can only add lamports (under
`SolanaRuntime.nativeVaultOutsideRuleV2`), preserving the invariant without any
`SyncNative` / rent-reserve failure mode. The non-zero lamport precondition of
`nativeVaultOutsideRuleV2` is derived directly from `NativeVaultSolvency` and `0 < rentMin`. -/
set_option autoImplicit false
noncomputable section

namespace AspisRefine.NativeSol
open Aeneas Aeneas.Std AspisX2

/-- Note unit for native SOL (`NATIVE_SOL_DECIMALS = 9` -> `10^(9-3) = 10^6` lamports). -/
def NATIVE_SOL_UNIT : Nat := 1000000

/-- Structural invariant of the native-SOL vault PDA: Pool-owned and 0 data bytes. -/
def NativeVaultShape (pool : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1) : Prop :=
  a.copied_owner = pool ∧ a.copied_data.deref.val = []

/-- Native-SOL vault solvency invariant:
vault is Pool-owned with 0 data bytes, and `vault_lamports ≥ rent_min + outstanding_note_value`. -/
def NativeVaultSolvency (pool : solana_pubkey.Pubkey) (rentMin outstandingNotes : Nat)
    (a : account_write.AccountCopyV1) : Prop :=
  NativeVaultShape pool a ∧
  rentMin + outstandingNotes * NATIVE_SOL_UNIT ≤ a.copied_lamports.val

/-- Named SDK equality contract for `Pubkey::ne` (matching the existing fund lane's `Fixed10`). -/
def PubkeyNeContract : Prop :=
  ∀ x y : solana_pubkey.Pubkey,
    core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x y = .ok false → x = y

/-- Named SDK contract for `Vec::is_empty` on `AccountCopyV1.copied_data`. -/
def VecIsEmptyContract : Prop :=
  ∀ v : alloc.vec.Vec U8, alloc.vec.Vec.is_empty v = .ok true → v.deref.val = []

/-! ### Generic Aeneas `Result` inversion helpers -/

theorem bind_ok_inv {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [bind_ok] using h⟩
  | div => simp at h
  | vis e k => have he := congrArg Result.match h; simp [bind_vis] at he

theorem ok_inj {α : Type} {x y : α} (h : (Result.ok x : Result α) = Result.ok y) : x = y :=
  Result.ok_injective h

theorem u64_from_u32_val (amount : U32) :
    (core.convert.num.FromU64U32.from amount).val = amount.val := by
  change (BitVec.setWidth 64 amount.bv).toNat = amount.val
  rw [BitVec.toNat_setWidth]
  simp only [UScalar.bv_toNat]
  apply Nat.mod_eq_of_lt
  have hb := amount.hSize
  simp only [UScalar.size, UScalarTy.numBits] at hb
  omega

theorem u64_checked_sub_spec_val (a b r : U64) (h : U64.checked_sub a b = some r) :
    r.val + b.val = a.val ∧ b.val ≤ a.val := by
  have hs := U64.checked_sub_bv_spec a b
  rw [h] at hs
  omega

theorem u64_checked_add_spec_val (a b r : U64) (h : U64.checked_add a b = some r) :
    r.val = a.val + b.val ∧ a.val + b.val < 2 ^ 64 := by
  have hs := U64.checked_add_bv_spec a b
  rw [h] at hs
  have hlt := r.hSize
  simp only [UScalar.size, UScalarTy.numBits] at hlt
  omega

/-! ### Emitted unit table for `NATIVE_SOL_DECIMALS = 9` -/

theorem value_unit_native_sol :
    vault.value_unit_from_decimals vault.NATIVE_SOL_DECIMALS = .ok (.Ok 1000000#u64) := by
  unfold vault.NATIVE_SOL_DECIMALS vault.value_unit_from_decimals
  rfl

theorem u64_1000000_val : (1000000#u64).val = NATIVE_SOL_UNIT := by
  decide

theorem value_to_base_units_spec (v : U32) (d : U8) (unit b : U64)
    (hu : vault.value_unit_from_decimals d = .ok (.Ok unit))
    (h : vault.value_to_base_units_v1 v d = .ok (.Ok b)) :
    b.val = v.val * unit.val := by
  unfold vault.value_to_base_units_v1 at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  have hr' : r = .Ok unit := ok_inj (hr.symm.trans hu)
  subst hr'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.lift] at h
  cases hm : U64.checked_mul (core.convert.num.FromU64U32.from v) unit with
  | none =>
    simp only [hm] at h
    obtain ⟨pe, _, hErr⟩ := bind_ok_inv _ _ _ h
    cases ok_inj hErr
  | some base =>
    simp only [hm] at h
    have hb := core.result.Result.Ok.inj (ok_inj h)
    subst hb
    have mulSpec := U64.checked_mul_bv_spec (core.convert.num.FromU64U32.from v) unit
    rw [hm] at mulSpec
    rw [u64_from_u32_val] at mulSpec
    exact mulSpec.2.1

theorem value_to_base_units_native_sol (v : U32) (b : U64)
    (h : vault.value_to_base_units_v1 v vault.NATIVE_SOL_DECIMALS = .ok (.Ok b)) :
    b.val = v.val * NATIVE_SOL_UNIT := by
  rw [value_to_base_units_spec v vault.NATIVE_SOL_DECIMALS 1000000#u64 b value_unit_native_sol h,
    u64_1000000_val]

/-! ### Vault invariant preservation lemmas -/

theorem native_vault_init_solvent (pool : solana_pubkey.Pubkey) (rentMin : Nat)
    (a : account_write.AccountCopyV1)
    (hShape : NativeVaultShape pool a) (hRent : rentMin ≤ a.copied_lamports.val) :
    NativeVaultSolvency pool rentMin 0 a := by
  refine ⟨hShape, ?_⟩
  simp only [Nat.zero_mul, Nat.add_zero]
  exact hRent

theorem native_vault_outside_donation_solvent
    (pool vault : solana_pubkey.Pubkey) (rentMin outstanding : Nat)
    (noPoolCall : Prop)
    (before after : NativePhysicalState)
    (hRentPos : 0 < rentMin)
    (hNoPool : noPoolCall)
    (hRule : AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2 pool vault true noPoolCall before after)
    (hInv : NativeVaultSolvency pool rentMin outstanding (before vault)) :
    NativeVaultSolvency pool rentMin outstanding (after vault) := by
  obtain ⟨⟨hOwn, hData⟩, hBal⟩ := hInv
  have hPos : 0 < (before vault).copied_lamports.val := by omega
  obtain ⟨hOwn', hData', hLe⟩ := hRule rfl hNoPool hOwn hData hPos
  exact ⟨⟨hOwn', hData'⟩, Nat.le_trans hBal hLe⟩

theorem native_vault_deposit_solvent
    (pool : solana_pubkey.Pubkey) (rentMin outstanding amount : Nat)
    (before after : account_write.AccountCopyV1)
    (hInv : NativeVaultSolvency pool rentMin outstanding before)
    (hShapeAfter : NativeVaultShape pool after)
    (hCredit : after.copied_lamports.val = before.copied_lamports.val + amount * NATIVE_SOL_UNIT) :
    NativeVaultSolvency pool rentMin (outstanding + amount) after := by
  refine ⟨hShapeAfter, ?_⟩
  have hBal := hInv.2
  rw [hCredit, Nat.add_mul]
  omega

theorem native_vault_withdraw_solvent
    (pool : solana_pubkey.Pubkey) (rentMin outstanding amount : Nat)
    (before after : account_write.AccountCopyV1)
    (hInv : NativeVaultSolvency pool rentMin outstanding before)
    (hShapeAfter : NativeVaultShape pool after)
    (hLeOut : amount ≤ outstanding)
    (hDebit : after.copied_lamports.val + amount * NATIVE_SOL_UNIT = before.copied_lamports.val) :
    NativeVaultSolvency pool rentMin (outstanding - amount) after := by
  refine ⟨hShapeAfter, ?_⟩
  have hBal := hInv.2
  have hSub : (outstanding - amount) * NATIVE_SOL_UNIT + amount * NATIVE_SOL_UNIT =
      outstanding * NATIVE_SOL_UNIT := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hLeOut]
  omega

theorem native_vault_withdraw_fee_solvent
    (pool : solana_pubkey.Pubkey) (rentMin outstanding wAmount fAmount : Nat)
    (before after : account_write.AccountCopyV1)
    (hInv : NativeVaultSolvency pool rentMin outstanding before)
    (hShapeAfter : NativeVaultShape pool after)
    (hLeOut : wAmount + fAmount ≤ outstanding)
    (hDebit : after.copied_lamports.val + (wAmount + fAmount) * NATIVE_SOL_UNIT =
      before.copied_lamports.val) :
    NativeVaultSolvency pool rentMin (outstanding - (wAmount + fAmount)) after :=
  native_vault_withdraw_solvent pool rentMin outstanding (wAmount + fAmount) before after
    hInv hShapeAfter hLeOut hDebit

#print axioms value_unit_native_sol
#print axioms value_to_base_units_native_sol
#print axioms native_vault_init_solvent
#print axioms native_vault_outside_donation_solvent
#print axioms native_vault_deposit_solvent
#print axioms native_vault_withdraw_solvent
#print axioms native_vault_withdraw_fee_solvent
end AspisRefine.NativeSol
