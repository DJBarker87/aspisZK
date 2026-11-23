import AspisTokenWitness51
import AspisWitness45

/-! Round 51, part 3c. Freeze, thaw and a transfer into the vault, each in the class `token` of `TxClass51`.

`freeze_class51`: the root is `toggleIx51 token 10 key mint auth` (FreezeAccount) on a vault image that is a non-native
Initialized legacy image (`NonNative3`), from `s` to `stateIn45 s key (withState51 (s key) 2)`: the vault's state byte becomes 2,
every other account is unchanged. `thaw_class51`: the root is `toggleIx51 token 11 ...` (ThawAccount) on a frozen non-native image
(`FrozenNonNative50`), to `withState51 (s key) 1`. `transfer_in_class51`: the root is the TransferChecked-shaped transfer of 1 unit
from `src` to the vault (`transferOne2`), on a non-native Initialized vault image, to `newImg45 (s key) x` with
`x.val = amount + 1`; the source `src` is another account that is not a non-native Initialized image and not frozen, so its own
balance change is not modelled (as in round 45).

Each is `token_one_class51` with its per-call facts proved: the decoded operation, the amount effect, the three rows' instances at
the one admitted call, the packed custody alternative. All of this is for the vault image `s key` of the transaction's own
before-state; `initial` enters through `Initial11` and the equality of custody configuration bytes `custodyConfigurationBytes (s key)
= custodyConfigurationBytes initial` (which `Inv44` carries along a sequence). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix48 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

theorem amount_of_len51 (img : account_write.AccountCopyV1) (len : img.copied_data.deref.val.length = 165) :
    vaultAmount1 img = some (littleEndian1 ((img.copied_data.deref.val.drop 64).take 8)) := by
  simp [vaultAmount1, len]

theorem rawEffect_refl51 (k : solana_pubkey.Pubkey) (img : account_write.AccountCopyV1)
    (len : img.copied_data.deref.val.length = 165) : RawEffect3 AmountOp3.unchanged k img img :=
  rawEffect_unchanged51 k img img _ (amount_of_len51 img len) (amount_of_len51 img len) rfl

theorem nonNative_not_frozen51 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1)
    (nn : NonNative3 token a) : ¬ FrozenAccount48 token a := by
  intro h
  have h1 := nn.2.2.1
  have h2 := h.2.2
  rw [List.head?_drop] at h2
  rw [h1] at h2
  simp at h2

theorem frozen_not_nonNative51 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1)
    (fz : FrozenNonNative50 token a) : ¬ NonNative3 token a := by
  intro nn
  exact nonNative_not_frozen51 token a nn ⟨fz.1, fz.2.1, fz.2.2.1⟩

theorem refl_cust51 (initial : account_write.AccountCopyV1) (width : initial.copied_data.deref.val.length = 165)
    (x : account_write.AccountCopyV1) (live : Live11 x)
    (cfg : custodyConfigurationBytes x = custodyConfigurationBytes initial) :
    PackedEffect11 x x ∧ Live11 x :=
  ⟨packed_refl44 _ (config_length44 x initial cfg width), live⟩

/-- Freeze. -/
theorem freeze_class51 (pool token system pda mint key auth : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s : PhysicalAccountState)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : token ≠ pool) (canonical : Canonical11 pool pda) (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (pdaOrdinary : OrdinaryAuthority16 token pda s)
    (nn : NonNative3 token (s key)) :
    TxClass51 pool token key initial
      (oneTx51 (toggleIx51 token 10#u8 key mint auth) s
        (stateIn45 s key (withState51 (s key) 2#u8 nn.2.1)))
      [scopedReceipts16 token []
        (oneRoot51 (toggleIx51 token 10#u8 key mint auth) s (stateIn45 s key (withState51 (s key) 2#u8 nn.2.1)))] := by
  have hb := nn.2.1
  refine token_one_class51 pool token system pda mint key initial (toggleIx51 token 10#u8 key mint auth) s _
    systemId systemDifferent notPool canonical init width rfl pdaOrdinary AmountOp3.unchanged
    (fun anc => decode_freeze51 token key mint auth anc) ?_ (fun k _ => by simp [movement3])
    (fun sd d n h => nomatch h) (fun sd n h => nomatch h) ?_ ?_ ?_
  · intro k nnk
    by_cases hk : k = key
    · subst hk
      rw [stateIn_key45]
      exact rawEffect_unchanged51 k _ _ _ (amount_of_len51 _ hb)
        (by rw [withState_amount51]; exact amount_of_len51 _ hb) (withState_amountBytes51 _ _ hb)
    · rw [stateIn_other45 _ _ _ _ hk]
      exact rawEffect_refl51 k _ nnk.2.1
  · intro tag k htag hmeta htog
    rw [head_toggle51] at htag
    rw [metaKey_toggle51] at hmeta
    injection htag with htag
    injection hmeta with hmeta
    subst htag hmeta
    rw [stateIn_key45]
    exact ⟨rfl, rfl, by simpa using withState_set51 (s key) 2#u8 hb⟩
  · intro k fz
    by_cases hk : k = key
    · subst hk
      exact absurd nn (frozen_not_nonNative51 token _ fz)
    · right; right
      rw [stateIn_other45 _ _ _ _ hk]
      exact ⟨rfl, rfl⟩
  · intro k live cfg
    by_cases hk : k = key
    · subst hk
      rw [stateIn_key45]
      exact ⟨withState_packed51 _ _ hb, withState_live51 _ _ hb (Or.inr rfl)⟩
    · rw [stateIn_other45 _ _ _ _ hk]
      exact refl_cust51 initial width _ live cfg

/-- Thaw. -/
theorem thaw_class51 (pool token system pda mint key auth : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s : PhysicalAccountState)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : token ≠ pool) (canonical : Canonical11 pool pda) (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (pdaOrdinary : OrdinaryAuthority16 token pda s)
    (fz : FrozenNonNative50 token (s key)) :
    TxClass51 pool token key initial
      (oneTx51 (toggleIx51 token 11#u8 key mint auth) s
        (stateIn45 s key (withState51 (s key) 1#u8 fz.2.1)))
      [scopedReceipts16 token []
        (oneRoot51 (toggleIx51 token 11#u8 key mint auth) s (stateIn45 s key (withState51 (s key) 1#u8 fz.2.1)))] := by
  have hb := fz.2.1
  refine token_one_class51 pool token system pda mint key initial (toggleIx51 token 11#u8 key mint auth) s _
    systemId systemDifferent notPool canonical init width rfl pdaOrdinary AmountOp3.unchanged
    (fun anc => decode_thaw51 token key mint auth anc) ?_ (fun k _ => by simp [movement3])
    (fun sd d n h => nomatch h) (fun sd n h => nomatch h) ?_ ?_ ?_
  · intro k nnk
    by_cases hk : k = key
    · subst hk
      exact absurd nnk (frozen_not_nonNative51 token _ fz)
    · rw [stateIn_other45 _ _ _ _ hk]
      exact rawEffect_refl51 k _ nnk.2.1
  · intro tag k htag hmeta htog
    rw [head_toggle51] at htag
    rw [metaKey_toggle51] at hmeta
    injection htag with htag
    injection hmeta with hmeta
    subst htag hmeta
    rw [stateIn_key45]
    exact ⟨rfl, rfl, by simpa using withState_set51 (s key) 1#u8 hb⟩
  · intro k fzk
    by_cases hk : k = key
    · subst hk
      left
      exact ⟨head_toggle51 _ _ _ _ _, metaKey_toggle51 _ _ _ _ _⟩
    · right; right
      rw [stateIn_other45 _ _ _ _ hk]
      exact ⟨rfl, rfl⟩
  · intro k live cfg
    by_cases hk : k = key
    · subst hk
      rw [stateIn_key45]
      exact ⟨withState_packed51 _ _ hb, withState_live51 _ _ hb (Or.inl rfl)⟩
    · rw [stateIn_other45 _ _ _ _ hk]
      exact refl_cust51 initial width _ live cfg

/-- A transfer of one unit into the vault. -/
theorem transfer_in_class51 (pool token system pda mint key src imint auth : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s : PhysicalAccountState) (x : U64)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : token ≠ pool) (canonical : Canonical11 pool pda) (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (pdaOrdinary : OrdinaryAuthority16 token pda s)
    (nn : NonNative3 token (s key)) (srcNe : src ≠ key) (srcNotNN : ¬ NonNative3 token (s src))
    (srcNotFrozen : ¬ FrozenAccount48 token (s src))
    (hx : x.val = littleEndian1 (((s key).copied_data.deref.val.drop 64).take 8) + 1) :
    TxClass51 pool token key initial
      (oneTx51 (transferOne2 token src imint key auth) s
        (stateIn45 s key (newImg45 (s key) x nn.2.1)))
      [scopedReceipts16 token []
        (oneRoot51 (transferOne2 token src imint key auth) s (stateIn45 s key (newImg45 (s key) x nn.2.1)))] := by
  have hb := nn.2.1
  have amtOld := amount_of_len51 (s key) hb
  have amtNew : vaultAmount1 (newImg45 (s key) x hb) = some x.val := by
    unfold newImg45
    rw [replace_amount45]
    rw [AspisRefine.BorrowFix24.amount_wire24]
  refine token_one_class51 pool token system pda mint key initial (transferOne2 token src imint key auth) s _
    systemId systemDifferent notPool canonical init width rfl pdaOrdinary (AmountOp3.transfer src key 1)
    (fun anc => decode_in45 token src imint key auth anc) ?_ ?_ ?_ (fun sd n h => nomatch h) ?_ ?_ ?_
  · intro k nnk
    by_cases hk : k = key
    · subst hk
      rw [stateIn_key45]
      refine ⟨_, amtOld, amount_lt44 _ _ amtOld, _, amtNew, amount_lt44 _ _ amtNew, ?_, fun h => ?_⟩
      · simp [movement3, srcNe, hx]
      · simp [movement3, srcNe] at h
    · rw [stateIn_other45 _ _ _ _ hk]
      by_cases hs : k = src
      · subst hs
        exact absurd nnk srcNotNN
      · have hA := amount_of_len51 (s k) nnk.2.1
        refine ⟨_, hA, amount_lt44 _ _ hA, _, hA, amount_lt44 _ _ hA, ?_, fun _ => rfl⟩
        simp [movement3, srcNe, Ne.symm hs, Ne.symm hk]
  · intro k nnk
    by_cases hs : k = src
    · subst hs
      exact absurd nnk srcNotNN
    · simp [movement3, srcNe, Ne.symm hs]
  · intro sd d n h
    injection h with h1 h2 h3
    subst h1 h2
    exact ⟨srcNotFrozen, nonNative_not_frozen51 token _ nn⟩
  · intro tag k htag hmeta htog
    simp [transferOne2, Array.to_slice, Array.make] at htag
    subst htag
    rcases htog with h | h <;> simp at h
  · intro k fzk
    by_cases hk : k = key
    · subst hk
      exact absurd nn (frozen_not_nonNative51 token _ fzk)
    · right; right
      rw [stateIn_other45 _ _ _ _ hk]
      exact ⟨rfl, rfl⟩
  · intro k live cfg
    by_cases hk : k = key
    · subst hk
      rw [stateIn_key45]
      exact ⟨replace_packed45 _ _ hb (to_le_len45 x), replace_live45 _ _ hb (to_le_len45 x) live⟩
    · rw [stateIn_other45 _ _ _ _ hk]
      exact refl_cust51 initial width _ live cfg

#print axioms freeze_class51
#print axioms thaw_class51
#print axioms transfer_in_class51
end AspisRefine.BorrowFix51
end
