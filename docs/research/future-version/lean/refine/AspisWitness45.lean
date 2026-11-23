import AspisWitnessLemmas45

/-! Round 45, part 6b. A third-party SPL transfer INTO the vault (amount 1 > 0), as a class `token`
(`TxClass45.token`) transaction, threaded after a failed fee-paying transaction.

`inTx45 token src imint key auth s s'` is a committed one-root transaction whose root is the Token program
call `transferOne2 token src imint key auth` (TransferChecked-shaped transfer of 1 unit from `src` to the
vault `key`, authority `auth`, no PDA signer), from the state `s` to `s' = stateIn45 s key newImg`, where
`newImg = withAmount45 initial (to_le_bytes x)` is the initial vault image with its amount incremented by
one (`x.val = amount + 1`). No Pool instruction occurs. `token_in_class45` proves every premise of the
class from named domain facts about the vault image and the source account only:

* `Initial11`, `Canonical11`, 165-byte width, `s key = initial`, `NonNative3 token initial`,
  `OrdinaryAuthority16 token pda s` (the Pool PDA is not a Token multisig),
* the source is another account (`src ≠ key`) that is NOT a non-native Initialized Token image
  (`¬ NonNative3 token (s src)`, e.g. a wrapped-SOL account). The source's own balance change is therefore
  not modelled: the transaction is a premise witness of the class, not a model of the Token program.

`history_in_witness45` threads a failed transaction (class `failed`) and this transfer through
`Transactions13` as one tuple and applies `sequence_solvency45`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

theorem to_le_len45 (x : U64) : (core.num.U64.to_le_bytes x).val.length = 8 := by
  simpa using (core.num.U64.to_le_bytes x).length_eq

/-- The initial vault image with the eight amount bytes of `x`. -/
def newImg45 (initial : account_write.AccountCopyV1) (x : U64)
    (width : initial.copied_data.deref.val.length = 165) : account_write.AccountCopyV1 :=
  withAmount45 initial (core.num.U64.to_le_bytes x).val width (to_le_len45 x)

def stateIn45 (s : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (img : account_write.AccountCopyV1) : PhysicalAccountState :=
  fun k => if k = key then img else s k

def inRoot45 (token src imint key auth : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) : Execution21 :=
  .call (transferOne2 token src imint key auth) emptyInfos6 [] s s' true (.atom s s')

def inTx45 (token src imint key auth : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) :
    ObservedTransaction13 :=
  (⟨[inRoot45 token src imint key auth s s'], s, s, s', s, true⟩,
    [(inRoot45 token src imint key auth s s', [])])

def execIn45 (token src imint key auth : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) : Exec6 :=
  fun ix st => if ix = transferOne2 token src imint key auth ∧ st = s then some s' else none

theorem decode_in45 (token src imint key auth : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) :
    instructionOp3 (transferOne2 token src imint key auth, anc) = some (AmountOp3.transfer src key 1) := by
  simp [instructionOp3, decodedFlow1, transferOne2, metaKey1, Array.to_slice, Array.make,
    alloc.vec.Vec.val, littleEndian1]

theorem stateIn_key45 (s : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (img : account_write.AccountCopyV1) : stateIn45 s key img key = img := by
  simp [stateIn45]

theorem stateIn_other45 (s : PhysicalAccountState) (key k : solana_pubkey.Pubkey)
    (img : account_write.AccountCopyV1) (h : k ≠ key) : stateIn45 s key img k = s k := by
  simp [stateIn45, h]

theorem token_in_class45 (pool token system pda mint key src imint auth : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s : PhysicalAccountState) (x : U64)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : token ≠ pool) (canonical : Canonical11 pool pda) (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (atKey : s key = initial)
    (nonNative : NonNative3 token initial) (pdaOrdinary : OrdinaryAuthority16 token pda s)
    (srcNe : src ≠ key) (srcNotNN : ¬ NonNative3 token (s src))
    (hx : x.val = littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8) + 1) :
    TxClass45 pool token key initial
      (inTx45 token src imint key auth s (stateIn45 s key (newImg45 initial x width)))
      [scopedReceipts16 token [] (inRoot45 token src imint key auth s (stateIn45 s key (newImg45 initial x width)))] := by
  have postEq : (inRoot45 token src imint key auth s (stateIn45 s key (newImg45 initial x width))).post =
      stateIn45 s key (newImg45 initial x width) := by
    simp [inRoot45, Execution21.post]
  have amtOld : vaultAmount1 initial = some (littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8)) := by
    simp [vaultAmount1, width]
  have amtNew : vaultAmount1 (newImg45 initial x width) = some (x.val) := by
    unfold newImg45
    rw [replace_amount45]
    rw [AspisRefine.BorrowFix24.amount_wire24]
  refine TxClass45.token system pda canonical ⟨mint, init⟩ rfl rfl
    (Thread21.cons _ [] _ _ rfl (by rw [postEq]; exact Thread21.nil _)) rfl
    ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent ?_ ?_ ?_ (fun _ _ => True)
    (execIn45 token src imint key auth s (stateIn45 s key (newImg45 initial x width))) ?_ ?_ ?_ ?_
  · intro e he
    simp [inTx45] at he
    subst he
    exact ⟨rfl, trivial⟩
  · intro r hr
    simp [inTx45] at hr
    subst hr
    exact ⟨transferOne2 token src imint key auth, emptyInfos6, [], s,
      stateIn45 s key (newImg45 initial x width), true, .atom _ _, rfl⟩
  · intro r hr
    simp [inTx45] at hr
    subst hr
    exact ⟨notPool, trivial⟩
  · intro r hr
    simp [inTx45] at hr
    subst hr
    refine ⟨?_, trivial, rfl, rfl⟩
    simp [Invoke6, execIn45]
  · intro r before after k hprog nn hex
    obtain ⟨ix, anc⟩ := r
    simp only [execIn45] at hex
    split_ifs at hex with h
    injection hex with hex
    obtain ⟨hix, hbefore⟩ := h
    subst hix
    refine ⟨_, decode_in45 token src imint key auth anc, ?_⟩
    rw [hbefore, ← hex]
    rw [hbefore] at nn
    by_cases hk : k = key
    · subst hk
      rw [atKey] at nn ⊢
      rw [stateIn_key45]
      refine ⟨_, amtOld, amount_lt44 _ _ amtOld, _, amtNew, amount_lt44 _ _ amtNew, ?_, fun h => ?_⟩
      · simp [movement3, srcNe, hx]
      · simp [movement3, srcNe] at h
    · rw [stateIn_other45 _ _ _ _ hk]
      by_cases hs : k = src
      · subst hs
        exact absurd nn srcNotNN
      · have len : (s k).copied_data.deref.val.length = 165 := nn.2.1
        have hA : vaultAmount1 (s k) = some (littleEndian1 (((s k).copied_data.deref.val.drop 64).take 8)) := by
          simp [vaultAmount1, len]
        refine ⟨_, hA, amount_lt44 _ _ hA, _, hA, amount_lt44 _ _ hA, ?_, fun _ => rfl⟩
        simp [movement3, srcNe, Ne.symm hs, Ne.symm hk]
  · intro r hr
    simp [inTx45] at hr
    subst hr
    simp only [inRoot45, AmountDomain6, if_true]
    refine ⟨fun _ => ?_, trivial⟩
    rw [atKey]; exact nonNative
  · intro r hr ix infos sg b a s' body h
    simp [inTx45] at hr
    subst hr
    simp only [inRoot45] at h
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1
    refine ⟨fun _ _ => pdaOrdinary, ?_, ?_, fun h => absurd h List.not_mem_nil,
      fun h => absurd h notPool, fun _ h _ => absurd rfl h⟩
    · intro _ _ k _ _ live cfg _
      by_cases hk : k = key
      · subst hk
        rw [atKey] at live cfg ⊢
        rw [stateIn_key45]
        refine Or.inl ⟨replace_packed45 initial _ width (to_le_len45 x), ?_⟩
        exact replace_live45 initial _ width (to_le_len45 x) live
      · rw [stateIn_other45 _ _ _ _ hk]
        have len := config_length44 (s k) initial cfg width
        exact Or.inl ⟨packed_refl44 _ len, live⟩
    · intro _ _ k anc op _ _ _ _ nn dec pos
      rw [decode_in45] at dec
      injection dec with dec
      subst dec
      by_cases hk : k = src
      · subst hk
        exact absurd nn srcNotNN
      · simp [movement3, srcNe, Ne.symm hk] at pos

theorem history_in_witness45 (pool token system pda mint key src imint auth fp : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s : PhysicalAccountState) (bal x : U64)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : token ≠ pool) (canonical : Canonical11 pool pda) (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (atKey : s key = initial)
    (nonNative : NonNative3 token initial) (pdaOrdinary : OrdinaryAuthority16 token pda s)
    (srcNe : src ≠ key) (srcNotNN : ¬ NonNative3 token (s src))
    (hx : x.val = littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8) + 1)
    (payerSystem : (s fp).copied_owner = system) (le : bal.val ≤ (s fp).copied_lamports.val) :
    SolvencyConclusion4 pool token key
      [[], [scopedReceipts16 token [] (inRoot45 token src imint key auth (FeeRollback43 s fp bal none)
        (stateIn45 (FeeRollback43 s fp bal none) key (newImg45 initial x width)))]] s
      (stateIn45 (FeeRollback43 s fp bal none) key (newImg45 initial x width)) := by
  have keyOwner : (s key).copied_owner = token := by rw [atKey]; exact init.1
  have keyNotPayer : key ≠ fp := by
    intro h; subst h; rw [keyOwner] at payerSystem; exact systemDifferent payerSystem.symm
  have atKey2 : FeeRollback43 s fp bal none key = initial := by
    rw [← atKey]; simp [FeeRollback43, keyNotPayer]
  have pda2 : OrdinaryAuthority16 token pda (FeeRollback43 s fp bal none) := by
    simpa [OrdinaryAuthority16, FeeRollback43] using pdaOrdinary
  have srcNotNN2 : ¬ NonNative3 token (FeeRollback43 s fp bal none src) := by
    intro h
    apply srcNotNN
    simpa [NonNative3, FeeRollback43] using h
  have c1 : TxClass45 pool token key initial (FailedTx43 s fp bal none) [] :=
    TxClass45.failed system rfl rfl
      (fee_rollback_row43 system [] s s s fp bal none payerSystem le (by intro nk d h; simp at h))
      ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent
  have c2 := token_in_class45 pool token system pda mint key src imint auth initial
    (FeeRollback43 s fp bal none) x systemId systemDifferent notPool canonical init width atKey2 nonNative
    pda2 srcNe srcNotNN2 hx
  refine sequence_solvency45 pool token key mint pda initial
    [FailedTx43 s fp bal none, inTx45 token src imint key auth (FeeRollback43 s fp bal none)
      (stateIn45 (FeeRollback43 s fp bal none) key (newImg45 initial x width))]
    [[], [scopedReceipts16 token [] (inRoot45 token src imint key auth (FeeRollback43 s fp bal none)
      (stateIn45 (FeeRollback43 s fp bal none) key (newImg45 initial x width)))]] s
    (stateIn45 (FeeRollback43 s fp bal none) key (newImg45 initial x width)) init width atKey ?_
    (List.Forall₂.cons c1 (List.Forall₂.cons c2 List.Forall₂.nil))
  refine ⟨rfl, rfl, ?_⟩
  show (inTx45 token src imint key auth (FeeRollback43 s fp bal none)
    (stateIn45 (FeeRollback43 s fp bal none) key (newImg45 initial x width))).1.after = _
  simp [Transaction21.after, inTx45]

#print axioms token_in_class45
#print axioms history_in_witness45
end AspisRefine.BorrowFix45
end
