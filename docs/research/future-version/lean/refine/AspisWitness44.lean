import AspisWitnessLemmas44
import AspisThreading43

/-! Round 44, part 5b. Satisfiability of class (d) and a concrete threaded history that contains a
third-party Token transaction.

`TokenTx44 token s` is a committed one-root transaction whose root is a Token-program call (instruction
tag 21, no amount change) on the unchanged state `s`, with a trivial body. `token_class_witness44`
puts it in class `token` of `TxClass44`: every premise of the class (trace, SPL amount-effect row on an
`exec` that succeeds exactly at this instruction and state, `AmountDomain6`, `RawRules16` at the root,
`Canonical11`, `Initial11`, error-abort, no Pool call) is proved from the named domain facts about the
vault image only (`Initial11`, `Canonical11`, `NonNative3`, width 165, the Pool PDA not being a Token
multisig). `history_witness44` threads a failed fee-paying transaction (class `failed`) and then this
Token transaction through `Transactions13` as one tuple and applies `sequence_solvency44`.

Scope: the Token transaction leaves the vault unchanged (`AmountOp3.unchanged`); a third-party transfer
INTO the vault is not witnessed here. This is not the deposit / failed / withdrawal witness of the
round brief. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix44
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43
attribute [local instance] Classical.propDecidable

def TokenRoot44 (token : solana_pubkey.Pubkey) (s : PhysicalAccountState) : Execution21 :=
  .call (ixUi44 token) emptyInfos6 [] s s true (.atom s s)

def TokenTx44 (token : solana_pubkey.Pubkey) (s : PhysicalAccountState) : ObservedTransaction13 :=
  (⟨[TokenRoot44 token s], s, s, s, s, true⟩, [(TokenRoot44 token s, [])])

def ExecUi44 (token : solana_pubkey.Pubkey) (s : PhysicalAccountState) : Exec6 :=
  fun ix st => if ix = ixUi44 token ∧ st = s then some s else none

theorem token_class_witness44 (pool token system pda mint key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s : PhysicalAccountState)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : token ≠ pool) (canonical : Canonical11 pool pda) (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (atKey : s key = initial)
    (nonNative : NonNative3 token initial) (pdaOrdinary : OrdinaryAuthority16 token pda s) :
    TxClass44 pool token key initial (TokenTx44 token s) [scopedReceipts16 token [] (TokenRoot44 token s)] := by
  refine TxClass44.token system pda canonical ⟨mint, init⟩ rfl rfl
    (Thread21.cons _ [] _ _ rfl (Thread21.nil _)) rfl ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩
    systemDifferent ?_ ?_ ?_ (fun _ _ => True) (ExecUi44 token s) ?_ ?_ ?_ ?_
  · intro e he
    simp [TokenTx44] at he
    subst he
    exact ⟨rfl, trivial⟩
  · intro r hr
    simp [TokenTx44] at hr
    subst hr
    exact ⟨ixUi44 token, emptyInfos6, [], s, s, true, .atom s s, rfl⟩
  · intro r hr
    simp [TokenTx44] at hr
    subst hr
    exact ⟨notPool, trivial⟩
  · intro r hr
    simp [TokenTx44] at hr
    subst hr
    refine ⟨?_, trivial, rfl, rfl⟩
    simp [Invoke6, ExecUi44]
  · intro r before after k hprog nn hex
    obtain ⟨ix, anc⟩ := r
    simp only [ExecUi44] at hex
    split_ifs at hex with h
    injection hex with hex
    obtain ⟨hix, hbefore⟩ := h
    subst hix hbefore
    refine ⟨.unchanged, decode_ixUi44 token anc, ?_⟩
    have len : (before k).copied_data.deref.val.length = 165 := nn.2.1
    have hA : vaultAmount1 (before k) = some (littleEndian1 (((before k).copied_data.deref.val.drop 64).take 8)) := by
      simp [vaultAmount1, len]
    rw [← hex]
    exact ⟨_, hA, amount_lt44 _ _ hA, _, hA, amount_lt44 _ _ hA, by simp [movement3], fun _ => rfl⟩
  · intro r hr
    simp [TokenTx44] at hr
    subst hr
    simp only [TokenRoot44, AmountDomain6, if_true]
    refine ⟨fun _ => ?_, trivial⟩
    rw [atKey]; exact nonNative
  · intro r hr ix infos sg b a s' body h
    simp [TokenTx44] at hr
    subst hr
    simp only [TokenRoot44] at h
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1
    refine ⟨fun _ _ => pdaOrdinary, ?_, ?_, fun h => absurd h List.not_mem_nil,
      fun h => absurd h notPool, fun _ h _ => absurd rfl h⟩
    · intro _ _ k _ _ live cfg _
      have len := config_length44 (s k) initial cfg width
      exact Or.inl ⟨packed_refl44 _ len, live⟩
    · intro _ _ k anc op _ _ _ _ _ dec pos
      rw [decode_ixUi44] at dec
      injection dec with dec
      subst dec
      simp [movement3] at pos

theorem history_witness44 (pool token system pda mint key fp : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s : PhysicalAccountState) (bal : U64)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : token ≠ pool) (canonical : Canonical11 pool pda) (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (atKey : s key = initial)
    (nonNative : NonNative3 token initial) (pdaOrdinary : OrdinaryAuthority16 token pda s)
    (payerSystem : (s fp).copied_owner = system) (le : bal.val ≤ (s fp).copied_lamports.val) :
    SolvencyConclusion4 pool token key
      [[], [scopedReceipts16 token [] (TokenRoot44 token (FeeRollback43 s fp bal none))]] s
      (FeeRollback43 s fp bal none) := by
  have keyOwner : (s key).copied_owner = token := by rw [atKey]; exact init.1
  have keyNotPayer : key ≠ fp := by
    intro h; subst h; rw [keyOwner] at payerSystem; exact systemDifferent payerSystem.symm
  have atKey2 : FeeRollback43 s fp bal none key = initial := by
    rw [← atKey]; simp [FeeRollback43, keyNotPayer]
  have pda2 : OrdinaryAuthority16 token pda (FeeRollback43 s fp bal none) := by
    simpa [OrdinaryAuthority16, FeeRollback43] using pdaOrdinary
  have c1 : TxClass44 pool token key initial (FailedTx43 s fp bal none) [] :=
    TxClass44.failed system rfl rfl
      (fee_rollback_row43 system [] s s s fp bal none payerSystem le (by intro nk d h; simp at h))
      ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent
  have nonNative2 : NonNative3 token initial := nonNative
  have c2 := token_class_witness44 pool token system pda mint key initial (FeeRollback43 s fp bal none)
    systemId systemDifferent notPool canonical init width atKey2 nonNative2 pda2
  refine sequence_solvency44 pool token key mint pda initial
    [FailedTx43 s fp bal none, TokenTx44 token (FeeRollback43 s fp bal none)]
    [[], [scopedReceipts16 token [] (TokenRoot44 token (FeeRollback43 s fp bal none))]] s
    (FeeRollback43 s fp bal none) init width atKey ?_ (List.Forall₂.cons c1 (List.Forall₂.cons c2 List.Forall₂.nil))
  refine ⟨rfl, rfl, ?_⟩
  show (TokenTx44 token (FeeRollback43 s fp bal none)).1.after = FeeRollback43 s fp bal none
  simp [Transaction21.after, TokenTx44]

#print axioms token_class_witness44
#print axioms history_witness44
end AspisRefine.BorrowFix44
end
