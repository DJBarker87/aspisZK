import AspisTxClass51
import AspisOwnerDerive44
import AspisTxPreimage42

/-! Round 58, part 1. The class of a Pool root call whose only CPIs are System calls (the checkpoint-update instruction),
as a constructor next to the four classes of `TxClass51` (AspisTxClass51.lean:233).

`TxClass51` is an inductive in an old file and is not edited. `TxClass58` has the constructor `old` (a `TxClass51`, unchanged)
and the constructor `checkpoint`; `class_facts58`, `physical_seq58` and `sequence_solvency58` repeat `class_facts51`,
`physical_seq51` and `sequence_solvency51` with that class.

`checkpoint` is the class `foreign` of `TxClass51` for a root whose program is the Pool, with the body of the root (everything below
the root call node) in `ForeignOnly43 pool token`: no call to the Pool and none to the Token program anywhere below the root. The
vault frame is then the adopted owner-only data frame and the adopted RuntimeOwnerChange8 projection at every atom (`ForeignRules44`
with the Pool as the program of the root's own atoms and the callee's program at every atom below a call), exactly as for `foreign`;
`frames_owner44` (AspisOwnerDerive44.lean:86) is applied to the body with the root's program `pool` as `cur` and `[pool]` as the
ancestors. No statement about which accounts the Pool instruction names is used: a Token-owned vault is not written by any
non-Token program, passed or not.

`checkpoint_step58`: the five physical facts of the root (`RootFacts50`) and `Inv44` at its exit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix58
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44 AspisRefine.BorrowFix48
  AspisRefine.BorrowFix49
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix47
open AspisRefine.BorrowFix50 AspisRefine.BorrowFix51
attribute [local instance] Classical.propDecidable

theorem checkpoint_step58 (writes : Writes6) (exec : Exec6) (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialOwner : initial.copied_owner = token)
    (poolToken : pool ≠ token)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (s : Bool) (body : Execution21)
    (isPool : ix.program_id = pool)
    (fo : ForeignOnly43 pool token body)
    (ab : AllCallsSucceeded (.call ix infos sg b a s body))
    (tr : Raw6 writes exec (.call ix infos sg b a s body))
    (rules : ForeignRules44 token ix.program_id body)
    (inv : Inv44 initial key (Execution21.call ix infos sg b a s body).pre) :
    RootFacts50 pool token key (.call ix infos sg b a s body) ∧
      Inv44 initial key (Execution21.call ix infos sg b a s body).post := by
  have hcur : ix.program_id ≠ token := by rw [isPool]; exact poolToken
  have ep := endpoints_of_raw6 writes exec pool token (.call ix infos sg b a s body) [] tr
  obtain ⟨hs, abb⟩ := ab
  subst hs
  have own : (b key).copied_owner = token := inv_owner44 initialOwner inv
  obtain ⟨hpre, hpost, epb⟩ := ep rfl hcur (fun _ => rfl)
  have h := frames_owner44 pool token key body ix.program_id ([] ++ [ix.program_id]) hcur fo abb epb rules
    (by rw [hpre]; exact own)
  refine ⟨⟨ep, fun _ _ _ => h.1, ⟨fun _ hne => absurd rfl hne, fun _ _ => nested_foreign43 pool token body _ fo⟩,
    ⟨fun hp _ => absurd hp hcur, fun _ _ _ =>
      tokenEffects50_of4 pool token key body _ (tokenEffects_foreign43 pool token key body _ fo)⟩,
    ⟨fun hp => absurd hp hcur, fun _ _ _ => scope_foreign43 pool token key body _ fo⟩⟩, ?_⟩
  have postEq : (Execution21.call ix infos sg b a true body).post = a := by simp [Execution21.post]
  have preEq : (Execution21.call ix infos sg b a true body).pre = b := by simp [Execution21.pre]
  rw [postEq]
  have d1 : (a key).copied_owner = token := by rw [← hpost]; exact h.2.1
  have d2 : (a key).copied_data = (b key).copied_data := by
    rw [← hpost, ← hpre]; exact h.2.2
  exact inv_same44 (d1.trans own.symm) d2 (by rw [preEq] at inv; exact inv)

inductive TxClass58 (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | old (c : TxClass51 pool token key initial t rss) : TxClass58 pool token key initial t rss
  | checkpoint (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token) (poolToken : pool ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (poolRoot : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body → ix.program_id = pool)
      (bodyOnly : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ForeignOnly43 pool token body)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ForeignRules44 token ix.program_id body) :
      TxClass58 pool token key initial t rss

theorem class_facts58 {pool token key mint pda : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (c : TxClass58 pool token key initial t rss) (init : Initial11 token mint pda initial)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransactionC50 pool token key t rss ∧ Inv44 initial key t.1.after := by
  cases c with
  | old c => exact class_facts51 c init inv
  | checkpoint system committed rootEnumeration threading receiptAssembly preprocess systemDifferent poolToken
      aborts roots poolRoot bodyOnly writes exec trace rules =>
    refine committed_assembly50 pool token key system initial init.1 t rss committed
      rootEnumeration threading receiptAssembly preprocess systemDifferent aborts roots ?_ inv
    intro e he shape pre
    rw [rootEnumeration] at he
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp he
    have abe : AllCallsSucceeded e := aborts e (by rw [rootEnumeration]; exact he)
    obtain ⟨ix, infos, sg, b, a, s, body, rfl⟩ := shape
    have hr1 : r.1 = .call ix infos sg b a s body := hre
    have tr := trace r hr
    rw [hr1] at tr
    exact checkpoint_step58 writes exec pool token key initial init.1 poolToken ix infos sg b a s body
      (poolRoot r hr ix infos sg b a s body hr1) (bodyOnly r hr ix infos sg b a s body hr1) abe tr
      (rules r hr ix infos sg b a s body hr1) pre

theorem physical_seq58 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (init : Initial11 token mint pda initial)
    (a : PhysicalAccountState) (ts : List ObservedTransaction13) (obs : Observations1)
    (classes : List.Forall₂ (TxClass58 pool token key initial) ts obs) :
    ∀ b : PhysicalAccountState, Transactions13 ts b a → Inv44 initial key b →
      List.Forall₂ (PhysicalTransactionC50 pool token key) ts obs := by
  induction classes with
  | nil => intro b _ _; exact List.Forall₂.nil
  | @cons t rs ts' obs' c _ ih =>
    intro b thread inv
    obtain ⟨first, rest⟩ := thread
    have inv' : Inv44 initial key t.1.before := by rw [first]; exact inv
    have r := class_facts58 c init inv'
    exact List.Forall₂.cons r.1 (ih _ rest r.2)

/-- `sequence_solvency51` with the class `TxClass58`: the premises are those of `sequence_solvency51`; the only change is
the class of each transaction. -/
theorem sequence_solvency58 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClass58 pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after := by
  have startInv : Inv44 initial key before := by
    refine ⟨by rw [start], ?_⟩
    rw [start]; exact initial_live13 token mint pda initial init
  exact layer2_sequence50 pool token key initial ts observations before after
    (initial_shape51 token mint pda initial init).1 start thread
    (physical_seq58 pool token key mint pda initial init after ts observations classes before thread startInv)

#print axioms checkpoint_step58
#print axioms class_facts58
#print axioms sequence_solvency58
end AspisRefine.BorrowFix58
end
