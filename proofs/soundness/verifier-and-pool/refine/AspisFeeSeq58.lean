import AspisFeeAllKinds31
import AspisFeeWeak49
import AspisCheckpointClass58

/-! Round 9, part 2. The fee-withdrawal kind in the sequence classes.

`TxFee49` is `Tx49` (AspisTx49.lean) plus the constructor `withdrawalFee`, whose antecedent is the weak form `FeeAntecedent19w`
(AspisFeeWeak49.lean). `TxFee49.toFee31` is the congruence `Tx49.toTx41` extended: row F and the raw validity of the root turn a weak
kind into a `TxFee31` kind (`full_of_weak19` for the fee constructor, `Tx49.toTx41` for the others). `TxClassFee58` is `TxClass58`
(AspisCheckpointClass58.lean) with one more constructor `feeKind`: the `kind` constructor of `TxClass51` over a `TxFee49`, with row F,
the raw trace of the root, `PoolRules45` and `tag12Packs47`. The fee root has two Pool-signed Token calls. `fee_step58` derives
`Inv44` after the transaction by `tree47` (AspisKeepTree47.lean), which is stated for an arbitrary tree whose every Token receipt
has first data byte 12; both receipts of the fee root are `TransferChecked10` outputs, so no `keep` premise is taken
(AspisKeepKinds45.lean's `receipts_of_tag12_47` covered the single-receipt kinds; `fee_tag12_58` covers two).
`sequence_solvency_fee58` is `sequence_solvency58` with that class. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44 AspisRefine.BorrowFix48
  AspisRefine.BorrowFix49
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix47
open AspisRefine.BorrowFix50 AspisRefine.BorrowFix51 AspisRefine.BorrowFix58
attribute [local instance] Classical.propDecidable

inductive TxFee49 (pool token : solana_pubkey.Pubkey) (t : ObservedTransaction13)
    (rss : List (List Receipt1)) : Type where
  | base (x : Tx49 pool token t rss) : TxFee49 pool token t rss
  | withdrawalFee
      (a : Fin 19 → solana_account_info.AccountInfo)
      (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
      (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (rowE : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
      (antecedent : FeeAntecedent19w pool token a data slot rent runtime runtimeOut
        cells lamports root entryIx depth top n)
      (facts : TxFacts41 pool token system root t rss) : TxFee49 pool token t rss

def TxFee49.vault {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : TxFee49 pool token t rss → solana_pubkey.Pubkey
  | .base x => x.vault
  | .withdrawalFee a .. => (a 12).key

def TxFee49.root {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : TxFee49 pool token t rss → Execution21
  | .base x => x.root
  | .withdrawalFee _ _ _ _ _ _ _ _ root .. => root

def TxFee31.root {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : TxFee31 pool token t rss → Execution21
  | .base x => kindRoot45 x
  | .withdrawalFee _ _ _ _ _ _ _ _ root .. => root

def TxFee49.toFee31 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} {writes : Writes6} {exec : Exec6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token) :
    (x : TxFee49 pool token t rss) → Raw6 writes exec x.root → TxFee31 pool token t rss
  | .base x, tr => .base (x.toTx41 rowF tr)
  | .withdrawalFee a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
      antecedent f, tr =>
    .withdrawalFee a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
      (full_of_weak19 rowF tr antecedent rowE) f

theorem toFee31_vault {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} {writes : Writes6} {exec : Exec6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (x : TxFee49 pool token t rss) (tr : Raw6 writes exec x.root) :
    (x.toFee31 rowF tr).vault = x.vault := by
  cases x with
  | base x => exact toTx41_vault rowF x tr
  | withdrawalFee => rfl

theorem toFee31_root {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} {writes : Writes6} {exec : Exec6}
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (x : TxFee49 pool token t rss) (tr : Raw6 writes exec x.root) :
    (x.toFee31 rowF tr).root = x.root := by
  cases x with
  | base x => exact toTx41_root rowF x tr
  | withdrawalFee => rfl

/-- Both Token receipts of the fee root are `TransferChecked10` outputs, hence have first data byte 12. -/
theorem fee_tag12_58 {pool token : solana_pubkey.Pubkey} {a : Fin 19 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}
    (rowE : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (h : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ReceiptsTag12_47 token root := by
  obtain ⟨-,-,inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,source,
    publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,feeEq,feePositive,
    plannedF,adj,fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,foperation,
    receipts,rest⟩ := withdraw_fee_layer1_30 rowE pool token a data slot rent runtime runtimeOut cells lamports
      root entryIx depth top n h
  intro r hr
  have hr0 : r ∈ scopedReceipts16 token [] root := hr
  rw [receipts] at hr0
  rcases List.mem_cons.mp hr0 with rfl | hr1
  · exact head12_of_transferChecked47 token _ _ _ _ plan.amount plan.decimals plan.instruction built
  · have := List.mem_singleton.mp hr1
    subst this
    exact head12_of_transferChecked47 token _ _ _ _ fplan.amount fplan.decimals fplan.instruction fbuilt

theorem fee_step58 {pool token key mint pda : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (system : solana_pubkey.Pubkey)
    (rowE : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (antecedent : FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n)
    (f : TxFacts41 pool token system root t rss)
    (vault : (a 12).key = key) (init : Initial11 token mint pda initial)
    (writes : Writes6) (exec : Exec6) (trace : Raw6 writes exec root)
    (rules : PoolRules45 token pool root)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransaction pool token key t rss ∧ Inv44 initial key t.1.after := by
  subst vault
  have layer2 := withdraw_fee_layer2_30 rowE pool token a data slot rent runtime runtimeOut cells lamports root
    entryIx depth top n antecedent system t rss f.systemDifferent f.preprocess f.committed f.rootEnumeration
    f.soleRoot f.threading f.receiptAssembly f.onlyPool
  refine ⟨layer2.1, ?_⟩
  obtain ⟨⟨-, ph⟩, -, allOK⟩ := layer2.1
  simp only [f.committed, if_true] at ph
  obtain ⟨-, -, -, roots⟩ := ph
  have rootMem : root ∈ t.2.map Prod.fst := by rw [f.soleRoot]; simp
  obtain ⟨r, hr, hre⟩ := List.mem_map.mp rootMem
  obtain ⟨-, ep, fr, ne, -, -⟩ := roots r hr
  rw [hre] at ep fr ne
  have rootIn : root ∈ t.1.instructions := by rw [f.rootEnumeration, f.soleRoot]; simp
  have ab : AllCallsSucceeded root := allOK f.committed _ rootIn
  have entryInv := inv_entry44 system token (a 12).key initial init.1 t.1 f.preprocess f.systemDifferent inv
  have result := thread_roots44 (Inv44 initial (a 12).key) (fun _ => True) t.1.instructions t.1.entry
    t.1.tentative f.threading (by
      intro e he pre
      have hroot : e = root := by
        rw [f.rootEnumeration, f.soleRoot] at he
        simpa using he
      subst hroot
      exact ⟨trivial, tree47 writes exec pool token (a 12).key mint pda initial init spl _ pool [] ab trace ep
        fr ne (fee_tag12_58 rowE antecedent) rules pre.1 pre.2⟩) entryInv
  have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after, f.committed]
  rw [endpoint]
  exact result.2

inductive TxClassFee58 (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | old (c : TxClass58 pool token key initial t rss) : TxClassFee58 pool token key initial t rss
  | feeKind (x : TxFee49 pool token t rss) (vault : x.vault = key)
      (writes : Writes6) (exec : Exec6)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (trace : Raw6 writes exec x.root)
      (rules : PoolRules45 token pool x.root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      TxClassFee58 pool token key initial t rss

theorem class_factsFee58 {pool token key mint pda : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (c : TxClassFee58 pool token key initial t rss) (init : Initial11 token mint pda initial)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransactionC50 pool token key t rss ∧ Inv44 initial key t.1.after := by
  cases c with
  | old c => exact class_facts58 c init inv
  | feeKind x vault writes exec rowF trace rules spl =>
    cases x with
    | base x =>
      exact class_facts58 (TxClass58.old (TxClass51.kind x vault writes exec rowF trace rules spl)) init inv
    | withdrawalFee a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
        antecedent f =>
      have r := fee_step58 a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
        (full_of_weak19 rowF trace antecedent rowE) f vault init writes exec trace rules spl inv
      exact ⟨physical50_of r.1, r.2⟩

theorem physical_seqFee58 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (init : Initial11 token mint pda initial)
    (a : PhysicalAccountState) (ts : List ObservedTransaction13) (obs : Observations1)
    (classes : List.Forall₂ (TxClassFee58 pool token key initial) ts obs) :
    ∀ b : PhysicalAccountState, Transactions13 ts b a → Inv44 initial key b →
      List.Forall₂ (PhysicalTransactionC50 pool token key) ts obs := by
  induction classes with
  | nil => intro b _ _; exact List.Forall₂.nil
  | @cons t rs ts' obs' c _ ih =>
    intro b thread inv
    obtain ⟨first, rest⟩ := thread
    have inv' : Inv44 initial key t.1.before := by rw [first]; exact inv
    have r := class_factsFee58 c init inv'
    exact List.Forall₂.cons r.1 (ih _ rest r.2)

/-- `sequence_solvency58` with the class `TxClassFee58`: the premises are those of `sequence_solvency58` (the fee
withdrawal's own antecedent, row E and the rows inside the class constructor are in the class); the only change is
the class of each transaction. -/
theorem sequence_solvency_fee58 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClassFee58 pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after := by
  have startInv : Inv44 initial key before := by
    refine ⟨by rw [start], ?_⟩
    rw [start]; exact initial_live13 token mint pda initial init
  exact layer2_sequence50 pool token key initial ts observations before after
    (initial_shape51 token mint pda initial init).1 start thread
    (physical_seqFee58 pool token key mint pda initial init after ts observations classes before thread startInv)

#print axioms fee_tag12_58
#print axioms fee_step58
#print axioms class_factsFee58
#print axioms sequence_solvency_fee58
end AspisRefine.FeeL1
end
