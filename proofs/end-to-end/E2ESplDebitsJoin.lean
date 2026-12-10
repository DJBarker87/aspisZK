import E2ESplHostParametric
import E2ENativeDebitsJoin

/-!
# E2ESplDebitsJoin — Multi-Oracle Unaided Random-Oracle Join for SPL Token Custody

Closes the SPL multi-oracle lifting gap (`AspisE2E.NativeJoin.SplHostParametricity`) by joining
the host-parametric Pool-side SPL custody chain (`AspisE2E.SplHost`, pure `AspisX2`) with the
per-oracle verifier host (`AspisE2E.NativeJoin.oracleTerminalHost dc lc H`) and the Rust verifier
campaign soundness bounds (`AspisE2E.Verifier.rust_campaign_soundness_strict_d4` and
`AspisBlitzRustClean.rust_campaign_soundness_final`), matching `native_debits_backed_unaided` and
`native_debits_backed_unaided_with_kappa` with identical `(Q + k) / 2^100` (absorbed) and
`(Q + k) / 2^100 + kappa (Q + k * 1111)` (unabsorbed) accounting.

**HVZK-pin modularity**:
- The Pool-side SPL host parametricity lives in `E2ESplHostParametric.lean` (zero `AspisX1` imports).
- Any step requiring the verifier's campaign soundness bound on the HVZK pin (`codex/hvzk-pin-20261209`,
  where `AspisX2` is byte-identical and `AspisX1` changed via muted `copy_residual`) is isolated as
  explicit named hypotheses:
  - `VerifierCampaignSoundnessStrictD4` (reference: `AspisE2E.Verifier.rust_campaign_soundness_strict_d4`)
  - `VerifierCampaignSoundnessWithKappa` (reference: `AspisBlitzRustClean.rust_campaign_soundness_final`)
- Both the HVZK-ready relative headlines (`spl_debits_backed_unaided_relative`,
  `spl_debits_backed_unaided_with_kappa_relative`) AND the pin3-closed headlines
  (`spl_debits_backed_unaided`, `spl_debits_backed_unaided_with_kappa`) are proved here.

**Quantifier audit**:
- Uses ONE global carried-cell `cells : AspisX2.PoolCellBytes` and `lamports : AspisX2.PoolCellLamports`
  for all terminal withdrawals in the campaign (paired with per-transaction `EntryData` / `EntryLamports`
  inside `WithdrawAntecedent18wH` / `FeeAntecedent19wH`), with NO single-snapshot global quantifier
  over physical states, layouts, accounts, or amounts.
- Every record quantified inside `AtSuccessfulSites18H` / `AtSuccessfulSites19H` is uniquely pinned
  to the forward run (`source_sites_unique_with_host18`, `source_sites_unique_with_host19`).

**Scope and limits (matching `E2ENativeDebitsJoin.lean`)**:
- Unaided adversary only (`ownReads ≤ Q`, `1 ≤ k`, no honest proofs seen).
- Class hypothesis explicit (`SplCampaignAligned` / `OracleSplTxClass`; exhaustiveness `M-F1-9` open).
- Does NOT prove "funds are safe", "no theft", or "no double spend" (needs M-F1-5, M-F1-6, M-F1-7, M-F1-9).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.SplJoin

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix18 AspisRefine.BorrowFix24 AspisRefine.BorrowFix25
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.BorrowFix49 AspisRefine.BorrowFix51 AspisRefine.BorrowFix58
open AspisRefine.Fee27 AspisRefine.FeeL1
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Extension
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.SplHost

attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-! ## 1. Definitional Equality of `oracleTerminalHost` and `hostOfVerifierRuntime` -/

/-- `hostOfVerifierRuntime (oracleVerifierRuntime dc lc H)` is definitionally equal (`rfl`)
to `AspisE2E.NativeJoin.oracleTerminalHost dc lc H`. -/
theorem oracleTerminalHost_eq_hostOfVerifierRuntime
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State) :
    oracleTerminalHost dc lc H = hostOfVerifierRuntime (oracleVerifierRuntime dc lc H) :=
  rfl

/-- **Full Closure of `SplHostParametricity`** (Pool half + Verifier half combined):
For any `(dc, lc, H)` and any SPL transaction sequence in
`TxClassFeeWithHost58 (oracleVerifierRuntime dc lc H)`, BOTH deterministic physical SPL vault
conservation (`SolvencyConclusion4`) holds AND every transaction either makes zero SPL vault debits
OR invokes `AspisX1`'s `Stage2.entry ... (dig H)` on the exact Pool-encoded request bytes
(`OracleTerminalVerifierCall H pool accounts data c`) whose withdrawal public matches the exact
SPL vault debit. -/
theorem spl_host_parametricity_closed
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : AspisX2.account_write.AccountCopyV1)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : AspisX2.PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂
      (TxClassFeeWithHost58 (oracleVerifierRuntime dc lc H) pool token key initial)
      ts observations) :
    SolvencyConclusion4 pool token key observations before after ∧
    List.Forall₂ (fun _ rss =>
      debits16 pool token key rss.flatten = 0 ∨
      ∃ (accounts : Slice AspisX2.solana_account_info.AccountInfo) (data : Slice U8)
        (c : EntryContext)
        (inputs : AspisX2.pair_forest.TerminalInputsV1)
        (pub_pool : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
        (unit : U64),
        OracleTerminalVerifierCall H pool accounts data c ∧
        AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
        inputs.request.public = .Withdrawal pub_pool ∧
        0 < debits16 pool token key rss.flatten ∧
        (debits16 pool token key rss.flatten = pub_pool.amount.val * unit.val ∨
         ∃ funit : U64,
           debits16 pool token key rss.flatten =
             pub_pool.amount.val * unit.val + pub_pool.fee_amount.val * funit.val))
      ts observations := by
  obtain ⟨hSolv, hTerms⟩ := spl_host_parametricity_pool_half (oracleVerifierRuntime dc lc H)
    pool token key mint pda initial ts observations before after init start thread classes
  refine ⟨hSolv, hTerms.imp fun _ _ hStep => ?_⟩
  rcases hStep with hZero | ⟨accounts, data, slot, rent, rt, rtOut, inputs, pub_pool, unit,
      hEntry, hLoad, hPub, hPos, hDebEq⟩
  · exact Or.inl hZero
  · rw [← oracleTerminalHost_eq_hostOfVerifierRuntime] at hEntry
    obtain ⟨c, hCall⟩ := oracleTerminalHost_extracts_entry
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      dc lc H pool accounts data slot rent rt rtOut () () hEntry
    exact Or.inr ⟨accounts, data, c, inputs, pub_pool, unit, hCall, hLoad, hPub, hPos, hDebEq⟩

/-! ## 2. Multi-Oracle SPL Transaction Class & Campaign Alignment -/

/-- Multi-oracle SPL transaction class under a fixed SHA-256 random oracle `H : Bytes → State`,
using ONE shared carried-cell interpretation `(cells, lamports)` across the campaign's withdrawals
and linking every vault-debiting SPL transaction directly to `oracleTerminalHost dc lc H` and to
the submitted campaign verifier context `c : EntryContext`.

Fixing the terminal host to `oracleTerminalHost dc lc H` IS the cross-program-invocation (CPI)
boundary assumption `M-F1-1`. Every constructor embeds into `TxClassFeeWithHost58`. -/
inductive OracleSplTxClass
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (H : Bytes → State)
    (pool token key : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) (c : EntryContext) : Prop where
  | deposit (x : SplDeposit49 pool token t rss) (vault : x.vault = key)
      (writes : Writes6) (exec : Exec6)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (trace : Raw6 writes exec x.root)
      (rules : PoolRules45 token pool x.root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      OracleSplTxClass dc lc cells lamports H pool token key initial t rss c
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
      OracleSplTxClass dc lc cells lamports H pool token key initial t rss c
  | failed (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = false) (receipts : rss = [])
      (row : FailedTransactionRow43 system t.1)
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token) :
      OracleSplTxClass dc lc cells lamports H pool token key initial t rss c
  | foreign (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (foreignOnly : ∀ r ∈ t.2, ForeignOnly43 pool token r.1)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ForeignRules44 token ix.program_id body) :
      OracleSplTxClass dc lc cells lamports H pool token key initial t rss c
  | token (system pda : solana_pubkey.Pubkey)
      (canonical : Canonical11 pool pda) (initialization : ∃ mint, Initial11 token mint pda initial)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (noPool : ∀ r ∈ t.2, NoPool44 pool r.1)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (rowG : AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token)
      (rowH : AspisContracts.SPL_LEGACY_EXEC21.frozenOnlyThawClose50 exec token)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        RawRules16 pool token pda initial ix.program_id [] r.1) :
      OracleSplTxClass dc lc cells lamports H pool token key initial t rss c
  | splWithdraw
      (a : Fin 18 → AspisX2.solana_account_info.AccountInfo)
      (data : Slice U8) (slot : U64) (rent : AspisX2.solana_rent.Rent)
      (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1)
      (root : Execution21)
      (entryIx : AspisX2.solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (antecedent : WithdrawAntecedent18wH (oracleVerifierRuntime dc lc H) pool token a data slot rent
        runtime runtimeOut cells lamports root entryIx depth top n)
      (hCall : OracleTerminalVerifierCall H pool (Entry18 a) data c)
      (facts : TxFacts41 pool token system root t rss)
      (vault : (a 12).key = key)
      (writes : Writes6) (exec : Exec6)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (trace : Raw6 writes exec root)
      (rules : PoolRules45 token pool root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      OracleSplTxClass dc lc cells lamports H pool token key initial t rss c
  | splWithdrawFee
      (a : Fin 19 → AspisX2.solana_account_info.AccountInfo)
      (data : Slice U8) (slot : U64) (rent : AspisX2.solana_rent.Rent)
      (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1)
      (root : Execution21)
      (entryIx : AspisX2.solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (antecedent : FeeAntecedent19wH (oracleVerifierRuntime dc lc H) pool token a data slot rent
        runtime runtimeOut cells lamports root entryIx depth top n)
      (hCall : OracleTerminalVerifierCall H pool (Entry19 a) data c)
      (facts : TxFacts41 pool token system root t rss)
      (vault : (a 12).key = key)
      (writes : Writes6) (exec : Exec6)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (trace : Raw6 writes exec root)
      (rules : PoolRules45 token pool root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      OracleSplTxClass dc lc cells lamports H pool token key initial t rss c

theorem OracleSplTxClass.toTxClassFeeWithHost58
    {dc : DataCells} {lc : LamportCells}
    {cells : AspisX2.PoolCellBytes} {lamports : AspisX2.PoolCellLamports}
    {H : Bytes → State}
    {pool token key : solana_pubkey.Pubkey} {initial : AspisX2.account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)} {c : EntryContext} :
    OracleSplTxClass dc lc cells lamports H pool token key initial t rss c →
    TxClassFeeWithHost58 (oracleVerifierRuntime dc lc H) pool token key initial t rss
  | .deposit x vault writes exec rowF trace rules spl =>
    .deposit x vault writes exec rowF trace rules spl
  | .checkpoint system committed rootEnumeration threading receiptAssembly preprocess
      systemDifferent poolToken aborts roots poolRoot bodyOnly writes exec trace rules =>
    .checkpoint system committed rootEnumeration threading receiptAssembly preprocess
      systemDifferent poolToken aborts roots poolRoot bodyOnly writes exec trace rules
  | .failed system committed receipts row preprocess systemDifferent =>
    .failed system committed receipts row preprocess systemDifferent
  | .foreign system committed rootEnumeration threading receiptAssembly preprocess
      systemDifferent aborts roots foreignOnly writes exec trace rules =>
    .foreign system committed rootEnumeration threading receiptAssembly preprocess
      systemDifferent aborts roots foreignOnly writes exec trace rules
  | .token system pda canonical initialization committed rootEnumeration threading
      receiptAssembly preprocess systemDifferent aborts roots noPool writes exec trace
      spl rowF rowG rowH rules =>
    .token system pda canonical initialization committed rootEnumeration threading
      receiptAssembly preprocess systemDifferent aborts roots noPool writes exec trace
      spl rowF rowG rowH rules
  | .splWithdraw a data slot rent runtime runtimeOut root entryIx depth top n system
      antecedent _ facts vault writes exec rowF trace rules spl =>
    .withdrawalH a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system
      antecedent facts vault writes exec rowF trace rules spl
  | .splWithdrawFee a data slot rent runtime runtimeOut root entryIx depth top n system
      antecedent _ facts vault writes exec rowF trace rules spl =>
    .withdrawalFeeH a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system
      antecedent facts vault writes exec rowF trace rules spl

/-- Alignment of a physical SPL token transaction sequence `(ts, observations)` with the
Rust-feedback campaign run list `runs` under oracle `H`, parallel to `NativeCampaignAligned`. -/
def SplCampaignAligned
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (H : Bytes → State)
    (pool token key : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  ts.length = observations.length ∧
  List.Forall₂ (fun tobs r =>
    OracleSplTxClass dc lc cells lamports H pool token key initial tobs.1 tobs.2 r.context)
    (ts.zip observations) runs

private theorem forall₂_toTxClassFeeWithHost58
    {dc : DataCells} {lc : LamportCells}
    {cells : AspisX2.PoolCellBytes} {lamports : AspisX2.PoolCellLamports}
    {H : Bytes → State}
    {pool token key : solana_pubkey.Pubkey} {initial : AspisX2.account_write.AccountCopyV1}
    {ts : List ObservedTransaction13} {observations : Observations1}
    {runs : List (Submission Bytes State EntryContext Bool)}
    (hAlign : SplCampaignAligned dc lc cells lamports H pool token key initial ts observations runs) :
    List.Forall₂
      (TxClassFeeWithHost58 (oracleVerifierRuntime dc lc H) pool token key initial)
      ts observations := by
  obtain ⟨hlen, hall⟩ := hAlign
  induction ts generalizing observations runs with
  | nil =>
    cases observations with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons t ts ih =>
    cases observations with
    | nil => simp at hlen
    | cons rss observations =>
      cases runs with
      | nil => cases hall
      | cons r runs =>
        cases hall with
        | cons hhead htail =>
          exact .cons hhead.toTxClassFeeWithHost58 (ih (by simpa using hlen) htail)

/-- Deterministic physical SPL vault conservation over any `SplCampaignAligned` sequence. -/
theorem oracle_spl_sequence_solvency
    {dc : DataCells} {lc : LamportCells}
    {cells : AspisX2.PoolCellBytes} {lamports : AspisX2.PoolCellLamports}
    {H : Bytes → State}
    {pool token key mint pda : solana_pubkey.Pubkey}
    {initial : AspisX2.account_write.AccountCopyV1}
    {ts : List ObservedTransaction13} {observations : Observations1}
    {runs : List (Submission Bytes State EntryContext Bool)}
    {before after : AspisX2.PhysicalAccountState}
    (init : Initial11 token mint pda initial)
    (start : before key = initial)
    (thread : Transactions13 ts before after)
    (hAlign : SplCampaignAligned dc lc cells lamports H pool token key initial ts observations runs) :
    SolvencyConclusion4 pool token key observations before after :=
  sequence_solvency_with_host58 (oracleVerifierRuntime dc lc H) pool token key mint pda initial
    ts observations before after init start thread (forall₂_toTxClassFeeWithHost58 hAlign)

/-! ## 3. Per-Step Witness-Backed SPL Debits -/

private theorem shadow_reply_eq_spl
    (V : EntryContext → Program Bytes State Bool) (R : EntryContext → Bool)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State)
    (n : Nat) (own full : Log Bytes State) (hist : List (EntryContext × Bool))
    (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ shadow V R adv H n own full hist) :
    r.reply = R r.context := by
  induction n generalizing own full hist with
  | zero => cases hr
  | succ n ih =>
    unfold shadow at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | htail
    · rfl
    · exact ih _ _ _ htail

private theorem not_rustFails_extracts_concrete_spl
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (r : Submission Bytes State EntryContext Bool) (hr : r ∈ runs) (hacc : r.reply = true) :
    ∃ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
      extractedWitness D d r coins = some w ∧
      SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
      Rspend decoded w := by
  have hnot : ¬ AspisRR.RoundKSC2.nodeFails D (rustRunView d r) coins := fun hf =>
    hno ⟨r, hr, hf⟩
  unfold AspisRR.RoundKSC2.nodeFails at hnot
  have hview_acc : (view (rustRunView d r)).2.2 = true := hacc
  unfold extractedWitness
  cases hex : AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r))) coins with
  | none => exact absurd ⟨hview_acc, hex⟩ hnot
  | some w =>
    obtain ⟨decoded, hdec, hrsp⟩ := AspisE2E.Verifier.extractWords_some_valid _ _ coins w hex
    exact ⟨decoded, w, rfl, hdec, hrsp⟩

/-- Every SPL vault-debiting step (`debits16 pool token key rss.flatten > 0`) is backed by the
concrete witness `w : Wspend` returned by `extractedWitness D d r coins` (`SpendRelation.Rspend decoded w`),
matching `req_v`'s withdrawal public `p_v` on every field (`WithdrawalWitnessMatchesVerifierPublic`)
and matching the exact SPL vault token debit (`w.outputValue.val * unit.val` or
`w.outputValue.val * unit.val + decoded.fee_amount.val * funit.val`). -/
def SplDebitBackedByWitness
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (pool token key : solana_pubkey.Pubkey)
    (rss : List (List Receipt1))
    (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  debits16 pool token key rss.flatten = 0 ∨
  ∃ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend)
    (req_v : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (p_v : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (unit : U64),
    extractedWitness D d r coins = some w ∧
    SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      r.context.data = .ok (.Ok req_v) ∧
    req_v.public = .Withdrawal p_v ∧
    WithdrawalWitnessMatchesVerifierPublic p_v decoded w ∧
    0 < debits16 pool token key rss.flatten ∧
    (debits16 pool token key rss.flatten = w.outputValue.val * unit.val ∨
     ∃ funit : U64,
       debits16 pool token key rss.flatten =
         w.outputValue.val * unit.val + decoded.fee_amount.val * funit.val)

private theorem contribution4_debit_zero_of_not_mem_spl
    (pool token key : solana_pubkey.Pubkey) (r : Receipt1) (h : pool ∉ r.2) :
    (contribution4 pool token key r).2.1 = 0 := by
  unfold contribution4
  split_ifs
  · rfl
  · cases hflow : decodedFlow4 r with
    | none => rfl
    | some v =>
      rcases v with ⟨minted, src, dst, amt⟩
      dsimp only
      split_ifs
      all_goals first | rfl | exact absurd ‹pool ∈ r.2› h

private theorem scopedReceipts16_foreign_nil_spl
    (pool token : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) (e : Execution21)
    (hf : ForeignOnly43 pool token e) :
    scopedReceipts16 token anc e = [] := by
  induction e generalizing anc with
  | atom _ _ => rfl
  | seq a b iha ihb =>
    simp only [scopedReceipts16, iha anc hf.1, ihb anc hf.2, List.append_nil]
  | call ix infos sg b a s body ih =>
    simp only [scopedReceipts16]
    split_ifs with hs ht
    · exact absurd ht hf.2.1
    · exact ih (anc ++ [ix.program_id]) hf.2.2
    · rfl

private theorem scopedReceipts16_noPool_not_mem_spl
    (pool token : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) (e : Execution21)
    (hanc : pool ∉ anc) (hnp : NoPool44 pool e) :
    ∀ r ∈ scopedReceipts16 token anc e, pool ∉ r.2 := by
  induction e generalizing anc with
  | atom _ _ => intro _ hr; cases hr
  | seq a b iha ihb =>
    intro r hr
    simp only [scopedReceipts16, List.mem_append] at hr
    rcases hr with ha | hb
    · exact iha anc hanc hnp.1 r ha
    · exact ihb anc hanc hnp.2 r hb
  | call ix infos sg b a s body ih =>
    intro r hr
    simp only [scopedReceipts16] at hr
    split_ifs at hr with hs ht
    · simp only [List.mem_singleton] at hr
      subst hr; exact hanc
    · have hne : ix.program_id ≠ pool := hnp.1
      have hanc' : pool ∉ anc ++ [ix.program_id] := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hanc, Ne.symm hne⟩
      exact ih (anc ++ [ix.program_id]) hanc' hnp.2 r hr
    · cases hr

private theorem debits16_flatten_eq_zero_spl
    (pool token key : solana_pubkey.Pubkey) (rss : List (List Receipt1))
    (h : ∀ rs ∈ rss, ∀ r ∈ rs, (contribution4 pool token key r).2.1 = 0) :
    debits16 pool token key rss.flatten = 0 := by
  have hall : ∀ r ∈ rss.flatten, (contribution4 pool token key r).2.1 = 0 := by
    intro r hr
    obtain ⟨rs, hrs, hr'⟩ := List.mem_flatten.mp hr
    exact h rs hrs r hr'
  unfold debits16
  generalize rss.flatten = rs at hall ⊢
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons, hall r (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr'))

/-- Per-step bridge for SPL: on any `(H, coins)` avoiding `rustFails`, EVERY step `(t, rss, r)`
of an `OracleSplTxClass` sequence satisfies `SplDebitBackedByWitness` (binding the Pool's SPL debit
to the extracted witness `w` via `E2ERequestCodecBridge.pool_encode_verifier_decode_eq` — ZERO
codec contract hypotheses!). -/
theorem oracle_spl_step_backed_of_not_rustFails
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (H : Bytes → State)
    (pool token key : solana_pubkey.Pubkey) (initial : AspisX2.account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (runs : List (Submission Bytes State EntryContext Bool))
    (r : Submission Bytes State EntryContext Bool)
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hrMem : r ∈ runs)
    (hrRep : r.reply = rustVerdict H r.context)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins)
    (hCls : OracleSplTxClass dc lc cells lamports H pool token key initial t rss r.context) :
    SplDebitBackedByWitness D d pool token key rss r coins := by
  cases hCls with
  | deposit x vault writes exec rowF trace _ _ =>
    exact Or.inl (spl_deposit49_debit_zero x vault writes exec rowF trace)
  | checkpoint _ _ _ _ hAsm _ _ hPoolTok _ hRoots hPoolRoot hBodyOnly _ _ _ _ =>
    left
    apply debits16_flatten_eq_zero_spl
    intro rs hrs
    rw [hAsm] at hrs
    obtain ⟨rt, hrt, rfl⟩ := List.mem_map.mp hrs
    obtain ⟨ix, infos, sg, b, a, s, body, hEq⟩ := hRoots rt hrt
    have hIsPool := hPoolRoot rt hrt ix infos sg b a s body hEq
    have hFO := hBodyOnly rt hrt ix infos sg b a s body hEq
    rw [hEq]
    simp only [scopedReceipts16]
    split_ifs with hs ht
    · exact absurd (hIsPool.symm.trans ht) hPoolTok
    · rw [scopedReceipts16_foreign_nil_spl pool token _ body hFO]; intro _ h; cases h
    · intro _ h; cases h
  | failed _ _ hRec _ _ _ =>
    exact Or.inl (by rw [hRec]; rfl)
  | foreign _ _ _ _ hAsm _ _ _ _ hForeignOnly _ _ _ _ =>
    left
    apply debits16_flatten_eq_zero_spl
    intro rs hrs
    rw [hAsm] at hrs
    obtain ⟨rt, hrt, rfl⟩ := List.mem_map.mp hrs
    rw [scopedReceipts16_foreign_nil_spl pool token [] rt.1 (hForeignOnly rt hrt)]
    intro _ h; cases h
  | token _ _ _ _ _ _ _ hAsm _ _ _ _ hNoPool _ _ _ _ _ _ _ _ =>
    left
    apply debits16_flatten_eq_zero_spl
    intro rs hrs
    rw [hAsm] at hrs
    obtain ⟨rt, hrt, rfl⟩ := List.mem_map.mp hrs
    intro rec hrec
    exact contribution4_debit_zero_of_not_mem_spl pool token key rec
      (scopedReceipts16_noPool_not_mem_spl pool token [] rt.1 (by simp) (hNoPool rt hrt) rec hrec)
  | splWithdraw a data slot rent rt rtOut root entryIx depth top n system
      ant hCall f hVault writes exec rowF trace _ _ =>
    subst hVault
    have hFull := full_of_weak_with_host18 rowF trace ant
    have hL1 := withdraw_layer1_with_host25 (oracleVerifierRuntime dc lc H) pool token a data slot rent
      rt rtOut cells lamports root entryIx depth top n hFull
    obtain ⟨_, _, inputs, _, _, plan, _, _, _, pub_pool, _, hSrc, hPub, hProg, _, _, _, _,
      ⟨unit, _, hAmtEq⟩, hPos, _, hOp, hRec, _⟩ := hL1
    have hInj : Function.Injective (fun i : Fin 18 => (a i).key) := hFull.2.2.2.2.2.2.1
    have hNe : (a 12).key ≠ (a 13).key := fun heq => absurd (hInj heq) (by decide)
    have hDebEq : debits16 pool token (a 12).key rss.flatten = plan.amount.val := by
      rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
      unfold debits16
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact contribution4_pool_debit_eq pool token (a 12).key (a 13).key plan.instruction plan.amount.val
        hProg hNe hOp
    obtain ⟨inputs', requestBytes, bytes, hLoad', hEnc, hDataVal, hStage⟩ := hCall
    have hInpEq : inputs' = inputs :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hSrc.1))
    subst hInpEq
    obtain ⟨hVerdict, _, hImg⟩ :=
      stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
    have hAcc : r.reply = true := hrRep.trans hVerdict
    obtain ⟨decoded, w, hExt, hParse, hRspend⟩ :=
      not_rustFails_extracts_concrete_spl D d runs coins hno r hrMem hAcc
    obtain ⟨req_v, hDecV, hWithMatch, _⟩ :=
      stage2_entry_verifier_witness H r.context (callerImage d r.context) bytes decoded w
        hStage hImg hParse hRspend
    have hReqMap := oracle_call_request_matches_pool inputs' requestBytes r.context req_v
      hEnc hDataVal hDecV
    have hPubMap :
        AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1 req_v.public =
          .Withdrawal pub_pool := by
      have := congrArg AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1.public hReqMap
      simpa [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1, hPub] using this
    cases hrv : req_v.public with
    | PrivateTransfer _ =>
      rw [hrv] at hPubMap
      simp [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
    | Withdrawal p_v =>
      rw [hrv] at hPubMap
      simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
      have hp_eq : AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool := by
        cases hPubMap; rfl
      have hm := hWithMatch p_v hrv
      have hamt : p_v.amount = pub_pool.amount := by rw [← hp_eq]; rfl
      refine Or.inr ⟨decoded, w, req_v, p_v, unit, hExt, hParse, hDecV, hrv, hm,
        by rw [hDebEq]; exact hPos, Or.inl ?_⟩
      rw [hDebEq, hAmtEq, ← hamt, hm.2.1]
  | splWithdrawFee a data slot rent rt rtOut root entryIx depth top n system
      ant hCall f hVault writes exec rowF trace _ _ =>
    subst hVault
    have hFull := full_of_weak_with_host19 rowF trace ant
    have hL1 := withdraw_fee_layer1_with_host30 (oracleVerifierRuntime dc lc H) pool token a data slot rent
      rt rtOut cells lamports root entryIx depth top n hFull
    obtain ⟨_, _, inputs, _, _, plan, fplan, _, _, _, pub_pool, _, _, fee, _, hSrc, hPub,
      hProg, _, _, _, _, ⟨unit, _, hAmtEq⟩, hPos, _, hOp, hFeeEq, _, _, _,
      hfProg, _, _, _, _, ⟨funit, _, hfAmtEq⟩, hfPos, _, hfOp, hRec, _⟩ := hL1
    have hInj : Function.Injective (fun i : Fin 19 => (a i).key) := hFull.2.2.2.2.2.2.1
    have hNe13 : (a 12).key ≠ (a 13).key := fun heq => absurd (hInj heq) (by decide)
    have hNe16 : (a 12).key ≠ (a 16).key := fun heq => absurd (hInj heq) (by decide)
    have hFeeVal : fee = pub_pool.fee_amount := by
      unfold AspisX2.pair_forest.terminal_fee_v1 at hFeeEq
      rw [hPub] at hFeeEq
      exact (Prod.mk.inj (Result.ok_injective hFeeEq)).1.symm
    have hDebEq : debits16 pool token (a 12).key rss.flatten = plan.amount.val + fplan.amount.val := by
      rw [rss_of_soleRoot token root t rss f.soleRoot f.receiptAssembly, hRec]
      unfold debits16
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [contribution4_pool_debit_eq pool token (a 12).key (a 13).key plan.instruction plan.amount.val
          hProg hNe13 hOp,
        contribution4_pool_debit_eq pool token (a 12).key (a 16).key fplan.instruction fplan.amount.val
          hfProg hNe16 hfOp]
    obtain ⟨inputs', requestBytes, bytes, hLoad', hEnc, hDataVal, hStage⟩ := hCall
    have hInpEq : inputs' = inputs :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hSrc.1))
    subst hInpEq
    obtain ⟨hVerdict, _, hImg⟩ :=
      stage2_entry_ok_rustVerdict_true D d ContractAny H r.context bytes hStage
    have hAcc : r.reply = true := hrRep.trans hVerdict
    obtain ⟨decoded, w, hExt, hParse, hRspend⟩ :=
      not_rustFails_extracts_concrete_spl D d runs coins hno r hrMem hAcc
    obtain ⟨req_v, hDecV, hWithMatch, _⟩ :=
      stage2_entry_verifier_witness H r.context (callerImage d r.context) bytes decoded w
        hStage hImg hParse hRspend
    have hReqMap := oracle_call_request_matches_pool inputs' requestBytes r.context req_v
      hEnc hDataVal hDecV
    have hPubMap :
        AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1 req_v.public =
          .Withdrawal pub_pool := by
      have := congrArg AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1.public hReqMap
      simpa [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalRequestV1, hPub] using this
    cases hrv : req_v.public with
    | PrivateTransfer _ =>
      rw [hrv] at hPubMap
      simp [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
    | Withdrawal p_v =>
      rw [hrv] at hPubMap
      simp only [AspisRefine.Payment.Codecs.poolPoolV1PairForestTerminalPaymentV1] at hPubMap
      have hp_eq : AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool := by
        cases hPubMap; rfl
      have hm := hWithMatch p_v hrv
      have hamt : p_v.amount = pub_pool.amount := by rw [← hp_eq]; rfl
      have hfee : p_v.fee_amount = pub_pool.fee_amount := by rw [← hp_eq]; rfl
      refine Or.inr ⟨decoded, w, req_v, p_v, unit, hExt, hParse, hDecV, hrv, hm,
        by rw [hDebEq]; omega, Or.inr ⟨funit, ?_⟩⟩
      rw [hDebEq, hAmtEq, hfAmtEq, hFeeVal, ← hamt, ← hfee, hm.2.1, hm.2.2.1]

/-! ## 4. Combined SPL Failure Event, Named HVZK Hypotheses & Multi-Oracle Headlines -/

/-- Named verifier campaign soundness hypothesis (absorbed bound `(Q + k) / 2^100`) for the
HVZK pin (`codex/hvzk-pin-20261209`, where `AspisX1` changed via muted `copy_residual` while
`AspisX2` is byte-identical).
Exact reference on pin3 (`f8885630f3c`): `AspisE2E.Verifier.rust_campaign_soundness_strict_d4`. -/
def VerifierCampaignSoundnessStrictD4
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (g : Bytes → State) : Prop :=
  AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100

/-- Named verifier campaign soundness hypothesis (unabsorbed bound with explicit `kappa`) for the
HVZK pin (`codex/hvzk-pin-20261209`).
Exact reference on pin3 (`f8885630f3c`): `AspisBlitzRustClean.rust_campaign_soundness_final`. -/
def VerifierCampaignSoundnessWithKappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (g : Bytes → State) : Prop :=
  AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)

/-- Failure event at `(H, coins)` for an unaided SPL campaign under `SplCampaignAligned`:
EITHER physical SPL vault conservation (`SolvencyConclusion4`) fails,
OR SOME transaction in the `k`-transaction campaign debits the SPL vault without an accepted proof
whose public statement names that payout and a matching extracted valid spend witness `w : Wspend`
(`SplDebitBackedByWitness`). -/
def e2eSplDebitsBad
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (pool token key : solana_pubkey.Pubkey)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ¬ ( SolvencyConclusion4 pool token key (observations H) (before H) (after H) ∧
      List.Forall₂ (fun rss r => SplDebitBackedByWitness D d pool token key rss r coins)
        (observations H) (campaignRuns D d adv k H) )

/-- Exact failure probability mass over the uniform SHA-256 random oracle on `embDomainF`
(extended by `g`) and the extractor coins `RawCoins`. -/
def e2eSplDebitsFailureMass
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (pool token key : solana_pubkey.Pubkey)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (g : Bytes → State) : ℚ :=
  mean (fun h : {q // q ∈ embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k} → State =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (e2eSplDebitsBad D d pool token key adv k observations before after
        (extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g) coins)))

private theorem forall₂_spl_backed_of_aligned
    {P : List (List Receipt1) → Submission Bytes State EntryContext Bool → Prop}
    {dc : DataCells} {lc : LamportCells}
    {cells : AspisX2.PoolCellBytes} {lamports : AspisX2.PoolCellLamports}
    {H : Bytes → State}
    {pool token key : solana_pubkey.Pubkey} {initial : AspisX2.account_write.AccountCopyV1}
    {ts : List ObservedTransaction13} {observations : Observations1}
    {runs : List (Submission Bytes State EntryContext Bool)}
    (hAlign : SplCampaignAligned dc lc cells lamports H pool token key initial ts observations runs)
    (hStep : ∀ t rss r, r ∈ runs →
      OracleSplTxClass dc lc cells lamports H pool token key initial t rss r.context → P rss r) :
    List.Forall₂ P observations runs := by
  obtain ⟨hlen, hall⟩ := hAlign
  have hgo : ∀ (ts' : List ObservedTransaction13) (obs' : Observations1)
      (runs' : List (Submission Bytes State EntryContext Bool)),
      ts'.length = obs'.length →
      (∀ r ∈ runs', r ∈ runs) →
      List.Forall₂ (fun tobs r =>
        OracleSplTxClass dc lc cells lamports H pool token key initial tobs.1 tobs.2 r.context)
        (ts'.zip obs') runs' →
      List.Forall₂ P obs' runs' := by
    intro ts'
    induction ts' with
    | nil =>
      intro obs' runs' hlen' _ hall'
      cases obs' with
      | nil =>
        cases hall'
        exact .nil
      | cons _ _ => simp at hlen'
    | cons t ts' ih =>
      intro obs' runs' hlen' hsub hall'
      cases obs' with
      | nil => simp at hlen'
      | cons rss obs' =>
        cases runs' with
        | nil => cases hall'
        | cons r runs' =>
          cases hall' with
          | cons hhead htail =>
            exact .cons
              (hStep t rss r (hsub r (List.mem_cons_self ..)) hhead)
              (ih obs' runs' (by simpa using hlen')
                (fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr')) htail)
  exact hgo ts observations runs hlen (fun _ hr => hr) hall

/-- **Core Pool-Side Reduction Theorem (`spl_debits_failure_le_rustCampaignMass`)**:
Reduces the SPL multi-oracle failure mass directly to `AspisBlitzRustFinal.rustCampaignMass`,
independently of which pin supplies the verifier campaign soundness upper bound. -/
theorem spl_debits_failure_le_rustCampaignMass
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : (Bytes → State) → AspisX2.account_write.AccountCopyV1)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInit : ∀ H, Initial11 token mint pda (initial H))
    (hStart : ∀ H, before H key = initial H)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, SplCampaignAligned dc lc cells lamports H pool token key (initial H)
      (ts H) (observations H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H)) ∧
    e2eSplDebitsFailureMass D d pool token key adv k observations before after g ≤
      AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
  have hDet : ∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H) :=
    fun H => oracle_spl_sequence_solvency (hInit H) (hStart H) (hThread H) (hAligned H)
  refine ⟨hDet, ?_⟩
  unfold e2eSplDebitsFailureMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
  refine mean_mono fun h => mean_mono fun coins => ?_
  set H := extendWith (embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k) h g
  have hImp : e2eSplDebitsBad D d pool token key adv k observations before after H coins →
      AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
    intro hBad
    by_contra hNo
    apply hBad
    refine ⟨hDet H, ?_⟩
    exact forall₂_spl_backed_of_aligned (hAligned H) fun t rss r hrMem hCls =>
      oracle_spl_step_backed_of_not_rustFails D d ContractAny dc lc cells lamports H
        pool token key (initial H) t rss (campaignRuns D d adv k H) r coins hrMem
        (shadow_reply_eq_spl _ _ adv H k [] [] [] r hrMem) hNo hCls
  unfold indicator
  split_ifs with h1 h2
  · exact le_refl 1
  · exact absurd (hImp h1) h2
  · exact zero_le_one
  · exact le_refl 0

/-- **HVZK-Ready Relative SPL Multi-Oracle Headline (Absorbed Bound `(Q + k) / 2^100`)**:
Takes `VerifierCampaignSoundnessStrictD4` as a named hypothesis (to be closed on the HVZK pin
`codex/hvzk-pin-20261209` once the HVZK verifier soundness root exists). -/
theorem spl_debits_backed_unaided_relative
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : (Bytes → State) → AspisX2.account_write.AccountCopyV1)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInit : ∀ H, Initial11 token mint pda (initial H))
    (hStart : ∀ H, before H key = initial H)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, SplCampaignAligned dc lc cells lamports H pool token key (initial H)
      (ts H) (observations H) (campaignRuns D d adv k H))
    (g : Bytes → State)
    (hVerSound : VerifierCampaignSoundnessStrictD4 D d adv k Q g) :
    (∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H)) ∧
    e2eSplDebitsFailureMass D d pool token key adv k observations before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  obtain ⟨hDet, hLe⟩ := spl_debits_failure_le_rustCampaignMass D d ContractAny dc lc cells lamports
    pool token key mint pda initial adv k ts observations before after hInit hStart hThread hAligned g
  exact ⟨hDet, le_trans hLe hVerSound⟩

/-- **HVZK-Ready Relative SPL Multi-Oracle Headline (Unabsorbed Bound with `kappa`)**:
Takes `VerifierCampaignSoundnessWithKappa` as a named hypothesis. -/
theorem spl_debits_backed_unaided_with_kappa_relative
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : (Bytes → State) → AspisX2.account_write.AccountCopyV1)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInit : ∀ H, Initial11 token mint pda (initial H))
    (hStart : ∀ H, before H key = initial H)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, SplCampaignAligned dc lc cells lamports H pool token key (initial H)
      (ts H) (observations H) (campaignRuns D d adv k H))
    (g : Bytes → State)
    (hVerSound : VerifierCampaignSoundnessWithKappa D d adv k Q g) :
    (∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H)) ∧
    e2eSplDebitsFailureMass D d pool token key adv k observations before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  obtain ⟨hDet, hLe⟩ := spl_debits_failure_le_rustCampaignMass D d ContractAny dc lc cells lamports
    pool token key mint pda initial adv k ts observations before after hInit hStart hThread hAligned g
  exact ⟨hDet, le_trans hLe hVerSound⟩

/-- **SPL Token Multi-Oracle Unaided Campaign Join — Absorbed Bound (`spl_debits_backed_unaided`)**:
Exact SPL counterpart of `native_debits_backed_unaided`, closing `VerifierCampaignSoundnessStrictD4`
on the 9 December 2026 pin (`f8885630f3c`) via `AspisE2E.Verifier.rust_campaign_soundness_strict_d4`.

For a campaign of `k` (`1 ≤ k`) transactions by an unaided adversary (`ownReads ≤ Q`, excluding the
verifier's `≤ 1111` reads per submission) aligned with `SplCampaignAligned`:
1. Deterministic physical SPL vault conservation (`SolvencyConclusion4`) holds for EVERY `H`;
2. Except with probability at most `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100`, EVERY SPL vault debit in
   `observations` is backed by an accepted `AspisX1` proof whose public statement names that payout
   and by a valid extracted spend witness `w : Wspend` (`SpendRelation.Rspend decoded w`). -/
theorem spl_debits_backed_unaided
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : (Bytes → State) → AspisX2.account_write.AccountCopyV1)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInit : ∀ H, Initial11 token mint pda (initial H))
    (hStart : ∀ H, before H key = initial H)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, SplCampaignAligned dc lc cells lamports H pool token key (initial H)
      (ts H) (observations H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H)) ∧
    e2eSplDebitsFailureMass D d pool token key adv k observations before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 :=
  spl_debits_backed_unaided_relative D d ContractAny dc lc cells lamports
    pool token key mint pda initial adv k Q ts observations before after
    hInit hStart hThread hAligned g
    (rust_campaign_soundness_strict_d4 D d ContractAny ContractReserve adv k Q hk budget g)

/-- **SPL Token Multi-Oracle Unaided Campaign Join — Unabsorbed Bound with `kappa`**:
Exact SPL counterpart of `native_debits_backed_unaided_with_kappa`, closing
`VerifierCampaignSoundnessWithKappa` via `AspisBlitzRustClean.rust_campaign_soundness_final`. -/
theorem spl_debits_backed_unaided_with_kappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : (Bytes → State) → AspisX2.account_write.AccountCopyV1)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInit : ∀ H, Initial11 token mint pda (initial H))
    (hStart : ∀ H, before H key = initial H)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, SplCampaignAligned dc lc cells lamports H pool token key (initial H)
      (ts H) (observations H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H)) ∧
    e2eSplDebitsFailureMass D d pool token key adv k observations before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) :=
  spl_debits_backed_unaided_with_kappa_relative D d ContractAny dc lc cells lamports
    pool token key mint pda initial adv k Q ts observations before after
    hInit hStart hThread hAligned g
    (AspisBlitzRustClean.rust_campaign_soundness_final D d ContractAny ContractReserve adv k Q hk budget g)

#check @oracleTerminalHost_eq_hostOfVerifierRuntime
#check @spl_host_parametricity_closed
#check @oracle_spl_sequence_solvency
#check @oracle_spl_step_backed_of_not_rustFails
#check @spl_debits_failure_le_rustCampaignMass
#check @spl_debits_backed_unaided_relative
#check @spl_debits_backed_unaided_with_kappa_relative
#check @spl_debits_backed_unaided
#check @spl_debits_backed_unaided_with_kappa

end AspisE2E.SplJoin
end
