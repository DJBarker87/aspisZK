import DoubleSpendInduction
import AspisFeeSeq58
import AspisStateMarkerAdmission
import AspisStateMarkerPost
import AspisStateRawMarkerWire8
import AspisPoolHashBytes3

/-!
Pool sequence double-spend prevention instantiated on `Transactions13` /
`ObservedTransaction13` and `TxClassFee58` (Part 2b of gm-dsinv).

TARGET LINE: release on main 61abe449c8f
(selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules,
one environment); the Pool program's translation AspisX2 as selected there;
custody lane ("fund-v3"); nothing here is adopted.

Discharged in this module from existing compiled results:
- S3 (uncommitted transactions preserve `Occupied`): 100% discharged for
  `TxClassFee58` from adopted `FailedTransactionRow43` (`failed_vault_data43`)
  + `pool ≠ system` (no `RuntimeAtomic6` used).
- Transaction preprocessing (`preprocess13`): 100% discharged for every
  committed constructor of `TxClassFee58` from `pool ≠ system`.
- S1-pre (marker unoccupied before withdrawal / fee-withdrawal): discharged for
  `Tx49.withdrawal` and `TxFee49.withdrawalFee` from `WithdrawAntecedent18w` /
  `FeeAntecedent19w` + `page_zero3 208#usize` + `preprocess13`.
- S1-post (encoded marker bytes are nonzero): discharged from `encode_validated8`
  + `encode_wire8` (`wire8`'s leading `"ASNM"` byte `65#u8 ≠ 0#u8`).

Remaining explicit hypotheses (individually named, NOT bundled):
1. `hPoolNeSys`: deployed Pool program ID ≠ System program ID.
2. `hWithdrawalMarkerKey`: for `withdrawal` / `withdrawalFee` carrying
   `paymentNullifier t = some n`, `(a 4).key = markerKey n`.
3. `hNonWithdrawalNoNullifier`: non-withdrawal constructors of `TxClassFee58`
   carry `paymentNullifier t = none`.
4. `hWithdrawalMarkerPost`: post-state owner = `pool` and post-state data equals
   an `encode_pool_v1_nullifier_marker` output at `markerKey n` (the
   `RuntimeFaithful31` / `full_fold_marker` endpoint bridge).
5. `hPoolPreserve`: committed Pool constructors (`kind`, `feeKind`, `checkpoint`)
   preserve `Occupied pool · k` from `t.1.entry` to `t.1.tentative`.
6. `hForeignPoolFrame` (CANDIDATE SOLANA RUNTIME ROW — NOT ADOPTED): committed
   non-Pool constructors (`foreign`, `token`) preserve `Occupied pool · k` from
   `t.1.entry` to `t.1.tentative`.
(S4 `hS4_injective` is NOT needed for `pool_sequence_no_double_spend_fee58`; it
appears only in `pool_sequence_marker_keys_nodup_fee58`.)
-/

set_option autoImplicit false
noncomputable section

namespace AspisSequenceInvariants.PoolSeq58

open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.State AspisRefine.State.RawMarker8
open AspisRefine.PoolHash3
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix49 AspisRefine.BorrowFix51
open AspisRefine.BorrowFix58 AspisRefine.FeeL1
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultCons

/-- `Transactions13` is definitionally equivalent to generic `Sequence` on
`ObservedTransaction13`. -/
theorem transactions13_to_sequence
    (ts : List ObservedTransaction13) (before after : PhysicalAccountState)
    (h : Transactions13 ts before after) :
    Sequence (fun t : ObservedTransaction13 => t.1.before) (fun t => t.1.after) ts before after := by
  induction ts generalizing before with
  | nil => exact h
  | cons t ts ih => exact ⟨h.1, ih t.1.after h.2⟩

/-- Preprocessing (`preprocess13`) preserves `Occupied pool · k` whenever
`pool ≠ system`. Discharged from `RUNTIME_CUSTODY21.preprocess13`. -/
theorem occupied_iff_preprocess
    (pool system : solana_pubkey.Pubkey) (t : Transaction21) (k : solana_pubkey.Pubkey)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
    (hPoolNeSys : pool ≠ system) :
    Occupied pool t.before k ↔ Occupied pool t.entry k := by
  obtain ⟨hOwn, hData | hSys⟩ := preprocess.2 k
  · constructor
    · rintro ⟨hO, hNz⟩; exact ⟨hOwn.trans hO, by rw [hData]; exact hNz⟩
    · rintro ⟨hO, hNz⟩; exact ⟨hOwn.symm.trans hO, by rw [← hData]; exact hNz⟩
  · constructor
    · rintro ⟨hO, _⟩; exact False.elim (hPoolNeSys (hO.symm.trans hSys))
    · rintro ⟨hO, _⟩; exact False.elim (hPoolNeSys (hO.symm.trans (hOwn.trans hSys)))

/-- S3 for a failed transaction: adopted `FailedTransactionRow43` + `pool ≠ system`
preserves `Occupied pool · k` across `t.before → t.after` (no `RuntimeAtomic6`). -/
theorem failed_preserves_occupied
    (pool system : solana_pubkey.Pubkey) (t : Transaction21) (k : solana_pubkey.Pubkey)
    (hUncomm : t.committed = false)
    (hRow : FailedTransactionRow43 system t)
    (hPoolNeSys : pool ≠ system) :
    Occupied pool t.before k → Occupied pool t.after k := by
  rintro ⟨hOwn, hNz⟩
  have hNotSys : (t.before k).copied_owner ≠ system :=
    fun h => hPoolNeSys (hOwn.symm.trans h)
  have hDataEq : (t.rolledBack k).copied_data = (t.before k).copied_data :=
    failed_vault_data43 system k t hRow hNotSys
  obtain ⟨_, _, _, _, hOwnerEq, _, _, _⟩ := hRow
  unfold Occupied Transaction21.after
  rw [hUncomm]
  simp only [Bool.false_eq_true, ite_false]
  exact ⟨(hOwnerEq k).trans hOwn, by rw [hDataEq]; exact hNz⟩

/-- Any slice whose bytes equal `wire8 p` fails `history.page_bytes_are_zero`
(its first byte is `65#u8 = 'A' ≠ 0#u8`). -/
theorem wire8_nonzero
    (p : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (s : Slice U8) (hs : s.val = (wire8 p).val) :
    history.page_bytes_are_zero s = .ok false := by
  have hCons : ∃ tail, s.val = 65#u8 :: tail :=
    ⟨[83#u8, 78#u8, 77#u8, 1#u8, tag8 p.transition_kind, 1#u8, 0#u8] ++
      (p.pool.val ++ (p.deployment_domain.val ++ ((digestEncoderBytes p.nullifier).val ++
      ((core.num.U64.to_le_bytes p.retained_anchor_sequence).val ++
      ((digestEncoderBytes p.retained_anchor_root).val ++
      (p.verifier_profile.val ++ p.verifier_release.val)))))),
      by rw [hs]; simp [wire8, List.append_assoc]⟩
  obtain ⟨tail, hTail⟩ := hCons
  have hNonEmpty : s.length ≠ 0 := by
    simp [Slice.length, hTail]
  have hIdx : Slice.index_usize s 0#usize = .ok 65#u8 := by
    simp [Slice.index_usize, hTail]
  unfold history.page_bytes_are_zero
  simp [core.slice.Slice.is_empty, hNonEmpty, hIdx, bind_ok]

/-- Any slice whose bytes equal a valid `encode_pool_v1_nullifier_marker` output
fails `history.page_bytes_are_zero`. Discharged from `encode_validated8` +
`encode_wire8` + `wire8_nonzero`. -/
theorem encoded_marker_nonzero
    (p : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (image : Array U8 208#usize) (s : Slice U8)
    (hEnc : aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker p =
      .ok (.Ok image))
    (hs : s.val = image.val) :
    history.page_bytes_are_zero s = .ok false := by
  have hVal := encode_validated8 p image hEnc
  have hWire := encode_wire8 p hVal
  have hEq : image = wire8 p :=
    core.result.Result.Ok.inj (Result.ok_injective (hEnc.symm.trans hWire))
  exact wire8_nonzero p s (hs.trans (congrArg Array.val hEq))

/-- A 208-byte all-zero account is not `Occupied`. Discharged from `page_zero3 208#usize`. -/
theorem zeroed_not_occupied
    (pool : solana_pubkey.Pubkey) (s : PhysicalAccountState) (k : solana_pubkey.Pubkey)
    (hZero : (s k).copied_data.deref.val = List.replicate 208 (0#u8)) :
    ¬ Occupied pool s k := by
  rintro ⟨_, hNz⟩
  have hSlice : (s k).copied_data.deref = Array.to_slice (zeroBytes3 208#usize) := by
    rw [Slice.eq_iff]
    simpa [zeroBytes3, Array.repeat, Array.to_slice] using hZero
  have hTrue : history.page_bytes_are_zero (s k).copied_data.deref = .ok true := by
    rw [hSlice]
    exact page_zero3 208#usize
  exact Bool.noConfusion (Result.ok_injective (hTrue.symm.trans hNz))

/-- S3 discharged across ALL constructors of `TxClassFee58`: any uncommitted
transaction in `TxClassFee58` preserves `Occupied pool · k`. -/
theorem txClassFee58_failed_preserves_occupied
    {pool token key : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (c : TxClassFee58 pool token key initial t rss)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hUncomm : t.1.committed = false) :
    ∀ k, Occupied pool t.1.before k → Occupied pool t.1.after k := by
  cases c with
  | old c58 =>
    cases c58 with
    | old c51 =>
      cases c51 with
      | kind x _ _ _ _ _ _ _ =>
        cases x with
        | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
        | genesisProgramOwned _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
        | rolloverProgramOwned _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
        | genesisSystemCreated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
        | rolloverSystemCreated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
        | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts =>
          have := facts.committed.symm.trans hUncomm; cases this
      | failed sys _ _ row preprocess _ =>
        intro k
        exact failed_preserves_occupied pool sys t.1 k hUncomm row (hPoolNeSys sys preprocess.1)
      | foreign _ comm _ _ _ _ _ _ _ _ _ _ _ _ =>
        have := comm.symm.trans hUncomm; cases this
      | token _ _ _ _ comm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have := comm.symm.trans hUncomm; cases this
    | checkpoint _ comm _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have := comm.symm.trans hUncomm; cases this
  | feeKind x _ _ _ _ _ _ _ =>
    cases x with
    | base x49 =>
      cases x49 with
      | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
      | genesisProgramOwned _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
      | rolloverProgramOwned _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
      | genesisSystemCreated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
      | rolloverSystemCreated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
      | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts =>
        have := facts.committed.symm.trans hUncomm; cases this
    | withdrawalFee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts =>
      have := facts.committed.symm.trans hUncomm; cases this

/-- Extract `root.pre = t.1.entry` from `TxFacts41`. -/
private theorem txFacts41_root_pre
    {pool token system : solana_pubkey.Pubkey} {root : Execution21}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (facts : AspisRefine.BorrowFix41.TxFacts41 pool token system root t rss) :
    root.pre = t.1.entry := by
  have hInst : t.1.instructions = [root] := facts.rootEnumeration.trans facts.soleRoot
  have hTh := facts.threading
  rw [hInst] at hTh
  cases hTh with
  | cons _ _ _ _ hPre _ => exact hPre

/-- S1-pre discharged for `Tx49.withdrawal`: the marker account `(a 4).key` is
not `Occupied pool` in `t.1.before`. -/
theorem withdrawal_marker_unoccupied_before
    {pool token system : solana_pubkey.Pubkey}
    {a : Fin 18 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {depth top : Usize} {n : Nat}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (antecedent : AspisRefine.BorrowFix24.WithdrawAntecedent18w pool token a data slot rent
      runtime runtimeOut cells lamports root entryIx depth top n)
    (facts : AspisRefine.BorrowFix41.TxFacts41 pool token system root t rss)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys) :
    ¬ Occupied pool t.1.before (a 4).key := by
  have hZero : (root.pre (a 4).key).copied_data.deref.val = List.replicate 208 (0#u8) :=
    antecedent.2.2.2.2.2.2.2.2.2.2.2.1
  have hPreEq : root.pre = t.1.entry := txFacts41_root_pre facts
  have hNotEntry : ¬ Occupied pool t.1.entry (a 4).key := by
    rw [← hPreEq]
    exact zeroed_not_occupied pool root.pre (a 4).key hZero
  intro hBefore
  exact hNotEntry ((occupied_iff_preprocess pool system t.1 (a 4).key
    facts.preprocess (hPoolNeSys system facts.preprocess.1)).mp hBefore)

/-- S1-pre discharged for `TxFee49.withdrawalFee`: the marker account `(a 4).key`
is not `Occupied pool` in `t.1.before`. -/
theorem withdrawalFee_marker_unoccupied_before
    {pool token system : solana_pubkey.Pubkey}
    {a : Fin 19 → solana_account_info.AccountInfo}
    {data : Slice U8} {slot : U64} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    {root : Execution21} {entryIx : solana_instruction.Instruction}
    {depth top : Usize} {n : Nat}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (antecedent : FeeAntecedent19w pool token a data slot rent
      runtime runtimeOut cells lamports root entryIx depth top n)
    (facts : AspisRefine.BorrowFix41.TxFacts41 pool token system root t rss)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys) :
    ¬ Occupied pool t.1.before (a 4).key := by
  have hZero : (root.pre (a 4).key).copied_data.deref.val = List.replicate 208 (0#u8) :=
    antecedent.2.2.2.2.2.2.2.2.2.2.2.1
  have hPreEq : root.pre = t.1.entry := txFacts41_root_pre facts
  have hNotEntry : ¬ Occupied pool t.1.entry (a 4).key := by
    rw [← hPreEq]
    exact zeroed_not_occupied pool root.pre (a 4).key hZero
  intro hBefore
  exact hNotEntry ((occupied_iff_preprocess pool system t.1 (a 4).key
    facts.preprocess (hPoolNeSys system facts.preprocess.1)).mp hBefore)

/-- `Tx49` is in `Type`, so we can directly identify its five deposit constructors. -/
def tx49IsDeposit {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : Tx49 pool token t rss → Prop
  | .withdrawal .. => False
  | _ => True

/-- Non-withdrawal constructors of `TxClassFee58` (deposits, failed, foreign,
token, checkpoint), stated as an inductive `Prop` over `(t, rss)`. -/
inductive NonWithdrawalTx58 (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | deposit49 (x : Tx49 pool token t rss) (hDep : tx49IsDeposit x) :
      NonWithdrawalTx58 pool token key initial t rss
  | failed : t.1.committed = false → NonWithdrawalTx58 pool token key initial t rss
  | foreign (sys : solana_pubkey.Pubkey) :
      (∀ r ∈ t.2, AspisRefine.BorrowFix43.ForeignOnly43 pool token r.1) →
      NonWithdrawalTx58 pool token key initial t rss
  | token :
      (∀ r ∈ t.2, AspisRefine.BorrowFix44.NoPool44 pool r.1) →
      NonWithdrawalTx58 pool token key initial t rss
  | checkpoint :
      (∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ix.program_id = pool ∧ AspisRefine.BorrowFix43.ForeignOnly43 pool token body) →
      NonWithdrawalTx58 pool token key initial t rss

/-- Committed Pool constructors of `TxClassFee58` (`kind`, `feeKind`, `checkpoint`). -/
inductive CommittedPoolTx58 (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | kind (x : Tx49 pool token t rss) : CommittedPoolTx58 pool token key initial t rss
  | feeKind (x : TxFee49 pool token t rss) : CommittedPoolTx58 pool token key initial t rss
  | checkpoint :
      t.1.committed = true →
      (∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ix.program_id = pool ∧ AspisRefine.BorrowFix43.ForeignOnly43 pool token body) →
      CommittedPoolTx58 pool token key initial t rss

/-- Committed non-Pool constructors of `TxClassFee58` (`foreign`, `token`). -/
inductive CommittedForeignTx58 (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | foreign :
      t.1.committed = true →
      (∀ r ∈ t.2, AspisRefine.BorrowFix43.ForeignOnly43 pool token r.1) →
      CommittedForeignTx58 pool token key initial t rss
  | token :
      t.1.committed = true →
      (∀ r ∈ t.2, AspisRefine.BorrowFix44.NoPool44 pool r.1) →
      CommittedForeignTx58 pool token key initial t rss

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ x ∈ xs, ∃ y, R x y := by
  induction h with
  | nil => intro x hx; cases hx
  | @cons x y xs' ys' hxy _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hTail
    · exact ⟨y, hxy⟩
    · exact ih u hTail

/-- Sequence double-spend prevention for `Transactions13` under `TxClassFee58`
(without S4 / without any collision-resistance hypothesis).

Every undischarged hypothesis is an individually named argument. -/
theorem pool_sequence_no_double_spend_fee58
    {Nullifier : Type}
    (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (paymentNullifier : ObservedTransaction13 → Option Nullifier)
    (markerKey : Nullifier → solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    (hClasses : List.Forall₂ (TxClassFee58 pool token key initial) ts observations)
    -- Remaining hypothesis 1 (deployment identity):
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    -- Remaining hypothesis 2 (S1-pre marker-key binding for withdrawal / withdrawalFee):
    (hWithdrawalMarkerKey : ∀ t rss n, paymentNullifier t = some n →
      (∀ (a : Fin 18 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys,
        AspisRefine.BorrowFix24.WithdrawAntecedent18w pool token a data slot rent rt rtOut cells lam root ix d top m →
        AspisRefine.BorrowFix41.TxFacts41 pool token sys root t rss →
        (a 4).key = markerKey n) ∧
      (∀ (a : Fin 19 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys,
        FeeAntecedent19w pool token a data slot rent rt rtOut cells lam root ix d top m →
        AspisRefine.BorrowFix41.TxFacts41 pool token sys root t rss →
        (a 4).key = markerKey n))
    -- Remaining hypothesis 3 (scoping to the two payment constructors of TxClassFee58):
    (hNonWithdrawalNoNullifier : ∀ t rss,
      NonWithdrawalTx58 pool token key initial t rss → paymentNullifier t = none)
    -- Remaining hypothesis 4 (S1-post endpoint/owner bridge; nonzero bytes discharged inside):
    (hWithdrawalMarkerPost : ∀ t rss (_ : TxClassFee58 pool token key initial t rss) n,
      t.1.committed = true → paymentNullifier t = some n →
      (t.1.after (markerKey n)).copied_owner = pool ∧
      ∃ (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
        (image : Array U8 208#usize),
        aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
          .ok (.Ok image) ∧
        (t.1.after (markerKey n)).copied_data.deref.val = image.val)
    -- Remaining hypothesis 5 (S2 Pool-internal whole-root frame from entry to tentative):
    (hPoolPreserve : ∀ t rss,
      CommittedPoolTx58 pool token key initial t rss → ∀ k,
      Occupied pool t.1.entry k → Occupied pool t.1.tentative k)
    -- Remaining hypothesis 6 (S2 CANDIDATE SOLANA RUNTIME ROW — NOT ADOPTED):
    (hForeignPoolFrame : ∀ t rss,
      CommittedForeignTx58 pool token key initial t rss → ∀ k,
      Occupied pool t.1.entry k → Occupied pool t.1.tentative k) :
    (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) paymentNullifier ts).Nodup ∧
    SpentOccupied (Occupied pool) markerKey
      (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) paymentNullifier ts) after := by
  have hMemClass : ∀ t ∈ ts, ∃ rss, TxClassFee58 pool token key initial t rss :=
    forall₂_mem_right hClasses
  apply no_double_spend
    (fun t : ObservedTransaction13 => t.1.before)
    (fun t : ObservedTransaction13 => t.1.after)
    (fun t : ObservedTransaction13 => t.1.committed)
    paymentNullifier (Occupied pool) markerKey ts before after
    (transactions13_to_sequence ts before after hThread)
  · -- S1-pre: discharged from withdrawal_marker_unoccupied_before / withdrawalFee_marker_unoccupied_before
    intro t ht _ n hNull
    obtain ⟨rss, c⟩ := hMemClass t ht
    have hBind := hWithdrawalMarkerKey t rss n hNull
    cases c with
    | old c58 =>
      cases c58 with
      | old c51 =>
        cases c51 with
        | kind x _ _ _ _ _ _ _ =>
          cases x with
          | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
            have hKey := hBind.1 a data slot rent rt rtOut cells lam root ix d top m sys ant facts
            rw [← hKey]
            exact withdrawal_marker_unoccupied_before ant facts hPoolNeSys
          | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
            have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
            have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
            rw [hNone] at hNull; cases hNull
          | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
          | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
            have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
            rw [hNone] at hNull; cases hNull
        | failed _ hF _ _ _ _ =>
          have hNone := hNonWithdrawalNoNullifier t rss (.failed hF)
          rw [hNone] at hNull; cases hNull
        | foreign sys _ _ _ _ _ _ _ _ hFor _ _ _ _ =>
          have hNone := hNonWithdrawalNoNullifier t rss (.foreign sys hFor)
          rw [hNone] at hNull; cases hNull
        | token _ _ _ _ _ _ _ _ _ _ _ _ hNoPool _ _ _ _ _ _ _ _ =>
          have hNone := hNonWithdrawalNoNullifier t rss (.token hNoPool)
          rw [hNone] at hNull; cases hNull
      | checkpoint _ _ _ _ _ _ _ _ _ _ hPoolR hBody _ _ _ _ =>
        have hNone := hNonWithdrawalNoNullifier t rss (.checkpoint (fun r hr ix infos sg b a s body heq =>
          ⟨hPoolR r hr ix infos sg b a s body heq, hBody r hr ix infos sg b a s body heq⟩))
        rw [hNone] at hNull; cases hNull
    | feeKind x _ _ _ _ _ _ _ =>
      cases x with
      | base x49 =>
        cases x49 with
        | withdrawal a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
          have hKey := hBind.1 a data slot rent rt rtOut cells lam root ix d top m sys ant facts
          rw [← hKey]
          exact withdrawal_marker_unoccupied_before ant facts hPoolNeSys
        | existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts =>
          have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.existingSamePage a data rent rt rtOut cells lam root ix d top m sys ant fr facts) trivial)
          rw [hNone] at hNull; cases hNull
        | genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
          have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.genesisProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
          rw [hNone] at hNull; cases hNull
        | rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts =>
          have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.rolloverProgramOwned sys a data rent rt rtOut cells lam root ix d top ant fr facts) trivial)
          rw [hNone] at hNull; cases hNull
        | genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
          have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.genesisSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
          rw [hNone] at hNull; cases hNull
        | rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts =>
          have hNone := hNonWithdrawalNoNullifier t rss (.deposit49 (.rolloverSystemCreated sys a data rent rt rtOut cells lam root ix d top rows ant fr rowS facts) trivial)
          rw [hNone] at hNull; cases hNull
      | withdrawalFee a data slot rent rt rtOut cells lam root ix d top m sys ant facts =>
        have hKey := hBind.2 a data slot rent rt rtOut cells lam root ix d top m sys ant facts
        rw [← hKey]
        exact withdrawalFee_marker_unoccupied_before ant facts hPoolNeSys
  · -- S1-post: nonzero bytes discharged via encoded_marker_nonzero
    intro t ht hComm n hNull
    obtain ⟨rss, c⟩ := hMemClass t ht
    obtain ⟨hOwn, payload, image, hEnc, hBytes⟩ := hWithdrawalMarkerPost t rss c n hComm hNull
    exact ⟨hOwn, encoded_marker_nonzero payload image (t.1.after (markerKey n)).copied_data.deref hEnc hBytes⟩
  · -- S2: preprocessing discharged via occupied_iff_preprocess; entry→tentative split by Pool vs foreign
    intro t ht hComm k hOcc
    obtain ⟨rss, c⟩ := hMemClass t ht
    have hAfterEq : t.1.after = t.1.tentative := by
      unfold Transaction21.after; rw [hComm]; rfl
    rw [hAfterEq]
    cases c with
    | old c58 =>
      cases c58 with
      | old c51 =>
        cases c51 with
        | kind x _ _ _ _ _ _ _ =>
          have hPre : Occupied pool t.1.entry k := by
            cases x with
            | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ sys _ _ facts
            | genesisProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ facts
            | rolloverProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ facts
            | genesisSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
            | rolloverSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
            | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ sys _ facts =>
              exact (occupied_iff_preprocess pool sys t.1 k facts.preprocess
                (hPoolNeSys sys facts.preprocess.1)).mp hOcc
          exact hPoolPreserve t rss (.kind x) k hPre
        | failed _ hF _ _ _ _ =>
          have := hComm.symm.trans hF; cases this
        | foreign sys hC _ _ _ preprocess _ _ _ hFor _ _ _ _ =>
          have hPre := (occupied_iff_preprocess pool sys t.1 k preprocess
            (hPoolNeSys sys preprocess.1)).mp hOcc
          exact hForeignPoolFrame t rss (.foreign hC hFor) k hPre
        | token sys _ _ _ hC _ _ _ preprocess _ _ _ hNoPool _ _ _ _ _ _ _ _ =>
          have hPre := (occupied_iff_preprocess pool sys t.1 k preprocess
            (hPoolNeSys sys preprocess.1)).mp hOcc
          exact hForeignPoolFrame t rss (.token hC hNoPool) k hPre
      | checkpoint sys hC _ _ _ preprocess _ _ _ _ hPoolR hBody _ _ _ _ =>
        have hPre := (occupied_iff_preprocess pool sys t.1 k preprocess
          (hPoolNeSys sys preprocess.1)).mp hOcc
        exact hPoolPreserve t rss (.checkpoint hC (fun r hr ix infos sg b a s body heq =>
          ⟨hPoolR r hr ix infos sg b a s body heq, hBody r hr ix infos sg b a s body heq⟩)) k hPre
    | feeKind x _ _ _ _ _ _ _ =>
      have hPre : Occupied pool t.1.entry k := by
        cases x with
        | base x49 =>
          cases x49 with
          | existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ sys _ _ facts
          | genesisProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ facts
          | rolloverProgramOwned sys _ _ _ _ _ _ _ _ _ _ _ _ _ facts
          | genesisSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
          | rolloverSystemCreated sys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts
          | withdrawal _ _ _ _ _ _ _ _ _ _ _ _ _ sys _ facts =>
            exact (occupied_iff_preprocess pool sys t.1 k facts.preprocess
              (hPoolNeSys sys facts.preprocess.1)).mp hOcc
        | withdrawalFee _ _ _ _ _ _ _ _ _ _ _ _ _ sys _ facts =>
          exact (occupied_iff_preprocess pool sys t.1 k facts.preprocess
            (hPoolNeSys sys facts.preprocess.1)).mp hOcc
      exact hPoolPreserve t rss (.feeKind x) k hPre
  · -- S3: 100% discharged from FailedTransactionRow43 + hPoolNeSys
    intro t ht hUncomm k hOcc
    obtain ⟨rss, c⟩ := hMemClass t ht
    exact txClassFee58_failed_preserves_occupied c hPoolNeSys hUncomm k hOcc

/-- Adding S4 (injectivity of `markerKey`, cryptographic up to collision of
224-bit truncated SHA-256 + `create_with_seed` SHA-256) yields pairwise distinct
marker keys across all committed payments. -/
theorem pool_sequence_marker_keys_nodup_fee58
    {Nullifier : Type}
    (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (paymentNullifier : ObservedTransaction13 → Option Nullifier)
    (markerKey : Nullifier → solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    (hClasses : List.Forall₂ (TxClassFee58 pool token key initial) ts observations)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hWithdrawalMarkerKey : ∀ t rss n, paymentNullifier t = some n →
      (∀ (a : Fin 18 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys,
        AspisRefine.BorrowFix24.WithdrawAntecedent18w pool token a data slot rent rt rtOut cells lam root ix d top m →
        AspisRefine.BorrowFix41.TxFacts41 pool token sys root t rss →
        (a 4).key = markerKey n) ∧
      (∀ (a : Fin 19 → solana_account_info.AccountInfo) data slot rent rt rtOut cells lam root ix d top m sys,
        FeeAntecedent19w pool token a data slot rent rt rtOut cells lam root ix d top m →
        AspisRefine.BorrowFix41.TxFacts41 pool token sys root t rss →
        (a 4).key = markerKey n))
    (hNonWithdrawalNoNullifier : ∀ t rss,
      NonWithdrawalTx58 pool token key initial t rss → paymentNullifier t = none)
    (hWithdrawalMarkerPost : ∀ t rss (_ : TxClassFee58 pool token key initial t rss) n,
      t.1.committed = true → paymentNullifier t = some n →
      (t.1.after (markerKey n)).copied_owner = pool ∧
      ∃ (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
        (image : Array U8 208#usize),
        aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
          .ok (.Ok image) ∧
        (t.1.after (markerKey n)).copied_data.deref.val = image.val)
    (hPoolPreserve : ∀ t rss,
      CommittedPoolTx58 pool token key initial t rss → ∀ k,
      Occupied pool t.1.entry k → Occupied pool t.1.tentative k)
    (hForeignPoolFrame : ∀ t rss,
      CommittedForeignTx58 pool token key initial t rss → ∀ k,
      Occupied pool t.1.entry k → Occupied pool t.1.tentative k)
    (hS4_injective : ∀ n₁ n₂, markerKey n₁ = markerKey n₂ → n₁ = n₂) :
    ((committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) paymentNullifier ts).map markerKey).Nodup := by
  have hNodup := (pool_sequence_no_double_spend_fee58 pool token key initial
    paymentNullifier markerKey ts observations before after hThread hClasses
    hPoolNeSys hWithdrawalMarkerKey hNonWithdrawalNoNullifier hWithdrawalMarkerPost
    hPoolPreserve hForeignPoolFrame).1
  generalize committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) paymentNullifier ts = ns at hNodup ⊢
  induction ns with
  | nil => exact List.nodup_nil
  | cons n ns ih =>
    rw [List.nodup_cons] at hNodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hNodup.2⟩
    intro hMem
    rcases List.mem_map.mp hMem with ⟨m, hm, hEq⟩
    exact hNodup.1 (hS4_injective m n hEq ▸ hm)

#print axioms occupied_iff_preprocess
#print axioms failed_preserves_occupied
#print axioms wire8_nonzero
#print axioms encoded_marker_nonzero
#print axioms zeroed_not_occupied
#print axioms txClassFee58_failed_preserves_occupied
#print axioms withdrawal_marker_unoccupied_before
#print axioms withdrawalFee_marker_unoccupied_before
#print axioms pool_sequence_no_double_spend_fee58
#print axioms pool_sequence_marker_keys_nodup_fee58

end AspisSequenceInvariants.PoolSeq58
end
