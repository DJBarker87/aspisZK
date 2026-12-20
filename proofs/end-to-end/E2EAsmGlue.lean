import E2ECostKBound
import E2ENativeFaithfulJoin
import E2ESplDebitsJoin
import PoolDoubleSpendSeq4
import E2ERequestCodecBridge

/-!
# E2EAsmGlue — end-to-end assembly glue (job asm-glue, items T06, T12, T13)

TARGET: landing branch `codex/landing-hvzk-20261210` (`1fe32599635`) plus `codex/cost-k-20261210`
(`4a3d96876eb`) and `codex/t01-join-20261210` (`3e51f5e15b0`); QUICK prover translation, 32-bit
wasm page; Pool translation `AspisX2`, verifier translation `AspisX1` of the HVZK pin.

Contents (all proved here unless marked PREMISE):

* §A `load_terminal_master_key_bytes`: a successful `load_terminal_inputs_v1` has
  `accounts[0]` whose key serialises to the request's pool bytes (prefix of the M-F1-6 proof of
  `terminal_load_anchor_extract`, without its `EntryData`/`EntryOwner8` premises).
* §B (T12) per-master ledger nullifiers: the projected ledger of master `m` (M-F1-7's
  `projectF16Seq`) has its nullifiers among M-F1-5's `committedNullifiersForMaster pool m`, so
  M-F1-5's multi-master conclusion (not the single-master global `committedNullifiers` nodup, which
  is false for two masters sharing a nullifier) feeds M-F1-7's `hNullifiersNodup`.  Then the
  multi-master campaign union bound: several masters, one extraction event, one `collFound`, one
  `zeroPreFound`, bound UNCHANGED (no factor in the number of masters).
* §C (T13) a collision of the totalised Pool compression `poolCompress` on canonical inputs is a
  collision of `nodeCompress`, hence `GlobalPoseidon2Collision` (the guarantee field of the
  adopted `Poseidon2CR3Bound`).  The assembled bound uses M-F1-6 only through the deterministic
  `checkpoint_tree_sequence_invariant_bound`, so no second Poseidon2 term arises.
* §D (T06) the single transaction class `TxClassE2E` and its projections to `TxClassF16P`
  (M-F1-6, any master), `TxClassDS8` (M-F1-5) and M-F1-9's `RuntimeMultiIxFaithfulTxModel` (native
  vaults); SPL membership is the named PREMISE `SplPoolRootClassified` (owned by job spl-repair).
* §E pointwise containment of the native (M-F1-9) and SPL (M-F1-3) custody-or-debit failure events in
  the single extraction event `rustFails (campaignRuns …)`.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

/-! ## A. Master key bytes of a successful terminal load -/

namespace AspisE2E.AsmGlue.MasterBytes

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisRefine.PoolHash4 AspisRefine.PoolHash27 AspisRefine.PoolHash30
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32
open AspisE2E.CheckpointRoots
open AspisE2E.LeafTreeCore (try_branch_continue_inv from_residual_not_ok)

attribute [local instance] Classical.propDecidable

/-- A successful `load_terminal_inputs_v1` indexes `accounts[0]` and that account's key
serialises (`Pubkey.to_bytes`) to the request's pool bytes.  The proof is the prefix of
`AspisE2E.CheckpointRoots.terminal_load_anchor_extract` up to `validate_request_anchor_extract`;
it needs none of that theorem's `EntryOwner8`/`EntryData`/`PoolBorrowCarried` premises. -/
theorem load_terminal_master_key_bytes
    (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (inputs : pair_forest.TerminalInputsV1)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    ∃ ma : solana_account_info.AccountInfo,
      Slice.index_usize accounts 0#usize = .ok ma ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok (terminalPoolBytes inputs.request) := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r, hr, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf, hcf, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf with
  | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
  | Continue p =>
    rcases p with ⟨reqBytes, hints⟩
    dsimp only at hLoad
    obtain ⟨r1, hr1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    obtain ⟨cf1, hcf1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases cf1 with
    | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
    | Continue req =>
      dsimp only at hLoad
      obtain ⟨bEmpty, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      cases bEmpty with
      | true => simp only [↓reduceIte] at hLoad; cases Result.ok_injective hLoad
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hLoad
        obtain ⟨ma, hMa, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        split at hLoad
        · cases Result.ok_injective hLoad
        · obtain ⟨ca, hCa, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          split at hLoad
          · cases Result.ok_injective hLoad
          · obtain ⟨la, hLa, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            obtain ⟨r2, hr2, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            obtain ⟨cf2, hcf2, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            cases cf2 with
            | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
            | Continue mst =>
              dsimp only at hLoad
              obtain ⟨r3, hr3, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              obtain ⟨cf3, hcf3, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              cases cf3 with
              | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
              | Continue ckp =>
                dsimp only at hLoad
                have hDecCk : pair_forest.decode_terminal_checkpoint_box_v1 pool ma.key ca = .ok (.Ok ckp) := by
                  rw [← try_branch_continue_inv r3 ckp hcf3]; exact hr3
                obtain ⟨nul, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨r4, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨r5, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                obtain ⟨cf4, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                cases cf4 with
                | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
                | Continue ol =>
                  dsimp only at hLoad
                  obtain ⟨r6, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                  obtain ⟨cf5, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                  cases cf5 with
                  | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
                  | Continue ln =>
                    dsimp only at hLoad
                    obtain ⟨r7, hr7, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                    obtain ⟨cf6, hcf6, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                    cases cf6 with
                    | Break res => exact False.elim (from_residual_not_ok _ res inputs hLoad)
                    | Continue u7 =>
                      dsimp only at hLoad
                      have hVal : pair_forest.validate_pair_forest_request_accounts_v1 pool ma ca la mst ckp ln req = .ok (.Ok ()) := by
                        rw [← try_branch_continue_inv r7 u7 hcf6]; exact hr7
                      obtain ⟨hRootEq, hSeqEq, hMasterEq, hToB⟩ :=
                        validate_request_anchor_extract pool ma ca la mst ckp ln req hVal
                      have hInpEq : inputs.request = req ∧ inputs.checkpoint = ckp := by
                        cases hp : req.public with
                        | PrivateTransfer pt =>
                          rw [hp] at hLoad; dsimp only at hLoad
                          obtain ⟨⟨feeAmt, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                          obtain ⟨vl, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                          split at hLoad
                          · cases Result.ok_injective hLoad
                          · split at hLoad
                            · have hOk := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                              subst hOk; exact ⟨rfl, rfl⟩
                            · split at hLoad
                              · cases Result.ok_injective hLoad
                              · split at hLoad
                                · cases Result.ok_injective hLoad
                                · have hOk := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                                  subst hOk; exact ⟨rfl, rfl⟩
                        | Withdrawal wdr =>
                          rw [hp] at hLoad; dsimp only at hLoad
                          obtain ⟨⟨feeAmt, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                          obtain ⟨vl, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                          split at hLoad
                          · cases Result.ok_injective hLoad
                          · have hOk := core.result.Result.Ok.inj (Result.ok_injective hLoad)
                            subst hOk; exact ⟨rfl, rfl⟩
                      rw [hInpEq.1]
                      exact ⟨ma, hMa, hToB⟩
end AspisE2E.AsmGlue.MasterBytes

/-! ## B. T12: per-master ledger nullifiers, multi-master union bound -/

namespace AspisE2E.AsmGlue

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisSequenceInvariants.Multi
open AspisR1
open AspisE2E.MerkleForest AspisE2E.UtxoConservation AspisE2E.PoolPoseidonBridge
open AspisE2E.PoolDecodeCanon
open AspisE2E.CheckpointRoots AspisE2E.F16BoundCorollary
open AspisE2E.PoolLedgerRefinement
open AspisE2E.CampaignConservation
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound

attribute [local instance] Classical.propDecidable

/-- `Pubkey.to_bytes` is injective under the adopted row `poolPubkeyBytes` (same proof as
`AspisSequenceInvariants.MultiFrame9.pubkey_to_bytes_inj`, restated to avoid importing that module). -/
theorem key_eq_of_to_bytes
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    {m₁ m₂ : solana_pubkey.Pubkey} {b : Array U8 32#usize}
    (h1 : solana_pubkey.Pubkey.to_bytes m₁ = .ok b)
    (h2 : solana_pubkey.Pubkey.to_bytes m₂ = .ok b) : m₁ = m₂ := by
  have hn1 := bytesRow.1 m₁ b h1
  have hn2 := bytesRow.1 m₂ b h2
  exact Result.ok_injective (hn1.symm.trans hn2)

private theorem flatMap_sublist_of_pointwise' {α β : Type} (f g : α → List β) (l : List α)
    (h : ∀ x ∈ l, (f x).Sublist (g x)) :
    (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact List.Sublist.append (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem filterMap_range_getElem?' {α : Type} (l : List α) :
    (List.range l.length).filterMap (fun k => l[k]?) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.getElem?_cons_zero, List.filterMap_map]
    congr 1

private theorem flatMap_range_sublist_flatMap' {α β : Type} (l : List α) (f : Nat → List β)
    (g : α → List β) (hfg : ∀ (k : Nat) (hk : k < l.length), (f k).Sublist (g (l[k]'hk))) :
    ((List.range l.length).flatMap f).Sublist (l.flatMap g) := by
  have hMap := filterMap_range_getElem?' l
  have hRight : l.flatMap g = (List.range l.length).flatMap
      (fun k => match l[k]? with | some x => g x | none => []) := by
    conv_lhs => rw [← hMap]
    clear hfg f hMap
    induction (List.range l.length) with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      cases l[k]? with
      | none => simpa using ih
      | some x => simp [ih]
  rw [hRight]
  apply flatMap_sublist_of_pointwise'
  intro k hk
  rw [List.mem_range] at hk
  rw [List.getElem?_eq_getElem hk]
  exact hfg k hk

/-- Per root: the nullifier events of master `master`'s projected ledger are the root's
M-F1-5 per-master nullifier (`rootNullifierForMaster`).  The terminal case uses
`load_terminal_master_key_bytes` and the adopted `poolPubkeyBytes` row: a terminal whose request
names `masterBytes = to_bytes master` has `accounts[0].key = master`. -/
theorem rootEvents_nullifiers_sublist_forMaster
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hMB : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (i j : Nat) (r : Execution21) :
    ((rootEvents pool master masterBytes ckAt i j r).filterMap LedgerEvent.nullifier?).Sublist
      ((AspisSequenceInvariants.PoolSeq4.rootNullifierForMaster pool master r).toList.map
        digest12ToM31) := by
  unfold rootEvents
  rw [List.filterMap_append]
  have hCkNil : ((ckAt i j).map (fun ll => LedgerEvent.checkpoint (fun l => (ll l).map digest12ToM31))).filterMap
      LedgerEvent.nullifier? = [] := by
    induction (ckAt i j) with
    | nil => rfl
    | cons _ _ _ => simp [LedgerEvent.nullifier?]
  rw [hCkNil, List.append_nil]
  cases r with
  | atom _ _ => simp [rootToEvent]
  | seq _ _ => simp [rootToEvent]
  | call ix infos sg b a ok body =>
    unfold rootToEvent
    by_cases hP : ix.program_id = pool
    · simp only [hP, ↓reduceIte]
      by_cases hDep : RootDepositWitness pool master infos ix.data.slice
      · simp only [hDep, ↓reduceDIte, Option.toList_some, List.filterMap_cons,
          LedgerEvent.nullifier?, List.filterMap_nil]
        exact List.nil_sublist _
      · simp only [hDep, ↓reduceDIte]
        by_cases hTerm : RootTerminalWitness pool masterBytes infos ix.data.slice
        · simp only [hTerm, ↓reduceDIte, Option.toList_some, List.filterMap_cons,
            LedgerEvent.nullifier?, List.filterMap_nil]
          have hSpec := Classical.choose_spec (Classical.choose_spec hTerm)
          obtain ⟨ma, hIdx, hToB⟩ := AspisE2E.AsmGlue.MasterBytes.load_terminal_master_key_bytes
            pool infos ix.data.slice _ hSpec.1
          rw [hSpec.2.2] at hToB
          have hKey : ma.key = master := key_eq_of_to_bytes bytesRow hToB hMB
          have hRN := AspisSequenceInvariants.PoolSeq4.rootNullifierForMaster_of_call
            (sg := sg) (b := b) (a := a) (s := ok) (body := body) hP hIdx hKey hSpec.1 hSpec.2.1
          rw [hRN, terminalInputsToPublic_nullifier hSpec.2.1]
          exact List.Sublist.refl _
        · simp only [hTerm, ↓reduceDIte, Option.toList_none, List.filterMap_nil]
          exact List.nil_sublist _
    · simp only [hP, ↓reduceIte, Option.toList_none, List.filterMap_nil]
      exact List.nil_sublist _

/-- The nullifiers of master `master`'s projected ledger form a sublist of M-F1-5's
`committedNullifiersForMaster pool master ts` (mapped to M31 digests). -/
theorem ledgerNullifiers_sublist_forMaster
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hMB : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) :
    (ledgerNullifiers (projectTxSeq pool master masterBytes ckAt ts)).Sublist
      ((AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master ts).map
        digest12ToM31) := by
  unfold ledgerNullifiers projectTxSeq AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
    committedNullifiersMulti
  rw [List.filterMap_flatMap, List.map_flatMap]
  apply flatMap_range_sublist_flatMap' ts
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  dsimp only
  unfold txEvents
  by_cases hc : (ts[i]'hi).1.committed = true
  · simp only [hc, ↓reduceIte, rootsNullifiers, List.filterMap_flatMap]
    have hMapF : ((ts[i]'hi).1.instructions.filterMap
          (AspisSequenceInvariants.PoolSeq4.rootNullifierForMaster pool master)).map digest12ToM31 =
        (ts[i]'hi).1.instructions.flatMap (fun r =>
          (AspisSequenceInvariants.PoolSeq4.rootNullifierForMaster pool master r).toList.map
            digest12ToM31) := by
      induction (ts[i]'hi).1.instructions with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.filterMap_cons, List.flatMap_cons]
        cases AspisSequenceInvariants.PoolSeq4.rootNullifierForMaster pool master r with
        | none => simpa using ih
        | some n => simp [ih]
    rw [hMapF]
    apply flatMap_range_sublist_flatMap' (ts[i]'hi).1.instructions
    intro j hj
    rw [List.getElem?_eq_getElem hj]
    exact rootEvents_nullifiers_sublist_forMaster pool master masterBytes bytesRow hMB ckAt i j _
  · simp [hc]

/-- Every per-master committed nullifier is canonical (it is a successful terminal load's
request nullifier). -/
theorem committedNullifiersForMaster_canon {pool master : solana_pubkey.Pubkey}
    {ts : List ObservedTransaction13} {n : Digest12}
    (hn : n ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master ts) :
    CanonicalWords11 n := by
  unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster committedNullifiersMulti at hn
  rw [List.mem_flatMap] at hn
  obtain ⟨t, _, ht⟩ := hn
  by_cases hc : t.1.committed = true
  · simp only [hc, ↓reduceIte, rootsNullifiers, List.mem_filterMap] at ht
    obtain ⟨r, _, hr⟩ := ht
    cases r with
    | atom _ _ =>
      simp [AspisSequenceInvariants.PoolSeq4.rootNullifierForMaster,
        AspisSequenceInvariants.PoolSeq4.rootMasterNullifier] at hr
    | seq _ _ =>
      simp [AspisSequenceInvariants.PoolSeq4.rootNullifierForMaster,
        AspisSequenceInvariants.PoolSeq4.rootMasterNullifier] at hr
    | call ix infos sg b a s body =>
      obtain ⟨_, ⟨_, inputs, _, _, hLoad, hNull⟩, _⟩ :=
        AspisSequenceInvariants.PoolSeq4.rootNullifierForMaster_some_inv hr
      exact (load_terminal_inputs_nullifier_canon hLoad hNull).1
  · simp [hc] at ht

/-- **T12, per-master `hNullifiersNodup`.**  M-F1-5's per-master conclusion
`(committedNullifiersForMaster pool master ts).Nodup` gives nodup nullifiers on master `master`'s
projected ledger.  Replaces `pool_nullifiers_nodup_refines`, whose premise
`(committedNullifiers pool ts).Nodup` (all masters together) does not follow from M-F1-5 once a
sequence touches two masters. -/
theorem pool_nullifiers_nodup_refines_forMaster
    (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hMB : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13)
    (hF15 : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master ts).Nodup) :
    (ledgerNullifiers (projectTxSeq pool master masterBytes ckAt ts)).Nodup := by
  have hMapNodup : ((AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master ts).map
      digest12ToM31).Nodup := by
    rw [List.nodup_map_iff_inj_on hF15]
    intro a ha b hb hEq
    exact digest12ToM31_inj (committedNullifiersForMaster_canon ha)
      (committedNullifiersForMaster_canon hb) hEq
  exact hMapNodup.sublist (ledgerNullifiers_sublist_forMaster pool master masterBytes bytesRow hMB ckAt ts)

theorem committedNullifiersForMaster_append (pool master : solana_pubkey.Pubkey)
    (pre suf : List ObservedTransaction13) :
    AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master (pre ++ suf) =
      AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master pre ++
      AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master suf := by
  unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster committedNullifiersMulti
  rw [List.flatMap_append]

/-- Per-master nodup passes to a suffix (a master's own sequence starts at its `initialize`). -/
theorem nodup_forMaster_suffix (pool master : solana_pubkey.Pubkey)
    (pre suf : List ObservedTransaction13)
    (h : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master (pre ++ suf)).Nodup) :
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master suf).Nodup := by
  rw [committedNullifiersForMaster_append] at h
  exact h.of_append_right

/-- `pool_ledger_refinement_to_conservation` with M-F1-5's per-master nodup in place of the
all-master nodup.  `bytesRow` and `hMasterBytes` are fields of `F16SequenceHyps`; no premise is
added. -/
theorem pool_ledger_refinement_to_conservation_forMaster
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (hF15m : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool master
      (initTx :: rest)).Nodup)
    (hF16 : F16SequenceHyps pool token system master masterBytes cellBytes cellLamports initTx rest before after)
    (extW : Nat → Option SpendWitness)
    (hSpendValid : ∀ (i : Nat) (hi : i < (projectF16Seq hF16).length)
        (laneId : Fin 8) (pub : R0P.Public M31),
      (projectF16Seq hF16)[i]'hi = .terminal laneId pub →
      ∃ w, extW i = some w ∧ SpendRelationCore pub w) :
    let events := projectF16Seq hF16
    (totalWithdrawn events + totalFees events + unspentValue events extW = totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events + unspentDistinctValue events extW ≤ totalDeposited events ∧
     totalWithdrawn events + totalFees events ≤ totalDeposited events) ∨
    SeqPoseidon2Collision events extW ∨
    SeqNoteCommitmentZeroPreimage events extW := by
  let events := projectF16Seq hF16
  have hHyp : LedgerHypotheses events extW := {
    hSpendValid := hSpendValid
    hNullifiersNodup := pool_nullifiers_nodup_refines_forMaster pool master masterBytes hF16.bytesRow
      hF16.hMasterBytes (f16CheckpointTable hF16) (initTx :: rest) hF15m
    hAuthenticAnchors := pool_authentic_anchors_refines hChunks hF16
  }
  exact utxo_conservation_dichotomy_split events extW hHyp

/-- One Pool master's ledger in the end-to-end game: its own sequence (from its `initialize`
transaction on), the M-F1-6 premises for that sequence at every oracle, and the extracted witness
map for its terminal events (indexed by position in this master's ledger).  `extW` is a projection
of the ONE campaign extractor run (`coins`), not an extra extractor. -/
structure MasterLedger (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) where
  master : solana_pubkey.Pubkey
  masterBytes : Array U8 32#usize
  initTx : (Bytes → State) → ObservedTransaction13
  rest : (Bytes → State) → List ObservedTransaction13
  before : (Bytes → State) → PhysicalAccountState
  after : (Bytes → State) → PhysicalAccountState
  hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
    (initTx H) (rest H) (before H) (after H)
  extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness

/-- The projected ledger of one master at oracle `H` (M-F1-7's `projectF16Seq`). -/
def MasterLedger.events {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedger pool token system cellBytes cellLamports) (H : Bytes → State) :
    List LedgerEvent :=
  projectF16Seq (L.hF16 H)

/-- **T12: several masters, union bound unchanged.**  For any finite list of masters, the event
"some debit is not backed, or SOME master's ledger violates value conservation" has mass at most
`Pr[BadExtract] + epsP2Coll (Q_P + 8064 k) + epsZeroPreimage (Q_P + 8064 k)`, the same bound as for
one master (`m_f1_7_campaign_conservation_relative`).  The reason: every master's conservation
failure lies, pointwise, in the same three events (one extraction failure event of the one
campaign, one collision event and one zero-preimage event of the one reduction, whose query count
`Q_P_tot` already covers the whole campaign).  No term is multiplied by the number of masters. -/
theorem campaign_conservation_multi_master_relative
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (masters : List (MasterLedger pool token system cellBytes cellLamports))
    (hF15 : ∀ L ∈ masters, ∀ H,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool L.master
        (L.initTx H :: L.rest H)).Nodup)
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : ∀ L ∈ masters, SpendExtractionCoversTerminals_HVZK BadExtract L.events L.extW)
    (Q_P k Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ L ∈ masters, ∀ H coins,
      SeqPoseidon2Collision (L.events H) (L.extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ L ∈ masters, ∀ H coins,
      SeqNoteCommitmentZeroPreimage (L.events H) (L.extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins) ≤
      campaignMass S g BadExtract +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hCost : ExtractorPoseidon2QueryCostBound_HVZK Q_P k Q_P_tot := hAcct.bound hChunks
  have hSub : ∀ H coins,
      (¬ DebitsBacked H coins ∨ ∃ L ∈ masters, utxoConservationBad L.events L.extW H coins) →
      (BadExtract H coins ∨ collFound (H, coins)) ∨ zeroPreFound (H, coins) := by
    intro H coins hBad
    by_cases hExt : BadExtract H coins
    · exact Or.inl (Or.inl hExt)
    · rcases hBad with hNoDeb | ⟨L, hL, hConsBad⟩
      · exact False.elim (hNoDeb (hDebitsCovers H coins hExt))
      · rcases pool_ledger_refinement_to_conservation_forMaster hChunks (hF15 L hL H) (L.hF16 H)
            (L.extW H coins) (hSpendCovers L hL H coins hExt) with ⟨_, hLe1, hLe2, _⟩ | hColl | hZero
        · exfalso
          dsimp only [utxoConservationBad, MasterLedger.events] at hConsBad
          rcases hConsBad with hGt1 | hGt2 <;> omega
        · exact Or.inl (Or.inr (hReduceColl L hL H coins hColl))
        · exact Or.inr (hReduceZero L hL H coins hZero)
  have h1 := campaignMass_mono S g hSub
  have h2 := campaignMass_union_le S g
    (fun H coins => BadExtract H coins ∨ collFound (H, coins))
    (fun H coins => zeroPreFound (H, coins))
  have h3 := campaignMass_union_le S g BadExtract (fun H coins => collFound (H, coins))
  have hCollLe : campaignMass S g (fun H coins => collFound (H, coins)) ≤ epsP2Coll (Q_P + 8064 * k) :=
    le_trans hP2Coll.2.2 (epsP2Coll_mono hCost)
  have hZeroLe : campaignMass S g (fun H coins => zeroPreFound (H, coins)) ≤
      epsZeroPreimage (Q_P + 8064 * k) :=
    le_trans hZeroPre.2.2 (epsZeroPreimage_mono hCost)
  linarith

/-! ## C. T13: the M-F1-6 compression collision on canonical words is an M-F1-7 collision -/

/-- On canonical words the two copies of the Pool compression (M-F1-6 `ForestBase.poolCompress`,
M-F1-7 `PoolPoseidonBridge.poolCompress`) agree: both return the output of
`pool_v1_tree_parent`. -/
theorem forestBase_poolCompress_eq_of_canonical (l r : Digest12)
    (hl : CanonicalWords11 l) (hr : CanonicalWords11 r) :
    AspisE2E.ForestBase.poolCompress l r = AspisE2E.PoolPoseidonBridge.poolCompress l r := by
  have h1 := (AspisE2E.ForestBase.poolCompress_spec l r hl hr).1
  have h2 := (AspisE2E.PoolPoseidonBridge.poolCompress_spec l r hl hr).1
  exact Result.ok_injective (h1.symm.trans h2)

/-- A collision of M-F1-6's Pool compression whose four inputs are canonical words. -/
def CanonicalPoolCompressCollision : Prop :=
  ∃ a b c d : Digest12,
    CanonicalWords11 a ∧ CanonicalWords11 b ∧ CanonicalWords11 c ∧ CanonicalWords11 d ∧
    (a ≠ c ∨ b ≠ d) ∧ AspisE2E.ForestBase.poolCompress a b = AspisE2E.ForestBase.poolCompress c d

/-- **T13.**  A canonical collision of M-F1-6's `poolCompress` is a collision of M-F1-7's
`nodeCompress` (the M31 image of the same Poseidon2 compression, `poolCompress_toM31`). -/
theorem canonicalPoolCompressCollision_nodeCompress (h : CanonicalPoolCompressCollision) :
    HasCompressionCollision nodeCompress := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hne, heq⟩ := h
  rw [forestBase_poolCompress_eq_of_canonical a b ha hb,
    forestBase_poolCompress_eq_of_canonical c d hc hd] at heq
  have h1 := poolCompress_toM31 a b ha hb
  have h2 := poolCompress_toM31 c d hc hd
  refine ⟨digest12ToM31 a, digest12ToM31 b, digest12ToM31 c, digest12ToM31 d, ?_, ?_⟩
  · rcases hne with h | h
    · exact Or.inl (fun hx => h (digest12ToM31_inj ha hc hx))
    · exact Or.inr (fun hx => h (digest12ToM31_inj hb hd hx))
  · rw [← h1, ← h2, heq]

/-- **T13, event form.**  Any experiment event that yields a canonical M-F1-6 collision yields
`GlobalPoseidon2Collision`, the event the adopted `Poseidon2CR3Bound` guards (its second field). -/
theorem canonicalPoolCompressCollision_global {Ω : Type} (E16 : Ω → Prop)
    (hE : ∀ ω, E16 ω → CanonicalPoolCompressCollision) :
    ∀ ω, E16 ω → GlobalPoseidon2Collision :=
  fun ω h => Or.inl (canonicalPoolCompressCollision_nodeCompress (hE ω h))

end AspisE2E.AsmGlue

/-! ## D. T06: the single transaction class `TxClassE2E` and its projections -/

namespace AspisE2E.AsmGlue.Class

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisRefine.PoolHash4 AspisRefine.PoolHash27 AspisRefine.PoolHash30
open AspisE2E.MerkleForest AspisE2E.PoolDispatch32
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisSequenceInvariants.CarriedBorrow (TerminalCreationCopyVisible)

attribute [local instance] Classical.propDecidable

/-! ### D.1 The structural predicates of M-F1-6 and M-F1-5 coincide -/

theorem treeEndpoints_f16_to_ds (e : Execution21)
    (h : AspisE2E.ForestBase.TreeEndpoints e) : AspisSequenceInvariants.PoolSeq4.TreeEndpoints e := by
  induction e with
  | atom b a => simp only [AspisSequenceInvariants.PoolSeq4.TreeEndpoints]
  | call ix infos sg b a ok body ih =>
    simp only [AspisE2E.ForestBase.TreeEndpoints] at h
    simp only [AspisSequenceInvariants.PoolSeq4.TreeEndpoints]
    exact ⟨h.1, h.2.1, ih h.2.2⟩
  | seq x y ihx ihy =>
    simp only [AspisE2E.ForestBase.TreeEndpoints] at h
    simp only [AspisSequenceInvariants.PoolSeq4.TreeEndpoints]
    exact ⟨h.1, ihx h.2.1, ihy h.2.2⟩

theorem atomPoolOwnerWrite_f16_to_ds (pool : solana_pubkey.Pubkey) (e : Execution21) :
    ∀ cur, AspisE2E.ForestBase.AtomPoolOwnerWrite pool cur e →
      AspisSequenceInvariants.PoolSeq4.AtomPoolOwnerWrite pool cur e := by
  induction e with
  | atom b a =>
    intro cur h
    simp only [AspisE2E.ForestBase.AtomPoolOwnerWrite] at h
    simp only [AspisSequenceInvariants.PoolSeq4.AtomPoolOwnerWrite]
    exact h
  | call ix infos sg b a ok body ih =>
    intro cur h
    simp only [AspisE2E.ForestBase.AtomPoolOwnerWrite] at h
    simp only [AspisSequenceInvariants.PoolSeq4.AtomPoolOwnerWrite]
    exact ih _ h
  | seq x y ihx ihy =>
    intro cur h
    simp only [AspisE2E.ForestBase.AtomPoolOwnerWrite] at h
    simp only [AspisSequenceInvariants.PoolSeq4.AtomPoolOwnerWrite]
    exact ⟨ihx cur h.1, ihy cur h.2⟩

theorem nestedPoolGate_f16_to_ds (pool : solana_pubkey.Pubkey) (e : Execution21)
    (h : AspisE2E.ForestBase.NestedPoolGate pool e) :
    AspisSequenceInvariants.PoolSeq4.NestedPoolGate7 pool e := by
  induction e with
  | atom b a => simp only [AspisSequenceInvariants.PoolSeq4.NestedPoolGate7]
  | call ix infos sg b a ok body ih =>
    simp only [AspisE2E.ForestBase.NestedPoolGate] at h
    simp only [AspisSequenceInvariants.PoolSeq4.NestedPoolGate7]
    exact ⟨h.1, ih h.2⟩
  | seq x y ihx ihy =>
    simp only [AspisE2E.ForestBase.NestedPoolGate] at h
    simp only [AspisSequenceInvariants.PoolSeq4.NestedPoolGate7]
    exact ⟨ihx h.1, ihy h.2⟩

/-! ### D.2 The class -/

/-- Per-root class of the end-to-end game.  Every field is a field of M-F1-6's `RootClassF16P` or of
M-F1-5's `RootClassDS8`, stated ONCE:

* Pool root: per-invocation `env`, `RootSuccess`, `PoolRootEntrypointF16` (adopted
  `RuntimeFaithfulPool33`, `EntryData`, `EntryLamports`, `EntryOwner8`, open `hProc` (C1) and
  `WriteLogInBounds32` (C4)), M-F1-6's `TerminalRootAppendSound` (open, for the root's own
  `env`; filtered by the request's pool bytes, so quantifying over `masterBytes` constrains only
  terminals of the master the request names), and M-F1-5's `TerminalCreationCopyVisible` for the
  root's own accounts and data.
* Non-Pool root: `AllCallsSucceeded`, `TreeEndpoints`, adopted `AtomPoolOwnerWrite`, open
  `ForeignZeroAssignAtom` (M-F1-6), `NestedPoolGate` (adopted `RuntimePoolNestedOutcome15At7`). -/
inductive RootClassE2E
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState) :
    Execution21 → Prop where
  | poolRoot (env : InvocationSyscalls7) (root : Execution21)
      (hSucc : root.RootSuccess)
      (hEp : PoolRootEntrypointF16 env pool cellBytes cellLamports u s v w lamportPost root)
      (hAppend : ∀ masterBytes : Array U8 32#usize, TerminalRootAppendSound env pool masterBytes root)
      (hCreateVis : ∀ (ix : solana_instruction.Instruction)
        (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
        (b a : PhysicalAccountState) (ok : Bool) (body : Execution21),
        root = .call ix infos sg b a ok body →
        ∀ rent, env.rent = .ok (.Ok rent) →
        TerminalCreationCopyVisible createExecute u s v w root.pre pool infos ix.data.slice rent ()) :
      RootClassE2E pool cellBytes cellLamports createExecute u s v w lamportPost root
  | nonPoolRoot
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hNe : ix.program_id ≠ pool)
      (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
      (hEp : AspisE2E.ForestBase.TreeEndpoints (.call ix infos sg b a ok body))
      (hAtom : AspisE2E.ForestBase.AtomPoolOwnerWrite pool ix.program_id body)
      (hZero : AspisE2E.ForestBase.ForeignZeroAssignAtom pool ix.program_id body)
      (hGate : AspisE2E.ForestBase.NestedPoolGate pool body) :
      RootClassE2E pool cellBytes cellLamports createExecute u s v w lamportPost
        (.call ix infos sg b a ok body)

/-- The Pool-and-runtime part of the end-to-end transaction class (any number of roots, any
masters, any order; failed transactions under adopted `FailedTransactionRow43`). -/
inductive TxClassSharedE2E
    (pool sys : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (t : ObservedTransaction13) : Prop where
  | committed
      (hCommitted : t.1.committed = true)
      (hPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys t.1)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.after)
      (hRoots : ∀ r ∈ t.1.instructions,
        RootClassE2E pool cellBytes cellLamports createExecute u s v w lamportPost r)
  | failed
      (hFailed : t.1.committed = false)
      (hRow : FailedTransactionRow43 sys t.1)

/-! ### D.3 Projections -/

theorem RootClassE2E.toF16
    {pool : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (h : RootClassE2E pool cellBytes cellLamports createExecute u s v w lamportPost r)
    (masterBytes : Array U8 32#usize) :
    RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
      pool cellBytes cellLamports u s v w lamportPost r := by
  cases h with
  | poolRoot env _ hSucc hEp hAppend _ =>
    exact RootClassF16P.poolRoot env _ hSucc hEp (hAppend masterBytes)
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact RootClassF16P.nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate

/-- **T06, projection to M-F1-6** (`TxClassF16P` with M-F1-6's terminal-append extra, for any
master). -/
theorem TxClassSharedE2E.toF16
    {pool sys : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (h : TxClassSharedE2E pool sys cellBytes cellLamports createExecute u s v w lamportPost t)
    (masterBytes : Array U8 32#usize) :
    TxClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
      pool sys cellBytes cellLamports u s v w lamportPost t := by
  cases h with
  | committed hC hPre hThread hRoots =>
    exact TxClassF16P.committed hC hPre hThread (fun r hr => (hRoots r hr).toF16 masterBytes)
  | failed hF hRow => exact TxClassF16P.failed hF hRow

theorem RootClassE2E.rootSuccess
    {pool : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (h : RootClassE2E pool cellBytes cellLamports createExecute u s v w lamportPost r) :
    r.RootSuccess := by
  cases h with
  | poolRoot _ _ hSucc _ _ _ => exact hSucc
  | nonPoolRoot ix infos sg b a ok body _ hAll _ _ _ _ =>
    exact AspisE2E.ForestBase.rootSuccess_of_allCalls_call hAll

theorem RootClassE2E.toDS8
    {pool : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {r : Execution21}
    (h : RootClassE2E pool cellBytes cellLamports createExecute u s v w lamportPost r) :
    AspisSequenceInvariants.PoolSeq4.RootClassDS8 pool cellBytes cellLamports createExecute
      u s v w lamportPost r := by
  cases h with
  | poolRoot env root hSucc hEp hAppend hCreateVis =>
    cases hEp with
    | mk ix infos sg b a ok body hEq hProg hProc hFaith hBounds hEO hED hEL =>
      exact AspisSequenceInvariants.PoolSeq4.RootClassDS8.poolRoot
        (AspisSequenceInvariants.PoolSeq4.PoolRootEntrypoint8.mk ix infos sg b a ok body env
          hEq hProg hEO hED hEL (hCreateVis ix infos sg b a ok body hEq) hProc hFaith)
  | nonPoolRoot ix infos sg b a ok body hNe hAll hEp hAtom hZero hGate =>
    exact AspisSequenceInvariants.PoolSeq4.RootClassDS8.nonPoolRoot ix infos sg b a ok body rfl hNe
      (treeEndpoints_f16_to_ds _ hEp) (atomPoolOwnerWrite_f16_to_ds pool body _ hAtom)
      (nestedPoolGate_f16_to_ds pool body hGate)

theorem thread_tentative_of_committed {t : ObservedTransaction13} (hC : t.1.committed = true)
    (h : Thread21 t.1.instructions t.1.entry t.1.after) :
    Thread21 t.1.instructions t.1.entry t.1.tentative := by
  have hAfter : t.1.after = t.1.tentative := by simp [Transaction21.after, hC]
  rw [hAfter] at h
  exact h

/-- **T06, projection to M-F1-5** (`TxClassDS8`, multi-master). -/
theorem TxClassSharedE2E.toDS8
    {pool sys : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (hSys : solana_sdk_ids.system_program.id = .ok sys)
    (h : TxClassSharedE2E pool sys cellBytes cellLamports createExecute u s v w lamportPost t) :
    AspisSequenceInvariants.PoolSeq4.TxClassDS8 pool cellBytes cellLamports createExecute
      u s v w lamportPost t := by
  cases h with
  | committed hC hPre hThread hRoots =>
    exact AspisSequenceInvariants.PoolSeq4.TxClassDS8.committed sys hC hPre
      (thread_tentative_of_committed hC hThread)
      (fun e he => (hRoots e he).rootSuccess) (fun e he => (hRoots e he).toDS8)
  | failed hF hRow => exact AspisSequenceInvariants.PoolSeq4.TxClassDS8.failed sys hSys hF hRow

/-- Thread of a committed transaction in M-F1-9's form (`entry → tentative`). -/
theorem TxClassSharedE2E.thread
    {pool sys : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {t : ObservedTransaction13}
    (h : TxClassSharedE2E pool sys cellBytes cellLamports createExecute u s v w lamportPost t) :
    t.1.committed = true → Thread21 t.1.instructions t.1.entry t.1.tentative := by
  intro hC
  cases h with
  | committed _ _ hThread _ => exact thread_tentative_of_committed hC hThread
  | failed hF _ => rw [hF] at hC; cases hC

/-- M-F1-6's class fields of `F16SequenceHyps` from the shared class: the tail roots of the
`initialize` transaction. -/
theorem f16_init_tail_roots_of_e2e
    {pool sys : solana_pubkey.Pubkey} {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState} {initTx : ObservedTransaction13}
    {initRoot : Execution21} {initTail : List Execution21}
    (hInsts : initTx.1.instructions = initRoot :: initTail)
    (h : TxClassSharedE2E pool sys cellBytes cellLamports createExecute u s v w lamportPost initTx)
    (hC : initTx.1.committed = true) (masterBytes : Array U8 32#usize) :
    ∀ r ∈ initTail, RootClassF16P (fun env r' => TerminalRootAppendSound env pool masterBytes r')
      pool cellBytes cellLamports u s v w lamportPost r := by
  intro r hr
  cases h with
  | committed _ _ _ hRoots =>
    exact (hRoots r (by rw [hInsts]; exact List.mem_cons_of_mem _ hr)).toF16 masterBytes
  | failed hF _ => rw [hF] at hC; cases hC

end AspisE2E.AsmGlue.Class

/-! ## E. Native (M-F1-9) and SPL (M-F1-3) failure events inside the one extraction event -/

namespace AspisE2E.AsmGlue.Custody

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix18 AspisRefine.BorrowFix24 AspisRefine.BorrowFix25
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.BorrowFix49 AspisRefine.BorrowFix51 AspisRefine.BorrowFix58
open AspisRefine.Fee27 AspisRefine.FeeL1
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.NativeSol
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Extension
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.SplHost AspisE2E.SplJoin
open AspisE2E.Exhaustiveness AspisE2E.FaithfulJoin

attribute [local instance] Classical.propDecidable

theorem shadow_reply_eq'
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

/-- M-F1-3's campaign runs are M-F1-7/cost-k's `campaignRunsV` (same definition, restated there
without the import). -/
theorem campaignRuns_eq_V (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State) :
    AspisE2E.NativeJoin.campaignRuns D d adv k H = AspisE2E.CostK.campaignRunsV D d adv k H := rfl

/-! ### E.1 Native vaults (M-F1-9) -/

structure NativeVaultSpec where
  vaultKey : solana_pubkey.Pubkey
  rentMin : Nat

/-- M-F1-9's per-transaction runtime model for one native vault WITHOUT its `Thread21` field,
which the shared class `TxClassSharedE2E` already states (`TxClassSharedE2E.thread`). -/
structure NativeVaultIxModelE2E (H : Bytes → State)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (runs : List (Submission Bytes State EntryContext Bool)) : Prop where
  hRollback : RuntimeAbortedRollback vaultKey t
  hPreprocess : t.1.committed = true → t.1.entry vaultKey = t.1.before vaultKey
  hIxs : t.1.committed = true →
    ∀ e ∈ t.1.instructions, RuntimeMultiIxFaithfulIxModel H program_id vaultKey rentMin e runs

/-- **T06, projection to M-F1-9** (native vault runtime model). -/
theorem NativeVaultIxModelE2E.toRuntime {H : Bytes → State}
    {program_id vaultKey : solana_pubkey.Pubkey} {rentMin : Nat}
    {t : ObservedTransaction13} {runs : List (Submission Bytes State EntryContext Bool)}
    (hN : NativeVaultIxModelE2E H program_id vaultKey rentMin t runs)
    (hThread : t.1.committed = true → Thread21 t.1.instructions t.1.entry t.1.tentative) :
    RuntimeMultiIxFaithfulTxModel H program_id vaultKey rentMin t runs :=
  { hRollback := hN.hRollback, hPreprocess := hN.hPreprocess, hThread := hThread, hIxs := hN.hIxs }

/-- Native-vault failure event of the end-to-end game (M-F1-9's `e2eNativeMultiIxDebitsBad` with the
per-instruction deltas existentially classified instead of chosen): no classification of the
sequence's vault deltas both conserves the vault and backs every debit by an accepted proof with a
valid extracted witness. -/
def NativeVaultBadE2E (D : LiteralByteProtocol.Decoder) (d : Input)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ¬ ∃ ixDeltas : List (List (Nat × Nat)),
      List.Forall₂ (fun t ds => VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin
        t ds (campaignRuns D d adv k H)) (ts H) ixDeltas ∧
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey
        (ixDeltas.map fun ds => (sumDeposited ds, sumWithdrawn ds)) (before H) (after H) ∧
      NativeAdditiveSolvencyConclusion vaultKey ixDeltas.flatten (before H) (after H) ∧
      ∀ dw ∈ ixDeltas.flatten,
        dw.2 = 0 ∨ ∃ r ∈ campaignRuns D d adv k H, NativeDebitBackedByWitness D d dw.2 r coins

/-- Pointwise: the native failure event lies inside `rustFails` (M-F1-9's argument, per sample). -/
theorem native_bad_imp_rustFails (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat) (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (hInitShape : NativeVaultShape program_id (before H vaultKey))
    (hInitRent : rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : Transactions13 (ts H) (before H) (after H))
    (hRt : ∀ t ∈ ts H,
      RuntimeMultiIxFaithfulTxModel H program_id vaultKey rentMin t (campaignRuns D d adv k H)) :
    NativeVaultBadE2E D d program_id vaultKey rentMin adv k ts before after H coins →
      AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
  intro hBad
  by_contra hNo
  apply hBad
  obtain ⟨ixDs, hCls, hShape, hRent, hMap, hFlat⟩ :=
    multiIx33_seq_exhaust_and_solvency H program_id vaultKey rentMin hRentPos (ts H)
      (campaignRuns D d adv k H) (before H) (after H) hInitShape hInitRent hThread hRt
  exact ⟨ixDs, hCls, hShape, hRent, hMap, hFlat,
    multiIx33_flatten_debits_backed ContractAny
      (fun r hr => shadow_reply_eq' _ _ adv H k [] [] [] r hr) hNo hCls⟩

/-! ### E.2 SPL vaults (M-F1-3; class exhaustiveness owned by job spl-repair) -/

/-- **NAMED PREMISE (owned by job spl-repair; TODO[T07])**: SPL class membership of the sequence,
in the form M-F1-3's SPL headline takes it (`SplCampaignAligned`: each transaction paired with one
campaign run and classified by `OracleSplTxClass`).  No exhaustiveness theorem exists for SPL
(assembly C8); this is NOT derived from `TxClassE2E`. -/
def SplPoolRootClassified (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (H : Bytes → State) (pool token key : solana_pubkey.Pubkey)
    (initial : AspisX2.account_write.AccountCopyV1)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (runs : List (Submission Bytes State EntryContext Bool)) : Prop :=
  SplCampaignAligned dc lc cells lamports H pool token key initial ts observations runs

/-- Pointwise: the SPL failure event lies inside `rustFails` (M-F1-3's argument, per sample). -/
theorem spl_bad_imp_rustFails (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : (Bytes → State) → AspisX2.account_write.AccountCopyV1)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (hInit : Initial11 token mint pda (initial H))
    (hStart : before H key = initial H)
    (hThread : Transactions13 (ts H) (before H) (after H))
    (hAligned : SplPoolRootClassified dc lc cells lamports H pool token key (initial H)
      (ts H) (observations H) (campaignRuns D d adv k H)) :
    e2eSplDebitsBad D d pool token key adv k observations before after H coins →
      AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins := by
  intro hBad
  by_contra hNo
  apply hBad
  refine ⟨oracle_spl_sequence_solvency hInit hStart hThread hAligned, ?_⟩
  exact forall₂_spl_backed_of_aligned hAligned fun t rss r hrMem hCls =>
    oracle_spl_step_backed_of_not_rustFails D d ContractAny dc lc cells lamports H
      pool token key (initial H) t rss (campaignRuns D d adv k H) r coins hrMem
      (shadow_reply_eq' _ _ adv H k [] [] [] r hrMem) hNo hCls

end AspisE2E.AsmGlue.Custody

/-! ## D.4 The class `TxClassE2E` (shared part plus every native vault's runtime model) -/

namespace AspisE2E.AsmGlue

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortStoredExperimentC4
open AspisRefine AspisRefine.Stage2
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody

/-- **T06: the single transaction class of the end-to-end game.**  `shared` carries every Pool and
runtime premise of M-F1-5 and M-F1-6 once (`TxClassSharedE2E`); `native` carries, for every native
vault of the game, M-F1-9's per-instruction runtime model minus the thread (stated once in
`shared`).  SPL membership is NOT a field: it stays the named premise `SplPoolRootClassified`
(TODO[T07], job spl-repair). -/
structure TxClassE2E (H : Bytes → State) (pool sys : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (natives : List NativeVaultSpec)
    (runs : List (Submission Bytes State EntryContext Bool))
    (t : ObservedTransaction13) : Prop where
  shared : TxClassSharedE2E pool sys cellBytes cellLamports createExecute u s v w lamportPost t
  native : ∀ nv ∈ natives, NativeVaultIxModelE2E H pool nv.vaultKey nv.rentMin t runs

/-- **T06, projection to M-F1-9** through the shared thread. -/
theorem TxClassE2E.toRuntime {H : Bytes → State} {pool sys : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {createExecute : SignedCopyOneSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : AspisRefine.NativeSol.TransferLamportsPostState}
    {natives : List NativeVaultSpec} {runs : List (Submission Bytes State EntryContext Bool)}
    {t : ObservedTransaction13}
    (h : TxClassE2E H pool sys cellBytes cellLamports createExecute u s v w lamportPost natives runs t)
    (nv : NativeVaultSpec) (hnv : nv ∈ natives) :
    AspisE2E.FaithfulJoin.RuntimeMultiIxFaithfulTxModel H pool nv.vaultKey nv.rentMin t runs :=
  (h.native nv hnv).toRuntime h.shared.thread

end AspisE2E.AsmGlue
