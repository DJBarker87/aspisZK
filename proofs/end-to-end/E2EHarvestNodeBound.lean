import E2EHarvestNodeLedger
import E2EHarvestDichotomy

/-! Committed Pool roots charged by account zero. The physical query cap remains separate. -/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.HarvestCache
open AspisX2 Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.State.Fold8 AspisE2E.F16BoundCorollary.PortS AspisE2E.HarvestTransport
open AspisE2E.UtxoConservation AspisE2E.PoolLedgerRefinement
open AspisE2E.PoolLedgerRefinement.PortS AspisE2E.PortH AspisE2E.OracleRow
open AspisE2E.F16BoundCorollary AspisE2E.LeafTreeCore
variable {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}

def roots (t : ObservedTransaction13) : List Execution21 :=
  if t.1.committed then t.1.instructions else []

private theorem filterMap_range_getElem? {α : Type} (xs : List α) :
    (List.range xs.length).filterMap (fun k => xs[k]?) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.getElem?_cons_zero, List.filterMap_map]
    congr 1

private theorem flatMap_range_getElem? {α β : Type} (xs : List α) (f : α → List β) :
    (List.range xs.length).flatMap (fun k => match xs[k]? with
      | some x => f x
      | none => []) = xs.flatMap f := by
  conv_rhs => rw [← filterMap_range_getElem? xs]
  induction List.range xs.length with
  | nil => rfl
  | cons k ks ih =>
    cases h : xs[k]? <;> simp [h, ih]

theorem stripped_count (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (hMB : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes) (ts : List ObservedTransaction13) (ckAt : Table) :
    (strip (projectTxSeq pool master masterBytes ckAt ts)).length ≤ billed pool master ts := by
  rw [strip_project pool master masterBytes ckAt (fun _ _ => [])]
  have hTx (i : Nat) (t : ObservedTransaction13) :
      txEvents pool master masterBytes (fun _ _ => []) i t =
        (roots t).flatMap (fun r => (rootToEvent pool master masterBytes r).toList) := by
    by_cases hc : t.1.committed = true
    · simp only [txEvents, roots, hc, ↓reduceIte]
      refine (congrArg (fun f => (List.range t.1.instructions.length).flatMap f)
        (funext fun j => ?_)).trans
        (flatMap_range_getElem? t.1.instructions
          (fun r => (rootToEvent pool master masterBytes r).toList))
      cases t.1.instructions[j]? <;> simp [rootEvents]
    · simp [txEvents, roots, hc]
  have hProject : projectTxSeq pool master masterBytes (fun _ _ => []) ts =
      (ts.flatMap roots).flatMap (fun r => (rootToEvent pool master masterBytes r).toList) := by
    unfold projectTxSeq
    rw [List.flatMap_assoc]
    refine (congrArg (fun f => (List.range ts.length).flatMap f)
      (funext fun i => ?_)).trans
      (flatMap_range_getElem? ts
        (fun t => (roots t).flatMap (fun r => (rootToEvent pool master masterBytes r).toList)))
    cases ts[i]? <;> simp [hTx]
  rw [hProject]
  have sub (rs : List Execution21) :
      (strip (rs.flatMap fun r => (rootToEvent pool master masterBytes r).toList)).length ≤ (rs.filter (owned pool master)).length := by
    induction rs with
    | nil => exact Nat.le_refl _
    | cons r rs ih =>
      have head : (strip (rootToEvent pool master masterBytes r).toList).length ≤ 1 := by
        cases rootToEvent pool master masterBytes r with
        | none => exact Nat.zero_le _
        | some e => cases e <;> simp [strip, keep]
      unfold strip at *
      rw [List.flatMap_cons, List.flatMap_append, List.length_append, List.filter_cons]
      by_cases ho : owned pool master r
      · rw [if_pos ho, List.length_cons]
        omega
      · have he : rootToEvent pool master masterBytes r = none := by
          by_contra hh
          exact ho (projected_owned bytesRow hMB hh)
        simp only [if_neg ho, he, Option.toList_none, List.flatMap_nil, List.length_nil,
          Nat.zero_add]
        exact ih
  exact sub (ts.flatMap roots)

open AspisRefine.Pool AspisRefine.Pool.Combined30 AspisRefine.Pool.Logged28 AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.BorrowFix6Corrected
theorem replay_nodes
    {sp : TerminalSpec} {cellBytes cellLamports}
    {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
    {before after}
    (h : F16SequenceHypsSZ sp pool token system master masterBytes cellBytes cellLamports initTx rest before after)
    (w : Option LedgerEvent → Option SpendWitness)
    (ok : ∀ i (hi : i < (replayLedger sp h).length) l pub,
      (replayLedger sp h)[i]'hi = .terminal l pub →
      ∃ v, w (replayLedger sp h)[i]? = some v ∧ SpendRelationCore pub v) :
    ∃ evs : List (LeafEventProvenanceBoundS (sp := sp) pool master masterBytes (initTx :: rest)),
      InOrder sp pool master masterBytes (committedRoots (initTx :: rest)) (evs.map LeafEventProvenanceBoundS.ev) ∧
      let v := runP (compressionProgram (replayLedger sp h) w (evs.map LeafEventProvenanceBoundS.ev))
      v.1.length ≤ 1 + 53 * AspisE2E.HarvestCache.billed pool master (initTx :: rest) ∧
      (∀ x y, v.2 = some (x,y) → Collision x y) ∧
      (SeqNodeCompressCollision (replayLedger sp h) (fun i => w (replayLedger sp h)[i]?) →
        ∃ x y, v.2 = some (x,y) ∧ Collision x y) := by
  obtain ⟨evs, order, table⟩ := replayTable_ordered h
  obtain ⟨cost, sound, complete⟩ := node_finder (pool := pool) (master := master)
    (mb := masterBytes) (ts := initTx :: rest) table w (replayLedger sp h) rfl ok
  refine ⟨evs, order, cost.trans ?_, sound, complete⟩
  have length : (strip (replayLedger sp h)).length ≤ AspisE2E.HarvestCache.billed pool master (initTx :: rest) :=
    stripped_count (pool := pool) (master := master) (masterBytes := masterBytes)
      h.bytesRow h.hMasterBytes (initTx :: rest) (replayTable sp h)
  have hi : owned pool master h.initRoot := by
    rw [h.hInitEq]
    simp only [owned, decide_eq_true_eq]
    exact (show h.initIx.program_id = pool ∧
      ∃ a0, Slice.index_usize h.initInfos 0#usize = .ok a0 ∧ a0.key = master from
      ⟨h.hInitProg, h.hInitMasterKey⟩)
  have count : billed pool master (initTx :: rest) =
      (h.initTail.filter (owned pool master)).length + 1 + billed pool master rest := by
    simp [billed, committedRoots, h.hInitCommitted, h.hInitInsts, hi, Nat.add_assoc, Nat.add_comm]
  omega

#print axioms stripped_count
#print axioms replay_nodes
end AspisE2E.HarvestCache
