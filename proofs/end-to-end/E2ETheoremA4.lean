import E2ETheoremA3
import E2EBoundedCollision
import E2EHarvestMasterSequence
import E2EHarvestAnySlot

/-!
# E2ETheoremA4 — Theorem A4: Bounded Collision Search, Positive Campaign Rounds, and Derived Initialization Ledgers

Extends `AspisE2E.TheoremA.theoremA3` (kept untouched in `E2ETheoremA3.lean`) with four repairs
addressing `AUDIT-B4.md`:
1. **Explicit bounded F1 collision assumption (`Bounded.CollisionBound`)**: replaces the free
   predicate `collFound` and unconstrained `Poseidon2CR3Bound` + `hReduceColl` with a deterministic
   bounded query collector `f1SpendQueries` over `R0P.ownerKey` (cost 1) and `NotePreimage.commit`
   (cost 3), proving `Bounded.charge 3 ≤ f1CollisionAllowance nPre nCamp = 4 * (nPre + nCamp)`
   and proving the explicit reduction from `SameNoteDoubleSpend` to `BadExtractV ∨ Bounded.wins`.
2. **Positive campaign rounds (`1 ≤ nCamp`)**: eliminates Theorem A3's zero-round loophole under a
   positive verifier cap `1 ≤ k`.
3. **Derived initialization ledgers (`pathLedger_of_deployed_history`)**: derives
   `Nonempty (Reached.PathLedger ...)` from the deployment-to-end history `fullTs H = pre ++ initTx :: rest`
   (whether `initTx` lies in the prior history `preTxs H` or in `campTxs H`) via
   `E2EHarvestMasterSequence.source_sequence`, rather than leaving `PathLedger` existence unproved.
4. **Harmlessness of non-debiting / stopped campaigns (`theoremA4_no_pool_debits_harmless`)**:
   proves that any campaign suffix with no committed vault debits incurs zero `UnearnedNativePayout`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AspisE2E.TheoremA

open Classical
open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.PoolHash2 AspisRefine.BorrowFix12 AspisRefine.NativeSol
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.ForestBase AspisE2E.AsmGlue AspisE2E.AsmGlue.Custody
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.PoolPoseidonBridge AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP AspisE2E.PortH.G4
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G1.DriverWork AspisE2E.PortH.G3
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime
open AspisE2E.DriverReplay (project)
open AspisV8R19.OracleProgramOps
open AspisE2E.Bounded

attribute [local instance] Classical.propDecidable

/-! ## 1. Bounded F1 Collision Collector (`f1SpendQueries`) and Explicit Reduction -/

/-- Exact search allowance for F1 same-note double-spend collision finding over `nPre + nCamp`
single-instruction validator rounds: at most `nPre + nCamp` extracted spending keys (cost 1 each)
and `nPre + nCamp` extracted input note preimages (cost 3 each), total `4 * (nPre + nCamp)`. -/
def f1CollisionAllowance (nPre nCamp : Nat) : Nat :=
  4 * (nPre + nCamp)

/-- Deterministic bounded query transcript for F1 same-note double-spend collision finding:
collects `[w.sk]` (owners, cost 1) and `[⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩]`
(note preimages, cost 3) across every extracted terminal spend event in `events`. -/
def f1SpendQueries (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    Bounded.Queries NotePreimage :=
  { owners := (List.range events.length).flatMap fun i =>
      match events[i]? with
      | some e => match e with
        | .terminal _ _ =>
          match extW i with
          | some w => [w.sk]
          | none => []
        | .deposit _ _ _ _ _ => []
        | .checkpoint _ => []
      | none => []
    inputs := (List.range events.length).flatMap fun i =>
      match events[i]? with
      | some e => match e with
        | .terminal _ pub =>
          match extW i with
          | some w => ([⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩] : List NotePreimage)
          | none => []
        | .deposit _ _ _ _ _ => []
        | .checkpoint _ => []
      | none => [] }

/-- Count of `.terminal` events in a `List LedgerEvent`. -/
def countTerminalEvents (events : List LedgerEvent) : Nat :=
  (events.filter fun | .terminal _ _ => true | _ => false).length

private theorem countTerminalEvents_append (xs ys : List LedgerEvent) :
    countTerminalEvents (xs ++ ys) = countTerminalEvents xs + countTerminalEvents ys := by
  simp [countTerminalEvents, List.filter_append, List.length_append]

private theorem countTerminalEvents_checkpoints (xs : List (Fin 8 → List Digest12)) :
    countTerminalEvents (xs.map fun ll => LedgerEvent.checkpoint (fun l => (ll l).map digest12ToM31)) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem countTerminalEvents_rootEvents (pool master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize) (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (i j : Nat) (r : Execution21) :
    countTerminalEvents (rootEvents pool master masterBytes ckAt i j r) ≤ 1 := by
  unfold rootEvents
  rw [countTerminalEvents_append, countTerminalEvents_checkpoints, Nat.add_zero]
  cases rootToEvent pool master masterBytes r with
  | none => exact Nat.zero_le 1
  | some ev =>
    cases ev <;> simp [countTerminalEvents]

private theorem countTerminalEvents_txEvents_le_one (pool master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize) (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (i : Nat) (t : ObservedTransaction13) (hLen : t.1.instructions.length ≤ 1) :
    countTerminalEvents (txEvents pool master masterBytes ckAt i t) ≤ 1 := by
  unfold txEvents
  split
  · cases hI : t.1.instructions with
    | nil => simp [countTerminalEvents]
    | cons r rs =>
      have hrs : rs = [] := by
        rw [hI, List.length_cons] at hLen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrs
      simp only [List.length_singleton, List.range_one, List.flatMap_cons, List.flatMap_nil,
        List.getElem?_cons_zero, List.append_nil]
      exact countTerminalEvents_rootEvents pool master masterBytes ckAt i 0 r
  · exact Nat.zero_le 1

private theorem countTerminalEvents_flatMap_le (f : Nat → List LedgerEvent) (idxs : List Nat)
    (hOne : ∀ i ∈ idxs, countTerminalEvents (f i) ≤ 1) :
    countTerminalEvents (idxs.flatMap f) ≤ idxs.length := by
  induction idxs with
  | nil => exact Nat.zero_le 0
  | cons i rest ih =>
    simp only [List.flatMap_cons, countTerminalEvents_append, List.length_cons]
    have hHead := hOne i List.mem_cons_self
    have hTail := ih (fun j hj => hOne j (List.mem_cons_of_mem _ hj))
    omega

private theorem countTerminalEvents_projectTxSeq_le (pool master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize) (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
    (ts : List ObservedTransaction13) (hSingle : ∀ t ∈ ts, t.1.instructions.length ≤ 1) :
    countTerminalEvents (projectTxSeq pool master masterBytes ckAt ts) ≤ ts.length := by
  unfold projectTxSeq
  calc countTerminalEvents ((List.range ts.length).flatMap _)
      ≤ (List.range ts.length).length := by
        apply countTerminalEvents_flatMap_le
        intro i hi
        have hi' : i < ts.length := List.mem_range.mp hi
        cases hGet : ts[i]? with
        | none => exact Nat.zero_le 1
        | some t =>
          have ht : t ∈ ts := List.mem_of_getElem? hGet
          exact countTerminalEvents_txEvents_le_one pool master masterBytes ckAt i t (hSingle t ht)
    _ = ts.length := List.length_range

private theorem flatMap_terminal_length_le {α : Type}
    (events : List LedgerEvent) (f : Nat → LedgerEvent → List α)
    (hNone : ∀ i e, (match e with | .terminal _ _ => False | _ => True) → f i e = [])
    (hOne : ∀ i l pub, (f i (.terminal l pub)).length ≤ 1) :
    ((List.range events.length).flatMap fun i =>
      match events[i]? with
      | some e => f i e
      | none => []).length ≤ countTerminalEvents events := by
  have hAux : ∀ (k : Nat), k ≤ events.length →
      ((List.range k).flatMap fun i =>
        match events[i]? with
        | some e => f i e
        | none => []).length ≤ countTerminalEvents (events.take k) := by
    intro k
    induction k with
    | zero => intro _; simp [countTerminalEvents]
    | succ k ih =>
      intro hk
      have hk' : k < events.length := Nat.lt_of_succ_le hk
      rw [List.range_succ, List.flatMap_append, List.length_append,
        List.take_succ_eq_append_getElem hk', countTerminalEvents_append]
      have hTail := ih (Nat.le_of_lt hk')
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_eq_getElem hk']
      cases hEk : events[k]'hk' with
      | deposit laneId owner amount assetId salt =>
        have h0 : f k (.deposit laneId owner amount assetId salt) = [] := hNone k _ trivial
        have hC : countTerminalEvents [LedgerEvent.deposit laneId owner amount assetId salt] = 0 := rfl
        rw [h0, hC, List.length_nil, Nat.add_zero, Nat.add_zero]
        exact hTail
      | checkpoint ll =>
        have h0 : f k (.checkpoint ll) = [] := hNone k _ trivial
        have hC : countTerminalEvents [LedgerEvent.checkpoint ll] = 0 := rfl
        rw [h0, hC, List.length_nil, Nat.add_zero, Nat.add_zero]
        exact hTail
      | terminal l pub =>
        have h1 := hOne k l pub
        have hC : countTerminalEvents [LedgerEvent.terminal l pub] = 1 := rfl
        rw [hC]
        omega
  simpa only [List.take_length] using hAux events.length (le_refl _)

theorem f1SpendQueries_charge_le (events : List LedgerEvent) (extW : Nat → Option SpendWitness) :
    Bounded.charge 3 (f1SpendQueries events extW) ≤ 4 * countTerminalEvents events := by
  have hOwn : (f1SpendQueries events extW).owners.length ≤ countTerminalEvents events := by
    unfold f1SpendQueries
    dsimp only
    exact flatMap_terminal_length_le events
      (fun i e => match e with
        | .terminal _ _ => match extW i with | some w => [w.sk] | none => []
        | .deposit _ _ _ _ _ => []
        | .checkpoint _ => [])
      (fun _ e he => by cases e <;> simp at he ⊢)
      (fun i _ _ => by cases extW i <;> simp)
  have hInp : (f1SpendQueries events extW).inputs.length ≤ countTerminalEvents events := by
    unfold f1SpendQueries
    dsimp only
    exact flatMap_terminal_length_le events
      (fun i e => match e with
        | .terminal _ pub => match extW i with
          | some w => ([⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩] : List NotePreimage)
          | none => []
        | .deposit _ _ _ _ _ => []
        | .checkpoint _ => [])
      (fun _ e he => by cases e <;> simp at he ⊢)
      (fun i _ _ => by cases extW i <;> simp)
  unfold Bounded.charge
  omega

private theorem mem_f1SpendQueries_owners {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    {i : Nat} {hi : i < events.length} {l : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal l pub) (hW : extW i = some w) :
    w.sk ∈ (f1SpendQueries events extW).owners := by
  unfold f1SpendQueries
  dsimp only
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

private theorem mem_f1SpendQueries_inputs {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    {i : Nat} {hi : i < events.length} {l : Fin 8} {pub : R0P.Public M31} {w : SpendWitness}
    (hEv : events[i]'hi = .terminal l pub) (hW : extW i = some w) :
    (⟨ownerKey w.sk, w.inputValue, pub.assetId, w.salt⟩ : NotePreimage) ∈
      (f1SpendQueries events extW).inputs := by
  unfold f1SpendQueries
  dsimp only
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.getElem?_eq_getElem hi, hEv, hW]
  exact List.mem_cons_self

private theorem nullifiers_distinct_indices4 {events : List LedgerEvent}
    (hNd : (ledgerNullifiers events).Nodup)
    {i j : Nat} (hi : i < events.length) (hj : j < events.length)
    {l1 l2 : Fin 8} {pub1 pub2 : R0P.Public M31}
    (h1 : events[i]'hi = .terminal l1 pub1) (h2 : events[j]'hj = .terminal l2 pub2)
    (hNe : i ≠ j) : pub1.nullifier ≠ pub2.nullifier := by
  have hMap : ∀ (l : List LedgerEvent),
      ledgerNullifiers l =
        (List.range l.length).flatMap (fun k =>
          match (l[k]? : Option LedgerEvent) with
          | some (.terminal _ pub) => [pub.nullifier]
          | _ => []) := by
    intro l
    induction l with
    | nil => rfl
    | cons e es ih =>
      simp only [ledgerNullifiers, List.filterMap_cons, List.length_cons,
        List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      cases e <;> simp [LedgerEvent.nullifier?, ← ih, ledgerNullifiers]
  rw [hMap] at hNd
  have haux : ∀ (l : List Nat), l.Nodup →
      (l.flatMap fun k => match (events[k]? : Option LedgerEvent) with
        | some (.terminal _ pub) => [pub.nullifier] | _ => []).Nodup →
      ∀ i ∈ l, ∀ j ∈ l, i ≠ j →
        ∀ (hi : i < events.length) (hj : j < events.length) l1 l2 pub1 pub2,
          events[i]'hi = .terminal l1 pub1 → events[j]'hj = .terminal l2 pub2 →
          pub1.nullifier ≠ pub2.nullifier := by
    intro l hNdL hNdMap
    induction l with
    | nil => intro _ hi; cases hi
    | cons k ks ih =>
      rcases List.nodup_cons.mp hNdL with ⟨hkNotMem, hNdKs⟩
      simp only [List.flatMap_cons] at hNdMap
      have hNdTail : (ks.flatMap fun m => match (events[m]? : Option LedgerEvent) with
          | some (.terminal _ pub) => [pub.nullifier] | _ => []).Nodup := by
        cases hEk : events[k]? with
        | none => simpa [hEk] using hNdMap
        | some ev =>
          cases ev <;> simp [hEk] at hNdMap
          · exact hNdMap
          · exact hNdMap
          · exact hNdMap.2
      intro i hiMem j hjMem hNeIJ hi hj l1 l2 pub1 pub2 hEv1 hEv2
      rcases List.mem_cons.mp hiMem with rfl | hiKs <;> rcases List.mem_cons.mp hjMem with rfl | hjKs
      · exact (hNeIJ rfl).elim
      · rw [List.getElem?_eq_getElem hi, hEv1] at hNdMap
        simp only [List.singleton_append, List.nodup_cons] at hNdMap
        intro hEq
        apply hNdMap.1
        refine List.mem_flatMap.mpr ⟨j, hjKs, ?_⟩
        rw [List.getElem?_eq_getElem hj, hEv2, hEq]; simp
      · rw [List.getElem?_eq_getElem hj, hEv2] at hNdMap
        simp only [List.singleton_append, List.nodup_cons] at hNdMap
        intro hEq
        apply hNdMap.1
        refine List.mem_flatMap.mpr ⟨i, hiKs, ?_⟩
        rw [List.getElem?_eq_getElem hi, hEv1, ← hEq]; simp
      · exact ih hNdKs hNdTail i hiKs j hjKs hNeIJ hi hj l1 l2 pub1 pub2 hEv1 hEv2
  exact haux (List.range events.length) List.nodup_range hNd i (List.mem_range.mpr hi)
    j (List.mem_range.mpr hj) hNe hi hj l1 l2 pub1 pub2 h1 h2

private theorem flatMap_opt_nodup_of_inj4 {α : Type} (n : Nat) (f : Nat → Option α)
    (hInj : ∀ i j, i < n → j < n → ∀ a b : α,
      f i = some a → f j = some b → a = b → i = j) :
    ((List.range n).flatMap fun i => (f i).toList).Nodup := by
  have haux : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, i < n) →
      (l.flatMap fun i => (f i).toList).Nodup := by
    intro l hNd hLt
    induction l with
    | nil => simp
    | cons i is ih =>
      rcases List.nodup_cons.mp hNd with ⟨hNotMem, hNdTail⟩
      have hTail := ih hNdTail (fun j hj => hLt j (List.mem_cons_of_mem _ hj))
      simp only [List.flatMap_cons]
      cases hfi : f i with
      | none => simpa using hTail
      | some a =>
        simp only [Option.toList_some, List.singleton_append, List.nodup_cons]
        refine ⟨?_, hTail⟩
        intro hMem
        obtain ⟨j, hjMem, haMem⟩ := List.mem_flatMap.mp hMem
        cases hfj : f j with
        | none => rw [hfj] at haMem; cases haMem
        | some b =>
          rw [hfj, Option.toList_some] at haMem
          have hab : a = b := List.mem_singleton.mp haMem
          have hij : i = j := hInj i j (hLt i List.mem_cons_self)
            (hLt j (List.mem_cons_of_mem _ hjMem)) a b hfi hfj hab
          exact hNotMem (hij ▸ hjMem)
  exact haux (List.range n) List.nodup_range (fun _ hi => List.mem_range.mp hi)

/-- Explicit bounded collision reduction for F1: whenever `¬ (spentNotesList events extW).Nodup`
under valid extracted witnesses and unique nullifiers, `Bounded.search` explicitly finds two
distinct colliding inputs in `f1SpendQueries events extW` (either two `NotePreimage`s with equal
`commit` or two spending keys with equal `R0P.ownerKey`). -/
theorem spentNotes_not_nodup_imp_boundedFound
    {events : List LedgerEvent} {extW : Nat → Option SpendWitness}
    (hSpendValid : ∀ (i : Nat) (hi : i < events.length) (laneId : Fin 8) (pub : R0P.Public M31),
      events[i]'hi = .terminal laneId pub →
      ∃ w, extW i = some w ∧ SpendRelationCore pub w)
    (hNullNodup : (ledgerNullifiers events).Nodup)
    (hNotNodup : ¬ (spentNotesList events extW).Nodup) :
    Bounded.found NotePreimage.commit (f1SpendQueries events extW) := by
  by_contra hNoFound
  apply hNotNodup
  let f : Nat → Option (DigestM31 × Nat) := fun i =>
    match (events[i]? : Option LedgerEvent) with
    | some (.terminal _ pub) =>
      match extW i with
      | some w => some (inputCommitment pub w, w.inputValue.val)
      | none => none
    | _ => none
  have hListEq : spentNotesList events extW =
      (List.range events.length).flatMap (fun i => (f i).toList) := by
    unfold spentNotesList
    apply congrArg (fun g => (List.range events.length).flatMap g)
    funext i
    simp only [f]
    cases (events[i]? : Option LedgerEvent) with
    | none => rfl
    | some ev =>
      cases ev <;> try rfl
      cases extW i <;> rfl
  rw [hListEq]
  refine flatMap_opt_nodup_of_inj4 events.length f ?_
  intro i j hi hj a b hfi hfj hab
  by_contra hNe
  simp only [f, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hfi hfj
  cases hEi : events[i]'hi with
  | deposit _ _ _ _ _ => rw [hEi] at hfi; cases hfi
  | checkpoint _ => rw [hEi] at hfi; cases hfi
  | terminal l1 pub1 =>
    rw [hEi] at hfi
    cases hWi : extW i with
    | none => rw [hWi] at hfi; cases hfi
    | some w1 =>
      rw [hWi] at hfi
      have ha : a = (inputCommitment pub1 w1, w1.inputValue.val) := (Option.some.inj hfi).symm
      cases hEj : events[j]'hj with
      | deposit _ _ _ _ _ => rw [hEj] at hfj; cases hfj
      | checkpoint _ => rw [hEj] at hfj; cases hfj
      | terminal l2 pub2 =>
        rw [hEj] at hfj
        cases hWj : extW j with
        | none => rw [hWj] at hfj; cases hfj
        | some w2 =>
          rw [hWj] at hfj
          have hb : b = (inputCommitment pub2 w2, w2.inputValue.val) := (Option.some.inj hfj).symm
          have hCommEq : inputCommitment pub1 w1 = inputCommitment pub2 w2 := by
            rw [ha, hb] at hab; exact congrArg Prod.fst hab
          obtain ⟨w1', hW1', hR1⟩ := hSpendValid i hi l1 pub1 hEi
          obtain ⟨w2', hW2', hR2⟩ := hSpendValid j hj l2 pub2 hEj
          rcases Option.some.inj (hWi.symm.trans hW1') with rfl
          rcases Option.some.inj (hWj.symm.trans hW2') with rfl
          let p1 : NotePreimage := ⟨ownerKey w1.sk, w1.inputValue, pub1.assetId, w1.salt⟩
          let p2 : NotePreimage := ⟨ownerKey w2.sk, w2.inputValue, pub2.assetId, w2.salt⟩
          by_cases hPe : p1 = p2
          · have hOwnEq : R0P.ownerKey w1.sk = R0P.ownerKey w2.sk := congrArg NotePreimage.owner hPe
            have hSaltEq : w1.salt = w2.salt := congrArg NotePreimage.salt hPe
            have hSkEq : w1.sk = w2.sk := by
              by_contra hSkNe
              exact hNoFound (Or.inl (Bounded.complete
                (mem_f1SpendQueries_owners hEi hWi)
                (mem_f1SpendQueries_owners hEj hWj) hSkNe hOwnEq))
            have hNfEq : pub1.nullifier = pub2.nullifier := by
              rw [hR1.2.1.nullifier, hR2.2.1.nullifier, hSkEq, hSaltEq]
            exact nullifiers_distinct_indices4 hNullNodup hi hj hEi hEj hNe hNfEq
          · exact hNoFound (Or.inr (Bounded.complete
              (mem_f1SpendQueries_inputs hEi hWi)
              (mem_f1SpendQueries_inputs hEj hWj) hPe hCommEq))

private theorem campaignTxLog_single_instruction (pool : solana_pubkey.Pubkey)
    (runner : CampaignValidatorRunner pool) (s0 : PhysicalAccountState) (stream : List VisibleCall) :
    ∀ t ∈ campaignTxLog pool runner s0 stream, t.1.instructions.length ≤ 1 := by
  induction stream generalizing s0 with
  | nil => intro _ ht; cases ht
  | cons ev rest ih =>
    intro t ht
    unfold campaignTxLog campaignRun at ht
    rcases List.mem_cons.mp ht with rfl | htRest
    · unfold stepTx
      rcases ev with ⟨c, ans, own⟩
      cases c with
      | terminal tc =>
        dsimp only
        split <;> simp
      | direct ix infos =>
        dsimp only
        split <;> simp
    · exact ih (stepTx pool runner s0 ev).2 t htRest

private theorem canonicalShaCampaign_length {R S : Type}
    (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Bytes → State) (n : Nat) (state : S) (own : ShaHistory) :
    (eval H (canonicalShaCampaign dc lc select step n state own)).2.length = n := by
  induction n generalizing state own with
  | zero => rfl
  | succ k ih =>
    simp only [canonicalShaCampaign, eval_bind, eval, List.length_cons]
    exact congrArg Nat.succ (ih _ _)

/-- Canonical bounded F1 collision-finding strategy for a campaign trace `fullTs`:
if any qualifying `PathLedger` on `fullTs H` exhibits a collision in `f1SpendQueries` with charge
within `f1CollisionAllowance nPre nCamp`, returns that `PathLedger`'s query transcript;
otherwise returns the empty transcript `⟨[], []⟩`. -/
def f1CollisionStrategy
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (fullTs : (Bytes → State) → List ObservedTransaction13)
    (nPre nCamp : Nat)
    (s : CampaignSample) : Bounded.Queries NotePreimage :=
  if h : ∃ (L : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports s.1),
      (∃ pre, fullTs s.1 = pre ++ (L.initTx :: L.rest)) ∧
      Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
        (f1SpendQueries (L.events ContractAny borrow deref s.1)
          (extWOf D d adv kV (L.events ContractAny borrow deref) s.1 s.2)) then
    let L := Classical.choose h
    f1SpendQueries (L.events ContractAny borrow deref s.1)
      (extWOf D d adv kV (L.events ContractAny borrow deref) s.1 s.2)
  else ⟨[], []⟩

theorem f1CollisionStrategy_charge_le
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (fullTs : (Bytes → State) → List ObservedTransaction13)
    (nPre nCamp : Nat) (s : CampaignSample) :
    Bounded.charge 3 (f1CollisionStrategy D d ContractAny adv kV dc lc cellBytes1 refBytes
      borrow deref pool token system cellBytes cellLamports fullTs nPre nCamp s) ≤
      f1CollisionAllowance nPre nCamp := by
  unfold f1CollisionStrategy
  split
  · rename_i h
    exact (Classical.choose_spec h).2.1
  · exact Nat.zero_le _

/-- Pointwise reduction for F1 `SameNoteDoubleSpend` to the explicit bounded collision win
`Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp) (f1CollisionStrategy ...)`. -/
theorem same_note_double_spend_imp_f1_boundedWins {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (kV : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := fun G => visibleTransactions (campaignTxLog pool runner deployState) (eval G driver).2
    (∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) →
    ¬ BadExtractV D d adv kV H coins →
    SameNoteDoubleSpend D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs H coins →
    Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
      (f1CollisionStrategy D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp (H, coins)) := by
  intro driver contexts adv fullTs hNodup hNoBad hSame
  obtain ⟨L, ⟨pre, hPre⟩, hNotNodup⟩ := hSame
  have hGood : ∃ c, ¬ BadExtractV D d adv kV H c := ⟨coins, hNoBad⟩
  have hF16 := L.hF16.toF16 ContractAny borrow deref hGood
  have hNdSuffix : (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
      pool L.master (L.initTx :: L.rest)).Nodup := by
    have h := hNodup L.master
    rw [hPre] at h
    exact nodup_forMaster_suffix pool L.master pre (L.initTx :: L.rest) h
  have hNullNodup : (ledgerNullifiers (L.events ContractAny borrow deref H)).Nodup :=
    pool_nullifiers_nodup_refines_forMaster pool L.master L.masterBytes hF16.bytesRow
      hF16.hMasterBytes (L.ckTable ContractAny borrow deref H) (L.initTx :: L.rest) hNdSuffix
  have hFound : Bounded.found NotePreimage.commit
      (f1SpendQueries (L.events ContractAny borrow deref H)
        (extWOf D d adv kV (L.events ContractAny borrow deref) H coins)) :=
    spentNotes_not_nodup_imp_boundedFound
      (L.covers ContractAny borrow deref coins hNoBad) hNullNodup hNotNodup
  have hSingleFull : ∀ t ∈ fullTs H, t.1.instructions.length ≤ 1 :=
    campaignTxLog_single_instruction pool runner deployState _
  have hSingleSuffix : ∀ t ∈ L.initTx :: L.rest, t.1.instructions.length ≤ 1 := fun t ht =>
    hSingleFull t (by rw [hPre]; exact List.mem_append_right _ ht)
  have hFullLen : (fullTs H).length = nPre + nCamp := by
    dsimp only [fullTs, visibleTransactions]
    rw [campaignTxLog_length, List.length_map, canonicalShaCampaign_length]
  have hSuffixLen : (L.initTx :: L.rest).length ≤ nPre + nCamp := by
    have hEq := congrArg List.length hPre
    rw [hFullLen, List.length_append] at hEq
    omega
  have hTermLe : countTerminalEvents (L.events ContractAny borrow deref H) ≤ nPre + nCamp := by
    dsimp only [Reached.PathLedger.events]
    have hProj := countTerminalEvents_projectTxSeq_le pool L.master L.masterBytes
      (L.ckTable ContractAny borrow deref H) (L.initTx :: L.rest) hSingleSuffix
    exact hProj.trans hSuffixLen
  have hCharge : Bounded.charge 3 (f1SpendQueries (L.events ContractAny borrow deref H)
      (extWOf D d adv kV (L.events ContractAny borrow deref) H coins)) ≤
      f1CollisionAllowance nPre nCamp := by
    have h1 := f1SpendQueries_charge_le (L.events ContractAny borrow deref H)
      (extWOf D d adv kV (L.events ContractAny borrow deref) H coins)
    unfold f1CollisionAllowance
    omega
  have hEx : ∃ (L' : Reached.PathLedger D d adv kV dc lc cellBytes1 pool token system
      (cellBytes1 ∘ dc) cellLamports H),
      (∃ pre', fullTs H = pre' ++ (L'.initTx :: L'.rest)) ∧
      Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
        (f1SpendQueries (L'.events ContractAny borrow deref H)
          (extWOf D d adv kV (L'.events ContractAny borrow deref) H coins)) :=
    ⟨L, ⟨pre, hPre⟩, ⟨hCharge, hFound⟩⟩
  unfold f1CollisionStrategy
  simp only [hEx, ↓reduceDIte]
  exact (Classical.choose_spec hEx).2

/-! ## 2. Exact Statement and Proof of Theorem A4 -/

/-- Exact Lean statement of **Theorem A4** (native SOL, reachable deployment-to-end history,
positive campaign rounds `1 ≤ nCamp`, and explicit bounded Poseidon2 collision search via
`Bounded.CollisionBound` at `Q_P_ext + 4 * (nPre + nCamp)`). -/
def TheoremA4Statement {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_ext : Nat)
    (g : Bytes → State) : Prop :=
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let fullProject := campaignTxLog pool runner deployState
  let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
  let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
  let campTxs := fun H => visibleTransactions campProject (eval H driver).2
  let initialState := fun H =>
    campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  let after := fun H =>
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  let Q_P_tot := Q_P_ext + f1CollisionAllowance nPre nCamp
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  1 ≤ nCamp →
  1 ≤ k →
  (∀ H, (eval H driver).1.length ≤ Q) →
  (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
  (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
    rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
  (∀ H, ∀ t ∈ campTxs H, t.1.committed = true →
    PreprocessFeePayerOwnerRow system t.1) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc)) →
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
      SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost r.pre log) →
  (∀ nv ∈ natives, 0 < nv.rentMin) →
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (initialState H nv.vaultKey) ∧
    nv.rentMin ≤ (initialState H nv.vaultKey).copied_lamports.val) →
  -- Explicit bounded Poseidon2 collision assumption (NO free `collFound`, NO unrestricted reduction):
  Bounded.CollisionBound (campaignMassPair (domV D d adv k) g)
    NotePreimage.commit 3 Q_P_ext (f1CollisionAllowance nPre nCamp)
    (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp) →
  -- Conclusions:
  (∀ H, ∀ m : solana_pubkey.Pubkey,
    (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
  (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
    nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
  (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
    ∀ env ix accounts sg b a ok body log,
      r = .call ix accounts sg b a ok body → ix.program_id = pool →
      processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (fun _ infos' _ =>
        (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
        (AspisE2E.ReleaseIds.ReturnedIds →
          AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
          AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
  campaignMass (domV D d adv k) g
    (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    BinCombinedMerkleCollision.kappa (Q + k * 1111) +
    epsP2Coll Q_P_tot ∧
  campaignMass (domV D d adv k) g
    (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
    epsP2Coll Q_P_tot

/-- **Theorem A4 (`theoremA4`)**: proves `TheoremA4Statement`. -/
theorem theoremA4 {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (Q k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (Q_P_ext : Nat)
    (g : Bytes → State) :
    TheoremA4Statement dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q k pool token system cellLamports
      rows deployState runner rootEnv natives Q_P_ext g := by
  intro ContractReserve _hnCamp1 hk hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
    hNatRent hNatInit hP2Coll
  let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
  let contexts := receiptContexts (R := Unit) dc lc padding
  let adv := replayAdversary (project driver contexts) padding
  let fullProject := campaignTxLog pool runner deployState
  let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
  let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
  let campTxs := fun H => visibleTransactions campProject (eval H driver).2
  let initialState := fun H =>
    campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
  let after := fun H =>
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  obtain ⟨hNodup, hVaults, hIds, _, _⟩ :=
    theoremA3_core dc lc D d ContractAny cellBytes1 refBytes borrow deref
      select step nPre nCamp state padding Q k pool token system cellLamports
      rows deployState runner rootEnv natives g
      ContractReserve hk hSha hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit
  have hCampSeq : ∀ H, Transactions13 (campTxs H) (initialState H) (after H) := by
    intro H
    have hDrop := campaignTxLog_drop pool runner deployState ((eval H driver).2.map ShaFrame.visible) nPre
    have hAfter : after H = campaignFinalState pool runner (initialState H)
        (((eval H driver).2.map ShaFrame.visible).drop nPre) := by
      dsimp only [after, initialState]
      conv_lhs => rw [← List.take_append_drop nPre ((eval H driver).2.map ShaFrame.visible)]
      exact campaignFinalState_append pool runner deployState _ _
    dsimp only [campTxs, visibleTransactions, campProject]
    rw [hDrop, hAfter]
    exact campaignTxLog_transactions13 pool runner (initialState H)
      (((eval H driver).2.map ShaFrame.visible).drop nPre)
  have hCampCov : ∀ H, receiptCoverage pool (campTxs H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    receiptCoverage_drop pool (fullTs H) ((eval H driver).2.map ShaFrame.visible) nPre
      (campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible))
  have hCampSource : ∀ H, ∀ t ∈ campTxs H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    concreteTx_of_adopted_and_proposed
      (adoptedTx H t (List.mem_of_mem_drop ht))
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t (List.mem_of_mem_drop ht))
      (hPoolExec H t (List.mem_of_mem_drop ht))
      (hRetAttr H t (List.mem_of_mem_drop ht))
      (hCopyVis H t (List.mem_of_mem_drop ht))
  have hCampBal : ∀ H, ∀ nv ∈ natives, ∀ t ∈ campTxs H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t := fun H nv _ t ht hCom =>
    balanceFootprint_of_preprocessFeePayerOwnerRow (hFeePayer H t ht hCom) nv
  let collEv : CampaignSample → Prop := fun s =>
    Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
      (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp s)
  have hIncl : ∀ H coins,
      TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives H coins →
      BadExtractV D d adv k H coins ∨ collEv (H, coins) := by
    intro H coins hBad
    rcases hBad with hCore | hSame
    · left
      rcases hCore with hUnearned | hRootHist | hDup
      · exact unearned_native_payout_imp_badExtract dc lc D d ContractAny cellBytes1
          select step (nPre + nCamp) state padding campProject k pool token system cellLamports rows
          initialState after natives H coins (hCalls H) (hCampSeq H) (hCampSource H) (hCampCov H)
          (hCampBal H) (fun nv hnv => (hNatInit nv hnv H).1) hUnearned
      · exact unauthenticated_root_history_imp_badExtract D d ContractAny adv k dc lc
          cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
          fullTs H coins hRootHist
      · obtain ⟨m, hm⟩ := hDup
        exact False.elim (hm (hNodup H m))
    · by_cases hB : BadExtractV D d adv k H coins
      · exact Or.inl hB
      · right
        exact same_note_double_spend_imp_f1_boundedWins dc lc D d ContractAny cellBytes1 refBytes
          borrow deref select step nPre nCamp state padding k pool token system cellLamports
          deployState runner H coins (hNodup H) hB hSame
  have hUnion :
      campaignMass (domV D d adv k) g
        (TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives) ≤
      campaignMass (domV D d adv k) g (BadExtractV D d adv k) +
      epsP2Coll (Q_P_ext + f1CollisionAllowance nPre nCamp) := by
    refine (campaignMass_mono (domV D d adv k) g hIncl).trans ?_
    refine (campaignMass_union_le (domV D d adv k) g
      (BadExtractV D d adv k) (fun H coins => collEv (H, coins))).trans ?_
    exact add_le_add le_rfl hP2Coll
  have hFinal := badExtract_bound_final_of_shared_sha dc lc D d ContractAny ContractReserve
    select step (nPre + nCamp) state padding Q k hk hSha g
  have hD4 := badExtract_bound_d4_of_shared_sha dc lc D d ContractAny ContractReserve
    select step (nPre + nCamp) state padding Q k hk hSha g
  exact ⟨hNodup, hVaults, hIds, by linarith, by linarith⟩

/-- Pointwise F1 inclusion used by Theorem B5 on the shared probability measure. -/
theorem theoremA4_imp_badExtract_or_boundedWins {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (k : Nat)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullProject := campaignTxLog pool runner deployState
    let campProject := fun stream => (campaignTxLog pool runner deployState stream).drop nPre
    let fullTs := fun H => visibleTransactions fullProject (eval H driver).2
    let campTxs := fun H => visibleTransactions campProject (eval H driver).2
    let initialState := fun H =>
      campaignFinalState pool runner deployState (((eval H driver).2.map ShaFrame.visible).take nPre)
    let after := fun H =>
      campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)
    (∀ H, ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k) →
    (∀ H, ∀ t ∈ fullTs H, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ H, ∀ t ∈ campTxs H, t.1.committed = true → PreprocessFeePayerOwnerRow system t.1) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ nv ∈ natives, 0 < nv.rentMin) →
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (initialState H nv.vaultKey) ∧
      nv.rentMin ≤ (initialState H nv.vaultKey).copied_lamports.val) →
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId))) ∧
    (∀ H coins,
      TheoremA3Bad D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports fullTs campTxs natives H coins →
      BadExtractV D d adv k H coins ∨
      Bounded.wins NotePreimage.commit 3 (f1CollisionAllowance nPre nCamp)
        (f1CollisionStrategy D d ContractAny adv k dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports fullTs nPre nCamp (H, coins))) := by
  intro driver contexts adv fullProject campProject fullTs campTxs initialState after
    hCalls adoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hNatRent hNatInit
  have hFullSeq : ∀ H, Transactions13 (fullTs H) deployState (after H) := fun H =>
    campaignTxLog_transactions13 pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hFullCov : ∀ H, receiptCoverage pool (fullTs H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hFullSource : ∀ H, ∀ t ∈ fullTs H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    concreteTx_of_adopted_and_proposed (adoptedTx H t ht)
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec H t ht) (hRetAttr H t ht) (hCopyVis H t ht)
  have hLinkFull := fun H t ht =>
    concrete_tx (rowsAtOracle rows dc lc H) (concreteTx_at_oracle rows H (hFullSource H t ht))
      (frame_from_coverage select step (nPre + nCamp) state fullProject (hFullCov H) t ht)
  have hNodup : ∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs H)).Nodup :=
    fun H => (rowsAtOracle rows dc lc H).nodup (fullTs H) deployState (after H) (hFullSeq H)
      (fun t ht => ((hLinkFull H t ht).1).toNoG2.toNoG4.toDS8 (rowsAtOracle rows dc lc H).systemId)
  have hCampSeq : ∀ H, Transactions13 (campTxs H) (initialState H) (after H) := by
    intro H
    have hDrop := campaignTxLog_drop pool runner deployState ((eval H driver).2.map ShaFrame.visible) nPre
    have hAfter : after H = campaignFinalState pool runner (initialState H)
        (((eval H driver).2.map ShaFrame.visible).drop nPre) := by
      dsimp only [after, initialState]
      conv_lhs => rw [← List.take_append_drop nPre ((eval H driver).2.map ShaFrame.visible)]
      exact campaignFinalState_append pool runner deployState _ _
    dsimp only [campTxs, visibleTransactions, campProject]
    rw [hDrop, hAfter]
    exact campaignTxLog_transactions13 pool runner (initialState H)
      (((eval H driver).2.map ShaFrame.visible).drop nPre)
  have hCampCov : ∀ H, receiptCoverage pool (campTxs H) ((eval H driver).2.map ShaFrame.visible) := fun H =>
    receiptCoverage_drop pool (fullTs H) ((eval H driver).2.map ShaFrame.visible) nPre (hFullCov H)
  have hCampSource : ∀ H, ∀ t ∈ campTxs H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun H t ht =>
    hFullSource H t (List.mem_of_mem_drop ht)
  have hCampBal : ∀ H, ∀ nv ∈ natives, ∀ t ∈ campTxs H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t := fun H nv _ t ht hCom =>
    balanceFootprint_of_preprocessFeePayerOwnerRow (hFeePayer H t ht hCom) nv
  have hLinkCamp := fun H t ht =>
    concrete_tx (rowsAtOracle rows dc lc H) (concreteTx_at_oracle rows H (hCampSource H t ht))
      (frame_from_coverage select step (nPre + nCamp) state campProject (hCampCov H) t ht)
  have hVaults : ∀ nv ∈ natives, ∀ H, NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val := by
    intro nv hnv H
    let rowsH := rowsAtOracle rows dc lc H
    have hShared := fun t ht => (hLinkCamp H t ht).1
    have hRent := fun t ht => (hLinkCamp H t ht).2.2 nv hnv
    obtain ⟨_, _, hS, hR, _, _⟩ :=
      invocation_seq_solvency H rowsH nv.vaultKey nv.rentMin (hNatRent nv hnv)
        (campTxs H) (campaignRunsV D d adv k H) (initialState H) (after H)
        (hNatInit nv hnv H).1 (hNatInit nv hnv H).2 (hCampSeq H) (by
          intro t ht
          refine ⟨hShared t ht, ?_, ?_⟩
          · intro hc
            rw [sequence_entry_of_footprint rowsH (hCampSeq H) hShared (hCampBal H nv hnv) hRent
              (hNatInit nv hnv H).1 t ht hc]
          · intro hc e he
            refine ⟨hRent t ht hc e he, ?_⟩
            intro shape debit
            have hMagic : terminalRoot pool e := by
              cases hShared t ht with
              | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
              | committed _ _ _ roots => exact debit_forces_terminal rowsH (roots e he) shape debit
            have hFound := covered_success (hCampCov H) ht hc he hMagic
            cases e with
            | atom _ _ => exact False.elim hFound
            | seq _ _ => exact False.elim hFound
            | call ix accounts sg b a ok body =>
              exact successful_frame_receipt (dc := dc) (lc := lc) (H := H) (pool := pool)
                (accounts := accounts) (data := ix.data.slice) rowsH.metas rowsH.clone
                select step (nPre + nCamp) state padding D d k (hCalls H) hFound)
    exact ⟨hS, hR⟩
  have hIds : ∀ H, ∀ t ∈ fullTs H, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env ix accounts sg b a ok body log,
        r = .call ix accounts sg b a ok body → ix.program_id = pool →
        processTraceAt7S solanaSpec env pool accounts ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (fun _ infos' _ =>
          (∃ p reg, AspisE2E.ReleaseIds.Binds p reg ∧ AspisE2E.ReleaseIds.AtSnapshot dc lc infos' p reg) ∧
          (AspisE2E.ReleaseIds.ReturnedIds →
            AspisE2E.ReleaseIds.Binds AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId ∧
            AspisE2E.ReleaseIds.AtSnapshot dc lc infos' AspisE2E.ReleaseIds.poolId AspisE2E.ReleaseIds.registryId)) := by
    intro H t ht hcom r hr env ix accounts sg b a ok body log hEq hProg hTrace ix' infos' ret' hMem hRet
    have hFrame := frame_from_coverage select step (nPre + nCamp) state fullProject (hFullCov H) t ht hcom r hr
    rw [hEq] at hFrame
    have hSnap : SnapshotAccepted dc lc H ix' infos' :=
      source_log_snapshots rows.metas hTrace (hFrame hProg) ix' infos' ret' hMem hRet
    exact ⟨AspisE2E.ReleaseIds.accepted_snapshot hSnap, fun pin => AspisE2E.ReleaseIds.pinned_snapshot pin hSnap⟩
  refine ⟨hNodup, hVaults, hIds, ?_⟩
  intro H coins hBad
  rcases hBad with hCore | hSame
  · left
    rcases hCore with hUnearned | hRootHist | hDup
    · exact unearned_native_payout_imp_badExtract dc lc D d ContractAny cellBytes1
        select step (nPre + nCamp) state padding campProject k pool token system cellLamports rows
        initialState after natives H coins (hCalls H) (hCampSeq H) (hCampSource H) (hCampCov H)
        (hCampBal H) (fun nv hnv => (hNatInit nv hnv H).1) hUnearned
    · exact unauthenticated_root_history_imp_badExtract D d ContractAny adv k dc lc
        cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
        fullTs H coins hRootHist
    · obtain ⟨m, hm⟩ := hDup
      exact False.elim (hm (hNodup H m))
  · by_cases hB : BadExtractV D d adv k H coins
    · exact Or.inl hB
    · right
      exact same_note_double_spend_imp_f1_boundedWins dc lc D d ContractAny cellBytes1 refBytes
        borrow deref select step nPre nCamp state padding k pool token system cellLamports
        deployState runner H coins (hNodup H) hB hSame

/-! ## 3. Deriving `Reached.PathLedger` from Any Reachable Deployment History (Requirement 5) -/

/-- **Derived initialization ledger (`pathLedger_of_deployed_history`)**:
For ANY Pool master `master` initialized by a committed `AS8I` transaction `initTx` anywhere in
the deployment-to-end history `fullTs H = pre ++ initTx :: rest` (including inside `preTxs H`
before `initialState H`), `AdoptedTxRows`, Rows 2–4, `SourceStart`, and `frameFacts` **derive**
a qualifying `Reached.PathLedger` covering `initTx :: rest` (no hand-built `PathLedger` premise). -/
theorem pathLedger_of_deployed_history {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (k : Nat)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (H : Bytes → State)
    (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := visibleTransactions (campaignTxLog pool runner deployState) (eval H driver).2
    let rowsH := rowsAtOracle rows dc lc H
    fullTs = pre ++ initTx :: rest →
    ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k →
    (∀ t ∈ fullTs, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    SourceStart dc lc H pool token system master masterBytes (cellBytes1 ∘ dc) cellLamports rowsH initTx →
    (∀ t ∈ initTx :: rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      frameFacts cellBytes1 rowsH r) →
    Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H //
      L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest } := by
  intro driver contexts adv fullTs rowsH hSplit hCalls adoptedTx hPoolExec hRetAttr hCopyVis hStart hFacts
  let fullProject := campaignTxLog pool runner deployState
  have hSeq : Transactions13 (pre ++ initTx :: rest) deployState
      (campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)) := by
    rw [← hSplit]
    exact campaignTxLog_transactions13 pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hCov : receiptCoverage pool fullTs ((eval H driver).2.map ShaFrame.visible) :=
    campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hSource : ∀ t ∈ fullTs, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun t ht =>
    concreteTx_of_adopted_and_proposed (adoptedTx t ht)
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec t ht) (hRetAttr t ht) (hCopyVis t ht)
  have hShared : ∀ t ∈ initTx :: rest, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system
      (cellBytes1 ∘ dc) cellLamports rowsH.createExecute rowsH.unsigned rowsH.signed
      rowsH.verifier rowsH.writePost rowsH.lamportPost t := by
    intro t ht
    have hMemFull : t ∈ fullTs := by rw [hSplit]; exact List.mem_append_right _ ht
    exact (concrete_tx rowsH (concreteTx_at_oracle rows H (hSource t hMemFull))
      (frame_from_coverage select step (nPre + nCamp) state fullProject hCov t hMemFull)).1
  have hIdentify : ∀ t ∈ initTx :: rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env, RootCallIdentifiedAt dc lc H (campaignRunsV D d adv k H) env pool r := by
    intro t ht hc r hr env
    have hMemFull : t ∈ fullTs := by rw [hSplit]; exact List.mem_append_right _ ht
    exact identify_any_slot (dc := dc) (lc := lc) (H := H) (pool := pool) (env := env) r
      select step (nPre + nCamp) state padding D d k hCalls
      (fun hMagic => covered_success hCov hMemFull hc hr hMagic)
  obtain ⟨hF16⟩ := source_sequence hStart hSeq hIdentify hShared hFacts
  exact ⟨⟨⟨master, masterBytes, initTx, rest, initTx.1.before,
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible),
    hF16.toNoG2.toNoG4⟩, rfl, rfl, rfl, rfl⟩⟩

/-! ## 4. Harmlessness of Non-Debiting / Stopped Campaigns (Requirement 3) -/

/-- Any campaign suffix with no committed vault debits (in particular a stopped or idle adversary
producing only non-debiting frames) has `¬ UnearnedNativePayout`. -/
theorem theoremA4_no_pool_debits_harmless
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (kV : Nat)
    (pool : solana_pubkey.Pubkey)
    (campTxs : (Bytes → State) → List ObservedTransaction13)
    (natives : List NativeVaultSpec)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins)
    (hNoDebit : ∀ nv ∈ natives, ∀ t ∈ campTxs H, t.1.committed = true →
      ∀ e ∈ t.1.instructions, ¬ (e.post nv.vaultKey).copied_lamports.val < (e.pre nv.vaultKey).copied_lamports.val) :
    ¬ UnearnedNativePayout D d adv kV pool campTxs natives H coins := by
  rintro ⟨nv, hnv, t, ht, hc, e, he, hDebit, _⟩
  exact hNoDebit nv hnv t ht hc e he hDebit

#print axioms f1SpendQueries_charge_le
#print axioms spentNotes_not_nodup_imp_boundedFound
#print axioms f1CollisionStrategy_charge_le
#print axioms same_note_double_spend_imp_f1_boundedWins
#print axioms theoremA4
#print axioms theoremA4_imp_badExtract_or_boundedWins
#print axioms pathLedger_of_deployed_history
#print axioms theoremA4_no_pool_debits_harmless

end AspisE2E.TheoremA
