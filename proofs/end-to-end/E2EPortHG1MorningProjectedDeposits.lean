import E2EPortHG1MorningDepositOccurrences
import E2EPortHG1MorningSharedRecovery

/-! Merge projected deposits once per committed physical root position. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ProjectedDeposits

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.UtxoConservation AspisE2E.PoolLedgerRefinement
open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.PortH.Night.AttemptedCalls

abbrev Position := Nat × Nat
abbrev TaggedDeposit := Position × LedgerEvent

private theorem mem_zip_at {A : Type} (xs : List A) (start pos : Nat) (x : A) :
    (x, pos) ∈ xs.zipIdx start ↔ ∃ i, pos = start + i ∧ xs[i]? = some x := by
  induction xs generalizing start with
  | nil => simp
  | cons a tail ih =>
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨i, atPos, found⟩)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨i + 1, by omega, found⟩
      · rintro ⟨i, atPos, found⟩
        cases i with
        | zero =>
            have eq := Option.some.inj found
            exact Or.inl ⟨eq.symm, by omega⟩
        | succ i =>
            exact Or.inr ⟨i, by omega, found⟩

/-- Enumerate actual committed Pool roots with global transaction and
within-transaction root positions. Repeated equal roots keep distinct keys. -/
def indexedRoots (pool : solana_pubkey.Pubkey) (offset : Nat) (ts : List ObservedTransaction13) :
    List (Position × Execution21) :=
  (ts.zipIdx offset).flatMap fun (tx, i) =>
    if tx.1.committed then
      ((tx.1.instructions.zipIdx).filter fun (root, _) => atProgram pool root).map
        fun (root, j) => ((i, j), root)
    else []

theorem indexedRoots_mem (pool : solana_pubkey.Pubkey) (offset : Nat) (ts : List ObservedTransaction13)
    (position : Position) (root : Execution21) :
    (position, root) ∈ indexedRoots pool offset ts ↔
      ∃ (i : Nat) (tx : ObservedTransaction13), position.1 = offset + i ∧
        ts[i]? = some tx ∧ tx.1.committed = true ∧
        tx.1.instructions[position.2]? = some root ∧ atProgram pool root = true := by
  constructor
  · intro member
    obtain ⟨⟨tx, stamp⟩, txMember, rooted⟩ := List.mem_flatMap.mp member
    obtain ⟨i, txStamp, txAt⟩ := (mem_zip_at _ _ _ _).mp txMember
    dsimp only at rooted
    split at rooted
    next committed =>
      obtain ⟨⟨r, j⟩, accepted, h⟩ := List.mem_map.mp rooted
      cases h
      obtain ⟨rootMember, prog⟩ := List.mem_filter.mp accepted
      obtain ⟨k, rootStamp, rootAt⟩ := (mem_zip_at _ _ _ _).mp rootMember
      exact ⟨i, tx, txStamp, txAt, committed, (Nat.zero_add k |>.symm.trans rootStamp.symm) ▸ rootAt, prog⟩
    next _ => contradiction
  · rintro ⟨i, tx, stamp, txAt, committed, rootAt, prog⟩
    refine List.mem_flatMap.mpr ⟨(tx, position.1), (mem_zip_at _ _ _ _).mpr ⟨i, stamp, txAt⟩, ?_⟩
    simp only [ite_eq_left committed]
    refine List.mem_map.mpr ⟨(root, position.2), List.mem_filter.mpr ⟨?_, prog⟩, ?_⟩
    · exact (mem_zip_at _ _ _ _).mpr ⟨position.2, (Nat.zero_add _).symm, rootAt⟩
    · cases position
      rfl

private theorem zip_filter_length {A : Type} (xs : List A) (test : A → Bool) (offset : Nat) :
    ((xs.zipIdx offset).filter fun p => test p.1).length = (xs.filter test).length := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x xs ih =>
      cases h : test x <;> simp only [List.zipIdx_cons, List.filter_cons, h, Bool.false_eq_true,
        ite_false, ite_true, List.length_cons, ih]

theorem indexedRoots_length (pool : solana_pubkey.Pubkey) (offset : Nat) (ts : List ObservedTransaction13) :
    (indexedRoots pool offset ts).length = (committedPoolRoots pool ts).length := by
  induction ts generalizing offset with
  | nil => rfl
  | cons tx ts ih =>
      unfold indexedRoots committedPoolRoots at *
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih]
      cases committed : tx.1.committed <;>
        simp only [committed, Bool.false_eq_true, ite_false, ite_true, List.length_map,
          zip_filter_length] <;> rfl

private theorem localPositions_nodup (pool : solana_pubkey.Pubkey) (tx : Nat)
    (roots : List Execution21) (start : Nat) :
    (((roots.zipIdx start).filter fun pair => atProgram pool pair.1).map
      fun pair => (tx, pair.2)).Nodup := by
  induction roots generalizing start with
  | nil => exact List.nodup_nil
  | cons root rest ih =>
      simp only [List.zipIdx_cons, List.filter_cons]
      cases accepts : atProgram pool root
      · simp only [accepts, Bool.false_eq_true, ite_false]
        exact ih (start + 1)
      · simp only [accepts, ite_true, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (start + 1)⟩
        intro mem
        obtain ⟨⟨other, index⟩, filtered, equal⟩ := List.mem_map.mp mem
        obtain ⟨i, numbered, _⟩ := (mem_zip_at _ _ _ _).mp (List.mem_filter.mp filtered).1
        have stamp := congrArg Prod.snd equal
        change index = start at stamp
        omega

theorem indexedRoots_positions_nodup (pool : solana_pubkey.Pubkey) (offset : Nat)
    (ts : List ObservedTransaction13) :
    ((indexedRoots pool offset ts).map Prod.fst).Nodup := by
  induction ts generalizing offset with
  | nil => exact List.nodup_nil
  | cons tx ts ih =>
      cases committed : tx.1.committed
      · simpa only [indexedRoots, List.zipIdx_cons, List.flatMap_cons, committed, Bool.false_eq_true,
          ite_false, List.nil_append] using ih (offset + 1)
      · let headPositions := (tx.1.instructions.zipIdx.filter fun pair => atProgram pool pair.1).map
          fun pair => (offset, pair.2)
        have split :
            (indexedRoots pool offset (tx :: ts)).map Prod.fst =
              headPositions ++ (indexedRoots pool (offset + 1) ts).map Prod.fst := by
          simp only [indexedRoots, List.zipIdx_cons, List.flatMap_cons, committed, ite_true,
            List.map_append, List.map_map, headPositions, Function.comp_def]
        rw [split]
        refine List.nodup_append.mpr ⟨localPositions_nodup pool offset _ 0, ih _, ?_⟩
        intro left inLeft right inRight equal
        obtain ⟨⟨r, j⟩, rMem, leftAt⟩ := List.mem_map.mp inLeft
        obtain ⟨⟨p, root⟩, rootMem, rightAt⟩ := List.mem_map.mp inRight
        obtain ⟨i, t, atPos, _, _, _, _⟩ := (indexedRoots_mem pool (offset + 1) ts p root).mp rootMem
        have same : offset = p.1 := congrArg Prod.fst (leftAt.trans (equal.trans rightAt.symm))
        omega

structure MasterProjection where
  master : solana_pubkey.Pubkey
  masterBytes : Array U8 32#usize
  offset : Nat
  suffix : List ObservedTransaction13
  snapshots : Nat → Nat → List (Fin 8 → List AspisRefine.BorrowFix12.Digest12)

def MasterProjection.ofCampaign (view : MasterProjection) (ts : List ObservedTransaction13) : Prop :=
  ∃ pre, ts = pre ++ view.suffix ∧ view.offset = pre.length

private def rootDepositTag (pool : solana_pubkey.Pubkey) (view : MasterProjection)
    (physical : Position × Execution21) : Option TaggedDeposit :=
  (rootToEvent pool view.master view.masterBytes physical.2).bind fun e =>
    (depositRow e).map fun _ => (physical.1, e)

/-- Keep the position of each projected deposit before the original ledger
projection erases its position and appends checkpoint events. -/
def taggedProjection (pool : solana_pubkey.Pubkey) (view : MasterProjection) : List TaggedDeposit :=
  (indexedRoots pool view.offset view.suffix).filterMap (rootDepositTag pool view)

theorem taggedProjection_mem (pool : solana_pubkey.Pubkey) (view : MasterProjection)
    (pos : Position) (e : LedgerEvent) :
    (pos, e) ∈ taggedProjection pool view ↔
      ∃ root row, (pos, root) ∈ indexedRoots pool view.offset view.suffix ∧
        rootToEvent pool view.master view.masterBytes root = some e ∧ depositRow e = some row := by
  constructor
  · intro member
    obtain ⟨⟨stamp, root⟩, rootMem, eq⟩ := List.mem_filterMap.mp member
    unfold rootDepositTag at eq
    dsimp only at eq
    cases origin : rootToEvent pool view.master view.masterBytes root with
    | none => simp [origin] at eq
    | some event =>
        cases deposit : depositRow event with
        | none => simp [origin, deposit] at eq
        | some row =>
            simp only [origin, Option.bind_some, deposit, Option.map_some, Option.some.injEq] at eq
            cases eq
            exact ⟨root, row, rootMem, origin, deposit⟩
  · rintro ⟨root, row, member, origin, deposit⟩
    exact List.mem_filterMap.mpr ⟨(pos, root), member, by simp [rootDepositTag, origin, deposit]⟩

private theorem embeds_root (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (view : MasterProjection) (joins : view.ofCampaign ts)
    {pos : Position} {root : Execution21}
    (member : (pos, root) ∈ indexedRoots pool view.offset view.suffix) :
    (pos, root) ∈ indexedRoots pool 0 ts := by
  obtain ⟨i, tx, stamp, atTx, committed, atRoot, prog⟩ :=
    (indexedRoots_mem pool view.offset view.suffix pos root).mp member
  obtain ⟨pre, eq, offset⟩ := joins
  apply (indexedRoots_mem pool 0 ts pos root).mpr
  refine ⟨pos.1, tx, (Nat.zero_add _).symm, ?_, committed, atRoot, prog⟩
  rw [eq, List.getElem?_append_right (by omega), show pos.1 - pre.length = i by omega]
  exact atTx

private def pick (position : Position) : List TaggedDeposit → Option LedgerEvent
  | [] => none
  | (key, e) :: tail => if key = position then some e else pick position tail

private theorem pick_mem (position : Position) (rows : List TaggedDeposit)
    {e : LedgerEvent} (picked : pick position rows = some e) : (position, e) ∈ rows := by
  induction rows with
  | nil => cases picked
  | cons row tail ih =>
      obtain ⟨key, value⟩ := row
      unfold pick at picked
      split at picked
      next equal =>
        cases picked
        exact List.mem_cons.mpr (Or.inl (congrArg (fun k => (k, e)) equal.symm))
      next _ => exact List.mem_cons_of_mem _ (ih picked)

private theorem pick_exists (position : Position) (rows : List TaggedDeposit)
    (has : ∃ e, (position, e) ∈ rows) : ∃ e, pick position rows = some e := by
  induction rows with
  | nil => simp at has
  | cons row tail ih =>
      obtain ⟨key, e⟩ := row
      unfold pick
      split
      next _ => exact ⟨e, rfl⟩
      next different =>
        apply ih
        obtain ⟨value, inRows⟩ := has
        rcases List.mem_cons.mp inRows with eq | tailMem
        · exact (different (congrArg Prod.fst eq).symm).elim
        · exact ⟨value, tailMem⟩

private def tagAt (candidates : List TaggedDeposit) (physical : Position × Execution21) :
    Option TaggedDeposit :=
  (pick physical.1 candidates).map fun e => (physical.1, e)

private theorem picked_positions_sublist (candidates : List TaggedDeposit)
    (roots : List (Position × Execution21)) :
    ((roots.filterMap (tagAt candidates)).map Prod.fst).Sublist (roots.map Prod.fst) := by
  induction roots with
  | nil => exact List.Sublist.slnil
  | cons root rest ih =>
      cases found : pick root.1 candidates with
      | none =>
          simp only [List.filterMap_cons, tagAt, found, Option.map_none, List.map_cons]
          exact ih.cons _
      | some e =>
          simp only [List.filterMap_cons, tagAt, found, Option.map_some, List.map_cons]
          exact ih.cons_cons _

/-- Select from existing tagged projected data once per global root position.
The merge performs a position lookup and does not rerun the deposit loader. -/
def productionTags (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (views : List MasterProjection) : List TaggedDeposit :=
  let candidates := views.flatMap (taggedProjection pool)
  (indexedRoots pool 0 ts).filterMap (tagAt candidates)

/-- The shared stream visits each physical key at most once. Equal
deposit values at distinct keys remain distinct occurrences. -/
theorem productionTags_positions_nodup (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (views : List MasterProjection) :
    ((productionTags pool ts views).map Prod.fst).Nodup :=
  (picked_positions_sublist _ _).nodup (indexedRoots_positions_nodup pool 0 ts)

/-- The shared production list contains precisely the deposits present in
the supplied master projections. Equal observations of one position agree. -/
theorem productionTags_mem (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (views : List MasterProjection) (joins : ∀ view ∈ views, view.ofCampaign ts)
    (pos : Position) (e : LedgerEvent) :
    (pos, e) ∈ productionTags pool ts views ↔ ∃ view ∈ views, (pos, e) ∈ taggedProjection pool view := by
  constructor
  · intro member
    obtain ⟨⟨stamp, root⟩, _, selected⟩ := List.mem_filterMap.mp member
    cases h : pick stamp (views.flatMap (taggedProjection pool)) with
    | none => simp [tagAt, h] at selected
    | some event =>
        simp only [tagAt, h, Option.map_some, Option.some.injEq] at selected
        cases selected
        exact List.mem_flatMap.mp (pick_mem _ _ h)
  · rintro ⟨view, mem, tagged⟩
    obtain ⟨root, row, localRoot, equation, deposit⟩ := (taggedProjection_mem pool view pos e).mp tagged
    have physical := embeds_root pool ts view (joins view mem) localRoot
    obtain ⟨found, picked⟩ := pick_exists pos (views.flatMap (taggedProjection pool))
      ⟨e, List.mem_flatMap.mpr ⟨view, mem, tagged⟩⟩
    obtain ⟨other, otherMem, otherTagged⟩ := List.mem_flatMap.mp (pick_mem pos _ picked)
    obtain ⟨otherRoot, otherRow, otherLocal, otherEq, otherDeposit⟩ :=
      (taggedProjection_mem pool other pos found).mp otherTagged
    have otherPhysical := embeds_root pool ts other (joins other otherMem) otherLocal
    obtain ⟨i, tx, stamp, txAt, _, rootAt, _⟩ := (indexedRoots_mem pool 0 ts pos root).mp physical
    obtain ⟨j, otherTx, otherStamp, otherTxAt, _, otherRootAt, _⟩ :=
      (indexedRoots_mem pool 0 ts pos otherRoot).mp otherPhysical
    have ij : i = j := by omega
    subst j
    have sameTx := Option.some.inj (txAt.symm.trans otherTxAt)
    subst otherTx
    have sameRoot := Option.some.inj (rootAt.symm.trans otherRootAt)
    subst otherRoot
    have agree := projected_deposit_unique pool view.master other.master view.masterBytes other.masterBytes
      root equation otherEq deposit otherDeposit
    subst found
    exact List.mem_filterMap.mpr ⟨(pos, root), physical, by simp [tagAt, picked]⟩

/-- The output exposes the exact existing deposits for the shared finder. -/
def productionDeposits (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (views : List MasterProjection) : List LedgerEvent :=
  (productionTags pool ts views).map Prod.snd

theorem productionDeposits_committed_budget (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (views : List MasterProjection) :
    ((productionDeposits pool ts views).filterMap depositRow).length ≤ (committedPoolRoots pool ts).length := by
  have budget : (productionTags pool ts views).length ≤ (indexedRoots pool 0 ts).length :=
    List.length_filterMap_le ..
  rw [indexedRoots_length] at budget
  have rows : ((productionDeposits pool ts views).filterMap depositRow).length ≤
      (productionTags pool ts views).length := by
    simpa only [productionDeposits, List.length_map] using
      (List.length_filterMap_le (f := depositRow) (l := productionDeposits pool ts views))
  exact rows.trans budget

theorem productionDeposits_budget (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (views : List MasterProjection) :
    ((productionDeposits pool ts views).filterMap depositRow).length ≤ (observedPoolAttempts pool ts).length :=
  (productionDeposits_committed_budget pool ts views).trans (committedPoolRoots_sublist pool ts).length_le

theorem productionDeposits_cover (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (views : List MasterProjection) (joins : ∀ view ∈ views, view.ofCampaign ts)
    (view : MasterProjection) (member : view ∈ views)
    {e : LedgerEvent} {row : NoteRow}
    (inLedger : e ∈ projectTxSeq pool view.master view.masterBytes view.snapshots view.suffix)
    (deposit : depositRow e = some row) :
    row ∈ (productionDeposits pool ts views).filterMap depositRow := by
  obtain ⟨i, j, tx, root, txAt, committed, rootAt, origin⟩ :=
    projected_deposit_root pool view.master view.masterBytes view.snapshots view.suffix inLedger deposit
  let pos : Position := (view.offset + i, j)
  have prog := projected_deposit_pool pool view.master view.masterBytes root origin deposit
  have atPos := (indexedRoots_mem pool view.offset view.suffix pos root).mpr
    ⟨i, tx, rfl, txAt, committed, rootAt, prog⟩
  have tagged := (taggedProjection_mem pool view pos e).mpr ⟨root, row, atPos, origin, deposit⟩
  have inProduction := (productionTags_mem pool ts views joins pos e).mpr ⟨view, member, tagged⟩
  exact List.mem_filterMap.mpr ⟨e, List.mem_map.mpr ⟨(pos, e), inProduction, rfl⟩, deposit⟩

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound
open AspisRefine.Stage2 AspisR1 OraclePortStoredExperimentC4
open AspisBlitzRustCampW2
open AspisE2E.CampaignConservation AspisE2E.Close AspisE2E.OracleRow
open AspisE2E.PortH.G4 AspisE2E.PortH.Night.Cost
open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.NoteOwnerCollision
open AspisContracts.CoreSliceIteratorModel

attribute [local irreducible] projectTxSeq rootToEvent MasterLedgerNoG4Z.ckTable

/-- Attach the original porth6 master view to its global transaction
offset. The offset comes from lengths and does not select a suffix proof. -/
def actualMasterProjection
    {D : LiteralByteProtocol.Decoder} {d : Input}
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    {adv : Adversary Bytes State EntryContext} {k : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    (L : MasterLedgerNoG4Z D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports)
    (ts : List ObservedTransaction13) (H : Bytes → State) : MasterProjection :=
  let suffix := L.initTx H :: L.rest H
  ⟨L.master, L.masterBytes, ts.length - suffix.length, suffix, L.ckTable contract borrow deref H⟩

/-- The actual porth6 master list supplies its shared deposits once per
committed physical position using the existing suffix and witness equations. -/
theorem replayAndFind_for_projected_masters
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (masters : List (MasterLedgerNoG4Z D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports))
    (ts : (Bytes → State) → List ObservedTransaction13) (sample : CampaignSample)
    (suffixes : ∀ L ∈ masters, ∃ pre, ts sample.1 = pre ++ (L.initTx sample.1 :: L.rest sample.1))
    (witnesses : ∀ L ∈ masters, L.extW = extWOf D d adv k (L.events contract borrow deref))
    {V : Type} (steps : PoolSteps (oracleSpec dc lc sample.1) V)
    (own Q_P K : Nat) (ownBound : own ≤ Q_P)
    (poolBound : (poolRows steps).length ≤ K) (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (verifierBound : k ≤ K) (chunks : poolChunksM31_12)
    (budget : ∀ W : EntryContext → Program Bytes State Bool, ownReads W id adv sample.1 k [] [] ≤ Q) :
    let views := masters.map (fun L => actualMasterProjection contract borrow deref L (ts sample.1) sample.1)
    let deposits := productionDeposits pool (ts sample.1) views
    let run := eval sample.1 (replayAndFind D d adv k deposits sample.2 steps own)
    run.1.length ≤ Q + 2696 * k ∧
    ∃ (out : RecoveryHits) (charge : Nat), run.2 = .ok (out, charge) ∧
      charge ≤ Q_P + 7686 * K ∧ Sound out ∧
      ∀ L ∈ masters, Covers (L.events contract borrow deref sample.1) (L.extW sample.1 sample.2) out := by
  let viewOf :=
    fun L : MasterLedgerNoG4Z D d adv k dc lc cellBytes1 pool token system cellBytes cellLamports =>
      actualMasterProjection contract borrow deref L (ts sample.1) sample.1
  let views := masters.map viewOf
  let deposits := productionDeposits pool (ts sample.1) views
  have validView : ∀ v ∈ views, v.ofCampaign (ts sample.1) := by
    intro v member
    obtain ⟨L, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨pre, eq⟩ := suffixes L mem
    refine ⟨pre, eq, ?_⟩
    change (ts sample.1).length - (L.initTx sample.1 :: L.rest sample.1).length = pre.length
    rw [eq, List.length_append, Nat.add_sub_cancel]
  have depositBound := (productionDeposits_committed_budget pool (ts sample.1) views).trans rootBound
  obtain ⟨sha, out, charge, ran, cost, good, covers⟩ :=
    replayAndFind_shared D d adv k Q deposits sample dc lc steps own Q_P K
      ownBound poolBound depositBound verifierBound contract chunks budget
  refine ⟨sha, out, charge, ran, cost, good, ?_⟩
  intro L member
  rw [witnesses L member]
  apply covers (L.events contract borrow deref)
  intro e ledger row deposit
  have viewMember : viewOf L ∈ views := List.mem_map.mpr ⟨L, member, rfl⟩
  have projected : e ∈ projectTxSeq pool (viewOf L).master (viewOf L).masterBytes
      (viewOf L).snapshots (viewOf L).suffix := by
    change e ∈ projectTxSeq pool L.master L.masterBytes (L.ckTable contract borrow deref sample.1)
      (L.initTx sample.1 :: L.rest sample.1)
    exact ledger
  exact productionDeposits_cover pool (ts sample.1) views validView (viewOf L) viewMember projected deposit

#print axioms replayAndFind_for_projected_masters
#print axioms productionTags_positions_nodup
#print axioms productionTags_mem
#print axioms productionDeposits_budget
#print axioms productionDeposits_cover

end AspisE2E.PortH.G1.ProjectedDeposits
