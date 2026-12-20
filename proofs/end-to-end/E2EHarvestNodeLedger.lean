import E2EHarvestNodes
import E2EHarvestTransport
import E2EPortHG1MorningZeroRecovery

/-! Derive node search inputs from the projected ledger, keeping the cost
of sourcing the ledger and extracted witnesses separate. -/
set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.UtxoConservation AspisE2E.HarvestTransport
open AspisE2E.PortH.G1.ZeroRecovery (hashNote hashNote_count hashNote_value)
open AspisE2E.PoolLedgerRefinement AspisE2E.PoolPoseidonBridge
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.State.Fold8

theorem production_hash : Hashes hashNote := ⟨hashNote_count _, hashNote_value⟩

def deposits : LedgerEvent → List NotePreimage
  | .deposit _ o v a s => [⟨o,v,a,s⟩]
  | _ => []

def outputs : LedgerEvent → List Pair
  | .terminal _ pub => terminalPairs pub
  | _ => []

def witnesses (w : Option LedgerEvent → Option SpendWitness) : LedgerEvent → List SpendWitness
  | e@(.terminal _ _) => (w (some e)).toList
  | _ => []

def cost (w : Option LedgerEvent → Option SpendWitness) (xs : List LedgerEvent) :=
  4 * (xs.flatMap deposits).length + (xs.flatMap outputs).length +
    25 * (xs.flatMap (witnesses w)).length

theorem weight (w : Option LedgerEvent → Option SpendWitness) (e : LedgerEvent) :
    cost w [e] ≤ 26 * (keep e).length := by
  cases e with
  | deposit => exact Nat.le_of_ble_eq_true rfl
  | checkpoint => exact Nat.le_refl _
  | terminal l pub =>
    have small : (terminalPairs pub).length ≤ 1 := by
      unfold terminalPairs
      split <;> simp
    have one : (w (some (.terminal l pub))).toList.length ≤ 1 := by
      cases w (some (.terminal l pub)) <;> simp
    simp only [cost, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      deposits, outputs, witnesses, keep, List.length_nil, List.length_singleton]
    omega

theorem cost_bound (w : Option LedgerEvent → Option SpendWitness) (xs : List LedgerEvent) :
    cost w xs ≤ 26 * (strip xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e xs ih =>
    have h := weight w e
    simp only [cost, strip, List.flatMap_cons, List.length_append,
      List.flatMap_nil, List.length_nil] at *
    omega

theorem rowsOf (events : List LedgerEvent) (w : Option LedgerEvent → Option SpendWitness)
    (ok : ∀ i (hi : i < events.length) l pub, events[i]'hi = .terminal l pub →
      ∃ v, w events[i]? = some v ∧ SpendRelationCore pub v) :
    Rows events (fun i => w events[i]?) (events.flatMap deposits)
      (events.flatMap outputs) (events.flatMap (witnesses w)) := by
  constructor
  · intro l o v a s he
    exact List.mem_flatMap.mpr ⟨_,he,List.mem_cons_self⟩
  · intro l pub he p hp
    exact List.mem_flatMap.mpr ⟨_,he,hp⟩
  · intro i hi l pub he
    obtain ⟨v, found, valid⟩ := ok i hi l pub he
    refine ⟨v, List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩, found, valid⟩
    rw [List.getElem?_eq_getElem hi, he] at found
    rw [he, witnesses, found]
    exact List.mem_cons_self

variable {pool master : solana_pubkey.Pubkey} {mb : Array U8 32#usize}

theorem not_snapshot (r : Execution21) (xs : History) :
    rootToEvent pool master mb r ≠ some (.checkpoint xs) := by
  cases r <;> simp only [rootToEvent] <;> repeat' first | split | intro h; cases h

theorem projected_snapshots (table : Table) (ts : List ObservedTransaction13)
    (xs : History) (mem : LedgerEvent.checkpoint xs ∈ projectTxSeq pool master mb table ts) :
    ∃ i j raw, raw ∈ table i j ∧ mapped raw = xs := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp mem
  cases hit : ts[i]? with
  | none => rw [hit] at hi; cases hi
  | some t =>
    rw [hit] at hi
    dsimp only at hi
    unfold txEvents at hi
    split at hi
    next =>
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
      cases found : t.1.instructions[j]? with
      | none => rw [found] at hj; cases hj
      | some r =>
        rw [found] at hj
        dsimp only at hj
        rcases List.mem_append.mp hj with fromRoot | fromTable
        · exact False.elim (not_snapshot r xs (Option.mem_toList.mp fromRoot))
        · obtain ⟨raw, hm, he⟩ := List.mem_map.mp fromTable
          exact ⟨i,j,raw,hm,LedgerEvent.checkpoint.inj he⟩
    next => cases hi

def compressionProgram (events : List LedgerEvent) (w : Option LedgerEvent → Option SpendWitness)
    (es : List AspisE2E.LeafTreeCore.InsertedLeafEvent) :=
  finder (collect hashNote (events.flatMap deposits) (events.flatMap outputs)
    (events.flatMap (witnesses w)) es)

theorem node_finder {n : Nat} {es : List AspisE2E.LeafTreeCore.InsertedLeafEvent}
    {table : Table} {ts : List ObservedTransaction13}
    (cover : TableCovered n es table)
    (w : Option LedgerEvent → Option SpendWitness)
    (events : List LedgerEvent) (src : events = projectTxSeq pool master mb table ts)
    (ok : ∀ i (hi : i < events.length) l pub, events[i]'hi = .terminal l pub →
      ∃ v, w events[i]? = some v ∧ SpendRelationCore pub v) :
    let v := runP (compressionProgram events w es)
    v.1.length ≤ 26 * (strip events).length + (28 + 27*n) ∧
    (∀ x y, v.2 = some (x,y) → Collision x y) ∧
    (SeqNodeCompressCollision events (fun i => w events[i]?) →
      ∃ x y, v.2 = some (x,y) ∧ Collision x y) := by
  obtain ⟨bound, histories⟩ := cover
  have logged := collect_logs (es := es) production_hash (rowsOf events w ok) (by
    intro xs mem
    rw [src] at mem
    obtain ⟨i,j,raw,hm,rfl⟩ := projected_snapshots table ts xs mem
    exact histories i j raw hm)
  refine ⟨?_, ?_, logged_collision _ logged⟩
  · dsimp only [compressionProgram, runP]
    rw [finder_exact]
    dsimp only
    rw [collect_cost production_hash]
    exact Nat.add_le_add (cost_bound w events) bound
  · intro x y hit
    dsimp only [compressionProgram, runP] at hit
    rw [finder_exact] at hit
    exact recover_sound _ (valid_eval _) hit

#print axioms node_finder
#print axioms projected_snapshots
end AspisE2E.HarvestCache
