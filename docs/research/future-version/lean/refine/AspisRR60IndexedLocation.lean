import AspisRR59MissingInterpretation

/-! Indexed inverse location. Indices count reads, not structured events. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round60
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59
attribute [local instance] Classical.propDecidable

theorem call_index_location (x : Public) (k j : Nat) (es : List SEvent)
    (i : Nat) (r : Read) (hit : (callLedger x k j es)[i]? = some r) :
    ∃ pre e post offset, es = pre ++ e :: post ∧
      i = (callLedger x k j pre).length + offset ∧
      (eventLedger x k (j + pre.length) e)[offset]? = some r := by
  induction es generalizing j i with
  | nil => simp [callLedger] at hit
  | cons e es ih =>
    by_cases lt : i < (eventLedger x k j e).length
    · refine ⟨[],e,es,i,rfl,?_,?_⟩
      · simp [callLedger]
      · simpa [callLedger,List.getElem?_append,lt] using hit
    · have tail : (callLedger x k (j+1) es)[i - (eventLedger x k j e).length]? = some r := by
        simpa [callLedger,List.getElem?_append,lt] using hit
      obtain ⟨pre,e',post,offset,eq,idx,atEvent⟩ := ih (j+1) _ tail
      refine ⟨e::pre,e',post,offset,by simp [eq],?_,?_⟩
      · simp only [callLedger,List.length_append]
        omega
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using atEvent

theorem drive_index_location (x0 : Public) (k : Nat) (s : PrefixState)
    (es : List Cell) (i : Nat) (r : Read)
    (hit : (drive x0 k s es).ledger[i]? = some r) :
    s.ledger[i]? = some r ∨
      ∃ pre e post offset, es = pre ++ e :: post ∧
        i = (drive x0 k s pre).ledger.length + offset ∧
        (occurrenceLedger (e.publicInput x0) (k + pre.length) e.occurrence)[offset]? = some r := by
  induction es generalizing k s with
  | nil => exact Or.inl hit
  | cons e es ih =>
    rcases ih (k+1) (Provenance.advance (e.publicInput x0) k s e.occurrence) hit with head | tail
    · by_cases lt : i < s.ledger.length
      · exact Or.inl (by simpa [Provenance.advance,List.getElem?_append,lt] using head)
      · right
        refine ⟨[],e,es,i-s.ledger.length,rfl,?_,?_⟩
        · simp only [drive]; omega
        · simpa [Provenance.advance,List.getElem?_append,lt] using head
    · obtain ⟨pre,e',post,offset,eq,idx,atEvent⟩ := tail
      right
      refine ⟨e::pre,e',post,offset,by simp [eq],idx,?_⟩
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using atEvent

/-- A first definer is at an exact read index. The conclusion retains the
strict prior-address exclusion needed by the original semantic events. -/
theorem first_index (rs : List Read) (a : Bytes) (r : Read)
    (first : FirstAt rs a r) :
    ∃ (i : Nat), rs[i]? = some r ∧ r.address = a ∧
      (∀ (j : Nat), j < i → ∀ (q : Read), rs[j]? = some q → q.address ≠ a) ∧
      ∀ (j : Nat) (q : Read), rs[j]? = some q → q.address = a → i ≤ j := by
  obtain ⟨pre,post,eq,addr,fresh⟩ := first
  refine ⟨pre.length,?_,addr,?_,?_⟩
  · simp [eq]
  · intro j lt q hit
    have inside : pre[j]? = some q := by
      simpa [eq,List.getElem?_append,lt] using hit
    exact fresh q (List.mem_of_getElem? inside)
  · intro j q hit qa
    by_contra le
    have lt : j < pre.length := by omega
    have inside : pre[j]? = some q := by
      simpa [eq,List.getElem?_append,lt] using hit
    exact fresh q (List.mem_of_getElem? inside) qa

/-- Transport freshness to RECEIVED answers; raw fallbacks are never used as
answers of cache hits. This is a local log-transport lemma. -/
theorem first_received (H : Bytes → State) (rs : List Read) (log : List (Bytes × State))
    (mapped : rs.map (received H) = log) (a : Bytes) (r : Read)
    (first : FirstAt rs a r) :
    ∃ (i : Nat), rs[i]? = some r ∧ log[i]? = some (a,H a) ∧
      (∀ (j : Nat), j < i → ∀ (av : Bytes × State), log[j]? = some av → av.1 ≠ a) ∧
      ∀ (j : Nat) (av : Bytes × State), log[j]? = some av → av.1 = a → i ≤ j := by
  obtain ⟨i,hit,addr,fresh,minimal⟩ := first_index rs a r first
  refine ⟨i,hit,?_,?_,?_⟩
  · rw [← mapped,List.getElem?_map,hit]
    simp [received,addr]
  · intro j lt av hj
    rw [← mapped,List.getElem?_map] at hj
    obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp hj
    exact fun same => fresh j lt q hq (by simpa [received,← eq] using same)
  · intro j av hj same
    rw [← mapped,List.getElem?_map] at hj
    obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp hj
    exact minimal j q hq (by simpa [received,← eq] using same)

#print axioms call_index_location
#print axioms drive_index_location
#print axioms first_index
#print axioms first_received
end AspisRR.Round60
end
