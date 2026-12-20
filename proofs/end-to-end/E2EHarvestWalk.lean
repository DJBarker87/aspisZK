import E2EPoolPoseidonBridge
import E2ELeafProvenanceInvariant
import E2EHarvestForest

/-! Chronological updates with the newest-first list convention of PoolTreeStateInv. -/
set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisRefine.BorrowFix12 AspisE2E.LeafProvenance AspisE2E.LeafTreeCore
open AspisE2E.PoolPoseidonBridge AspisE2E.UtxoConservation

abbrev Raw := Fin 8 → List Digest12

def mapped (xs : Raw) : History := fun i => (xs i).map digest12ToM31

theorem capacity {p m b keys xs es ss st} (v : PoolTreeStateInv p m b keys xs es ss st)
    (i : Fin 8) : (xs i).length ≤ 2^20 := by
  obtain ⟨_, _, lane⟩ := v.lanesValid i
  exact Nat.le_trans (Nat.le_of_eq lane.1) lane.2.1

inductive Walk {pool master : solana_pubkey.Pubkey} :
    Nat → Raw → Raw → List InsertedLeafEvent → List (RecordedForestSnapshot pool master) → Prop where
  | nil (xs) : Walk 0 xs xs [] []
  | cons {n xs mid ys now tail}
      {sn rest : List (RecordedForestSnapshot pool master)}
      (step : LaneHistoryStep xs mid now)
      (cap : ∀ i, (mid i).length ≤ 2^20)
      (same : ∀ s ∈ sn, s.laneLeaves = xs)
      (next : Walk n mid ys tail rest) :
      Walk (n+1) xs ys (tail ++ now) (rest ++ sn)

theorem mapped_append (xs : Raw) (ev : InsertedLeafEvent) :
    mapped (fun i => if i = ev.lane then xs ev.lane ++ [ev.pairLeaf] else xs i) =
      replaceLane (mapped xs) ev.lane (mapped xs ev.lane ++ [digest12ToM31 ev.pairLeaf]) := by
  funext i
  by_cases h : i = ev.lane <;> simp [mapped, replaceLane, h]

theorem advance_event (a : Log) (t : Lanes) (xs : Raw) (ev : InsertedLeafEvent)
    (valid : Valid a t (mapped xs))
    (cap : ∀ i, (if i = ev.lane then xs ev.lane ++ [ev.pairLeaf] else xs i).length ≤ 2^20) :
    let v := run (advance t ev.lane (xs ev.lane).length (digest12ToM31 ev.pairLeaf))
    v.1.length ≤ 20 ∧ Valid (a ++ v.1) (replaceLane t ev.lane v.2)
      (mapped (fun i => if i = ev.lane then xs ev.lane ++ [ev.pairLeaf] else xs i)) := by
  have c := cap ev.lane
  simp only [ite_true, List.length_append, List.length_singleton] at c
  have sz : (mapped xs ev.lane).length = (xs ev.lane).length := by simp only [mapped, List.length_map]
  have result := advance_valid a t _ valid ev.lane (digest12ToM31 ev.pairLeaf)
    (by rw [sz]; exact c)
  rw [sz] at result
  rw [mapped_append]
  exact result

#print axioms advance_event
#print axioms capacity
end AspisE2E.HarvestCache
