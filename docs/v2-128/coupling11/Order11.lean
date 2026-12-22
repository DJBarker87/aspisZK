import History11
noncomputable section
namespace V2.Coupling.History
open Sound.RO Sound.RO.Exchange Refine Settlement
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

-- Include an aborted transaction even when no event survives rollback.
-- The adapter and pool each compute a binding, even on identical bytes.
inductive Prefix where
  | empty
  | carrier (a : Bytes)
  | marker (a b : Bytes)
  | verifier (a b : Bytes) (c : Settlement.Call)
  | adapter (a b : Bytes) (c : Settlement.Call) (d : Bytes)
  | returned (a b : Bytes) (c : Settlement.Call) (d e : Bytes)

def split : Prefix → List Bytes × List Settlement.Call × List Bytes
  | .empty => ([],[],[])
  | .carrier a => ([a],[],[])
  | .marker a b => ([a,b],[],[])
  | .verifier a b c => ([a,b],[c],[])
  | .adapter a b c d => ([a,b],[c],[d])
  | .returned a b c d e => ([a,b],[c],[d,e])

variable (H : MultiRho3.Hash)
def inputs (p : Prefix) :=
  let (a,b,c) := split p
  a ++ b.flatMap (Settlement.keys H) ++ c

def step (p : Prefix) (z : Trace) :=
  let (a,b,c) := split p
  events H c ++ replayList H b (events H a ++ z)

def runs (p : Prefix) := ∀ c ∈ (split p).2.1, Settlement.actual c ≠ .div

theorem sizes (p : Prefix) :
    (split p).1.length + (split p).2.2.length ≤ 4 ∧ (split p).2.1.length ≤ 1 := by
  cases p <;> simp [split]

theorem bound (spec : SHA (block ∘ H)) (p : Prefix) (h : runs p) :
    (inputs H p).length ≤ 1373 := by
  have t := reads H spec _ h
  obtain ⟨a,b⟩ := sizes p
  change ((split p).1 ++ (split p).2.1.flatMap (Settlement.keys H) ++ (split p).2.2).length ≤ 1373
  rw [List.length_append,List.length_append]
  omega

theorem sequence (spec : SHA (block ∘ H)) (ps : List Prefix)
    (live : ∀ p ∈ ps, runs p) (z : Trace) (hz : Consistent (block ∘ H) z) :
    let ks := ps.flatMap (inputs H)
    let tr := ps.foldl (fun u p => step H p u) z
    tr = events H ks ++ z ∧ Consistent (block ∘ H) tr ∧
    tr.length ≤ z.length + 1373 * ps.length := by
  induction ps generalizing z with
  | nil => exact ⟨rfl,hz,by simp⟩
  | cons p ps ih =>
    rw [List.forall_mem_cons] at live
    have one : step H p z = events H (inputs H p) ++ z := by
      unfold step inputs
      dsimp only
      rw [ordered H spec _ live.1 _ (Settlement.extend H _ _ hz)]
      simp only [events,List.reverse_append,List.map_append,List.append_assoc]
    have good : Consistent (block ∘ H) (step H p z) := by
      rw [one]; exact Settlement.extend H _ _ hz
    obtain ⟨eq,con,len⟩ := ih live.2 _ good
    dsimp only [List.foldl_cons,List.flatMap_cons,List.length_cons]
    refine ⟨?_,con,?_⟩
    · rw [eq,one,List.flatMap_cons]
      simp only [events,List.reverse_append,List.map_append,List.append_assoc]
    · have size : (step H p z).length ≤ 1373 + z.length := by
        rw [one,List.length_append,events,List.length_map,List.length_reverse]
        exact Nat.add_le_add_right (bound H spec p live.1) _
      omega

theorem budget (spec : SHA (block ∘ H)) (ps : List Prefix)
    (live : ∀ p ∈ ps, runs p) (z : Trace) (hz : Consistent (block ∘ H) z)
    (n : ps.length ≤ 2^20) (q : z.length ≤ 2^96) (other : ℕ)
    (room : other + 4 * ps.length ≤ 2^28 * 2^20) :
    (ps.foldl (fun u p => step H p u) z).length + other ≤
      2^96 + 1369 * 2^20 + 2^28 * 2^20 := by
  have len := (sequence H spec ps live z hz).2.2
  omega

#print axioms sizes
#print axioms bound
#print axioms sequence
#print axioms budget
end V2.Coupling.History
