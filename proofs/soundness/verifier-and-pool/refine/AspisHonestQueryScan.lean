import AspisHonestQueryWords

/-! Shape proofs for growing a distinct query queryPrefix. No concrete scanner
recurrence is evaluated. -/
set_option autoImplicit false
namespace AspisRefine.HonestQueryScan
open AspisV8R19.Q22WordScan

def queryPrefix (n : Nat) : List Nat := (List.range n).map (4*·)
def segment (n m : Nat) : List Nat := (List.range' n m).map (4*·)

theorem queryPrefix_length (n : Nat) : (queryPrefix n).length = n := by
  simp only [queryPrefix, List.length_map, List.length_range]

theorem queryPrefix_keep (n : Nat) : keep (queryPrefix n) (4*n) = queryPrefix (n+1) := by
  have hn : 4*n ∉ queryPrefix n := by
    intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    omega
  rw [keep, if_neg hn]
  simp only [queryPrefix, List.range_succ, List.map_append, List.map_singleton]

theorem segment_cons (n m : Nat) : segment n (m+1) = 4*n :: segment (n+1) m := by
  simp only [segment, List.range', List.map_cons, Nat.add_comm n 1]

theorem grow (n m : Nat) (bound : n+m ≤ 22) :
    scan ⟨queryPrefix n,n⟩ (segment n m) = (⟨queryPrefix (n+m),n+m⟩,false) := by
  induction m generalizing n with
  | zero => simp only [segment, List.range', List.map_nil, scan, Nat.add_zero]
  | succ m ih =>
    have stop : ¬ ((queryPrefix n).length = 22 ∨ n = 64) := by rw [queryPrefix_length]; omega
    rw [segment_cons, scan, if_neg stop]
    simp only [queryPrefix_keep]
    have h := ih (n+1) (by omega)
    simpa only [show n+1+m = n+(m+1) by omega] using h

theorem scan_append (q : ScanState) (xs ys : List Nat) :
    scan q (xs++ys) = if (scan q xs).2 then scan q xs else scan (scan q xs).1 ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, scan]
    split
    · simp
    · exact ih _

theorem segment_append (n a b : Nat) : segment n (a+b) = segment n a ++ segment (n+a) b := by
  simp only [segment, ← List.range'_append_1, List.map_append]

/-- The first two blocks finish at a boundary without detecting completion.
The third block detects the 22-query queryPrefix before reading its seventh word. -/
theorem third_block : scan ⟨queryPrefix 16,16⟩ (segment 16 8) = (⟨queryPrefix 22,22⟩,true) := by
  rw [show (8:Nat)=6+2 by omega, segment_append, scan_append, grow 16 6 (by omega)]
  simp only [Bool.false_eq_true, ite_false]
  rw [segment_cons]
  exact scan_complete _ _ _ (queryPrefix_length 22)

#print axioms queryPrefix_length
#print axioms queryPrefix_keep
#print axioms segment_cons
#print axioms grow
#print axioms scan_append
#print axioms segment_append
#print axioms third_block
end AspisRefine.HonestQueryScan
