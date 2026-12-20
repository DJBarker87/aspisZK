import P6.Pivot

namespace V2.Dense.Metered
open Sound Sound.IOP Eliminate
variable {K : Type} [Field K] [DecidableEq K]

def search (p : Mid → Bool) : List Mid → Option Mid × ℕ
  | [] => (none,0)
  | i::l => if p i then (some i,1) else
    let t := search p l
    (t.1,1+t.2)

theorem searchSpec (p : Mid → Bool) (l : List Mid) :
    (search p l).1 = l.find? p ∧ (search p l).2 ≤ l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    rw [search,List.find?_cons,List.length_cons]
    cases p i <;> simp [ih.1]; omega

def solve (A : Aug K) : List Mid → Option (Aug K) × ℕ × ℕ
  | [] => (some A,0,0)
  | i::l =>
    let r := search (fun k => decide (A k (.inl i) ≠ 0)) (i::l)
    match r.1 with
    | none => (none,0,r.2)
    | some k =>
      let a := step A i k
      let t := solve a.1 l
      (t.1,a.2+t.2.1,r.2+t.2.2)

theorem solveSpec (A : Aug K) (l : List Mid) :
    (solve A l).1 = sweep A l ∧ (solve A l).2.1 ≤ l.length * 186005 ∧
    2*(solve A l).2.2 ≤ l.length*(l.length+1) := by
  induction l generalizing A with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons i l ih =>
    obtain ⟨he,hb⟩ := searchSpec (fun k => decide (A k (.inl i) ≠ 0)) (i::l)
    rw [solve,sweep]
    dsimp only
    rw [he]
    rw [List.length_cons] at hb ⊢
    rw [show (l.length+1)*(l.length+1+1) = l.length*(l.length+1)+2*(l.length+1) by ring]
    simp only [ne_eq] at hb ⊢
    split <;> rename_i eq <;> rw [eq]
    · exact ⟨rfl,Nat.zero_le _,by dsimp; omega⟩
    · rename_i k
      rw [stepSpec]
      obtain ⟨a,b,c⟩ := ih (pivot A i k)
      exact ⟨a,by dsimp; omega,by dsimp; omega⟩

theorem allSpec (A : Aug K) :
    (solve A order).1 = (calculate A).1 ∧ (solve A order).2.1 ≤ 47617280 ∧
      (solve A order).2.2 ≤ 32896 := by
  obtain ⟨a,b,c⟩ := solveSpec A order
  rw [order,List.length_ofFn] at b c
  refine ⟨?_,b,?_⟩
  · rw [calculate,(accounting _ _ stored _ _ _).1,stored,a]
  · unfold order
    omega

#print axioms searchSpec
#print axioms solveSpec
#print axioms allSpec
end V2.Dense.Metered
