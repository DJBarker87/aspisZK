import Priv.P9.Nodes
import Priv.P9.Trace

noncomputable section
namespace V2.ZK.Honest.Trial.Lines
open PMF V2.Sound V2.Sound.RO Finset
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable {I : Type} [Inhabited I]

/-- Record new indices in reverse order. With exactly as many words
left as slots, use all the words. A repeated index at this stage
precludes a successful scan. -/
def pick : (n k : ℕ) → Finset I → (Fin n → I) → Fin k → I
  | 0,_,_,_ => fun _ => default
  | _+1,0,_,_ => Fin.elim0
  | n+1,k+1,s,x => if n ≠ k ∧ x 0 ∈ s then pick n (k+1) s (Fin.tail x)
    else Fin.snoc (pick n k (insert (x 0) s) (Fin.tail x)) (x 0)

omit [Inhabited I] in
theorem space (n : ℕ) (x : Fin n → I) (s : Finset I) :
    (collect n x s).card ≤ s.card + n := by
  induction n generalizing s with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect]
    split
    · omega
    have h := ih (Fin.tail x) (insert (x 0) s)
    have u := card_insert_le (x 0) s
    omega

theorem contains (n k : ℕ) (s : Finset I) (x : Fin n → I)
    (size : s.card + k = 21) (ok : (collect n x s).card = 21) :
    ∀ i, i ∈ collect n x s ↔ i ∈ s ∨ ∃ j, pick n k s x j = i := by
  induction n generalizing k s with
  | zero =>
    have z : k = 0 := by rw [collect] at ok; omega
    subst k; simp [collect]
  | succ n ih =>
    cases k with
    | zero =>
      have h : s.card = 21 := by omega
      simp [collect,h]
    | succ k =>
      have h : s.card ≠ 21 := by omega
      rw [collect,if_neg h] at ok ⊢
      rw [pick]
      by_cases a : x 0 ∈ s
      · rw [insert_eq_of_mem a] at ok ⊢
        have b := space n (Fin.tail x) s
        rw [if_pos (show n ≠ k ∧ x 0 ∈ s from ⟨by omega,a⟩)]
        exact ih _ s _ size ok
      · rw [if_neg (fun z => a z.2)]
        intro i
        rw [ih k _ _ (by rw [card_insert_of_notMem a]; omega) ok,mem_insert]
        constructor
        · rintro ((rfl|m)|⟨j,rfl⟩)
          · exact .inr ⟨Fin.last _,Fin.snoc_last ..⟩
          · exact .inl m
          · exact .inr ⟨j.castSucc,Fin.snoc_castSucc ..⟩
        · rintro (m|⟨j,rfl⟩)
          · exact .inl (.inr m)
          cases j using Fin.lastCases with
          | last => rw [Fin.snoc_last]; exact .inl (.inl rfl)
          | cast j => rw [Fin.snoc_castSucc]; exact .inr ⟨j,rfl⟩

def sequence (x : Pool) := pick 64 21 ∅ x.1.2

theorem count {A : Type} [Fintype A] (q : Picked A) : q.val.card = 21 :=
  (mem_powersetCard.mp q.property).2

theorem exactSet (x : Pool) (q : Picked Line₁) (ok : chooseSet x.1.2 = some q) :
    ∀ i, i ∈ q.val ↔ ∃ j, sequence x j = i := by
  have e := (scan_event _ _).mp ok
  have sz := count q
  have h := contains 64 21 ∅ x.1.2 (by simp) (by rw [e]; exact sz)
  rw [e] at h
  simpa only [sequence,notMem_empty,false_or] using h

#print axioms space
#print axioms contains
#print axioms exactSet
end V2.ZK.Honest.Trial.Lines
