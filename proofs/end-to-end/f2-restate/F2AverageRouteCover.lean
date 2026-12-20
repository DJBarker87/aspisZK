import F2AverageRouteSplit

/-! A finite support cover for ordered public replies. Both branches
share the query prefix. A forced answer costs no branch. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical F2Fac F2Reduction F2WitnessIdeal

def leaves : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | m+1, d+1 => leaves m (d+1) + leaves m d

theorem leaves_zero (m : Nat) : leaves m 0 = 1 := by cases m <;> rfl

theorem leaves_pos (m d : Nat) : 1 ≤ leaves m d := by
  induction m generalizing d with
  | zero => exact le_rfl
  | succ m ih =>
    cases d with
    | zero => exact le_rfl
    | succ d => rw [leaves]; exact (ih _).trans (Nat.le_add_right _ _)

theorem leaves_power (m d : Nat) : leaves m d ≤ (m+1)^d := by
  induction m generalizing d with
  | zero => simp [leaves]
  | succ m ih =>
    cases d with
    | zero => simp [leaves]
    | succ d =>
      rw [leaves]
      apply (Nat.add_le_add (ih _) (ih _)).trans
      rw [pow_succ,pow_succ,← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

variable {J : Type} (f : Forecast)

def Covers (p : Tree J) (P : Family) (m d : Nat) (l : List Replies) :=
  ∀ t, P t → (effort f t p P).1 ≤ m → (effort f t p P).2 ≤ d →
    replies (answer t) p ∈ l

def prepend (q : Query) (b : Bool) (l : List Replies) := l.map (List.cons (reply q b))

theorem prepend_mem (P : Family) (q : Query) (k : Option AspisRR.Public → Tree J)
    (b : Bool) (m d : Nat) (l : List Replies)
    (hl : Covers f (k (reply q b)) (keep P q b) m d l)
    (t : Table) (ht : P t) (hb : hit t q = b)
    (hm : (effort f t (k (reply q b)) (keep P q b)).1 ≤ m)
    (hd : (effort f t (k (reply q b)) (keep P q b)).2 ≤ d) :
    replies (answer t) (.pub q k) ∈ prepend q b l := by
  rw [replies,answer_eq,hb]
  exact List.mem_map_of_mem (hl t ⟨ht,hb⟩ hm hd)

theorem forced (P : Family) (q : Query) (k : Option AspisRR.Public → Tree J)
    (b : Bool) (m d : Nat) (l : List Replies)
    (hl : Covers f (k (reply q b)) (keep P q b) m d l)
    (h : ¬ possible P q (!b)) :
    Covers f (.pub q k) P m d (prepend q b l) := by
  intro t ht hm hd
  have hb : hit t q = b := by
    by_contra he
    apply h
    exact ⟨t,ht,by cases b <;> simpa using he⟩
  rw [effort,hb,ite_eq_right h] at hm hd
  exact prepend_mem f P q k b m d l hl t ht hb hm hd

#print axioms leaves_zero
#print axioms leaves_pos
#print axioms leaves_power
#print axioms prepend_mem
#print axioms forced
end AspisE2E.F2Average.Routing
