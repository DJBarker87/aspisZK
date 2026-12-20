import P4.Schedule

open scoped Classical
noncomputable section
namespace V2.Sound.RO.Exchange

variable {Q : ℕ} {J X P : Type}

abbrev Words (n : ℕ) := Fin n → Digest
abbrev Supply (n : ℕ) (J : Type) := Words n × (J → Digest)
abbrev Route (n : ℕ) (J : Type) := (i : Fin n) → Words i.val → Option J

def past (i : Fin Q) (w : Words Q) : Words i.val :=
  fun j => w ⟨j.val,lt_trans j.isLt i.isLt⟩

def trade (i : Fin Q) (j : Option J) (w : Supply Q J) : Supply Q J :=
  match j with
  | none => w
  | some k => (Function.update w.1 i (w.2 k),Function.update w.2 k (w.1 i))

theorem earlier (i : Fin Q) (j : Option J) (w : Supply Q J) :
    past i (trade i j w).1 = past i w.1 := by
  cases j with
  | none => rfl
  | some k =>
    funext r
    exact Function.update_of_ne (ne_of_lt (show
      (⟨r.val,lt_trans r.isLt i.isLt⟩ : Fin Q) < i from r.isLt)) _ _

theorem twice (i : Fin Q) (j : Option J) (w : Supply Q J) :
    trade i j (trade i j w) = w := by
  cases j <;> simp [trade]

variable (route : Route Q J)

/-- The choice depends only on answers already exposed. The current
ordinary word takes the place of the reserved word in the inverse. -/
def swap (i : Fin Q) : Equiv.Perm (Supply Q J) :=
  (show Function.Involutive (fun w : Supply Q J => trade i (route i (past i w.1)) w) from
    fun w => by simp only [earlier,twice]).toPerm

def shuffle : ℕ → Equiv.Perm (Supply Q J)
  | 0 => Equiv.refl _
  | n+1 => if hn : n < Q then (shuffle n).trans (swap route ⟨n,hn⟩) else shuffle n

def answers (w : Supply Q J) := (shuffle route Q w).1

theorem stable (w : Supply Q J) (i : Fin Q) (n : ℕ) (hn : n ≤ Q) (hi : i.val < n) :
    (shuffle route n w).1 i = answers route w i := by
  unfold answers
  suffices ∀ t, n ≤ t → t ≤ Q → (shuffle route n w).1 i = (shuffle route t w).1 i from
    this Q hn le_rfl
  intro t ht
  induction t,ht using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ t ht ih =>
    intro h
    rw [ih (by omega),shuffle,dif_pos (show t < Q from h),Equiv.trans_apply]
    let k : Fin Q := ⟨t,h⟩
    change _ = (trade k (route k _) _).1 i
    have ne : i ≠ k := ne_of_lt (show i < k from Nat.lt_of_lt_of_le hi ht)
    cases route k (past k (shuffle route t w).1) <;> simp [trade,ne]

theorem reveal (w : Supply Q J) (i : Fin Q)
    (unused : ∀ j : Fin Q, j < i → ∀ k, route i (past i (answers route w)) = some k →
      route j (past j (answers route w)) ≠ some k) :
    answers route w i =
      (route i (past i (answers route w))).elim (w.1 i) w.2 := by
  have history (j : Fin Q) : past j (shuffle route j.val w).1 = past j (answers route w) := by
    funext l
    exact stable route w _ _ j.isLt.le l.isLt
  have atStep (j : Fin Q) : shuffle route (j.val+1) w =
      trade j (route j (past j (answers route w))) (shuffle route j.val w) := by
    rw [shuffle,dif_pos j.isLt,Equiv.trans_apply,← history]
    rfl
  have untouched (t : ℕ) (ht : t ≤ i.val) :
      (shuffle route t w).1 i = w.1 i ∧
      ∀ k, route i (past i (answers route w)) = some k → (shuffle route t w).2 k = w.2 k := by
    induction t with
    | zero => exact ⟨rfl,fun _ _ => rfl⟩
    | succ t ih =>
      let j : Fin Q := ⟨t,by omega⟩
      obtain ⟨a,b⟩ := ih (by omega)
      have lt : j < i := ht
      change (shuffle route (j.val+1) w).1 i = _ ∧ _
      rw [atStep]
      cases he : route j (past j (answers route w)) with
      | none => exact ⟨a,b⟩
      | some k =>
        refine ⟨(Function.update_of_ne (Ne.symm lt.ne) _ _).trans a,?_⟩
        intro l hl
        have ne : l ≠ k := by rintro rfl; exact unused j lt l hl he
        exact (Function.update_of_ne ne _ _).trans (b l hl)
  rw [← stable route w i (i.val+1) i.isLt (by omega),atStep]
  obtain ⟨a,b⟩ := untouched i.val le_rfl
  cases he : route i (past i (answers route w)) with
  | none => exact a
  | some k => simpa [trade] using b k he

variable [Fintype J] [Fintype X] [Nonempty X]

theorem law (E : Words Q → Prop) :
    prob (event fun w => E (answers route w)) = prob (event E) := by
  rw [show (fun w => E (answers route w)) = (fun w => E (shuffle route Q w).1) from rfl,
    transport (shuffle route Q) (fun v => E v.1)]
  have h := independent E (fun _ : J → Digest => True)
  simpa [prob,event,Fintype.card_prod] using h

#print axioms earlier
#print axioms twice
#print axioms stable
#print axioms reveal
#print axioms law
end V2.Sound.RO.Exchange
