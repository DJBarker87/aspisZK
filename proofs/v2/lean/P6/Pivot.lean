import P5.Dense

namespace V2.Dense.Metered
open Sound Sound.IOP Eliminate
variable {K α : Type} {n m : ℕ}

def tab (f : Fin n → α × ℕ) : (Fin n → α) × ℕ :=
  let a := table f
  (fun i => (a i).1, ∑ i, (a i).2)

def grid (f : Fin n × Fin m → α × ℕ) : (Fin n × Fin m → α) × ℕ :=
  let a := pair f
  (fun i => (a i).1, ∑ i, (a i).2)

theorem tabSpec (f : Fin n → α × ℕ) :
    tab f = (fun i => (f i).1, ∑ i, (f i).2) := by simp [tab,table]

theorem gridSpec (f : Fin n × Fin m → α × ℕ) :
    grid f = (fun i => (f i).1, ∑ i, (f i).2) := by simp [grid,pair,table]

def row (f : Mid ⊕ Channel → K × ℕ) : Eliminate.Row Mid Channel K × ℕ :=
  let l := grid (fun i : Mid => f (.inl i))
  let r := grid (fun i : Channel => f (.inr i))
  (Sum.elim l.1 r.1,l.2+r.2)

theorem rowSpec (f : Mid ⊕ Channel → K) (c : ℕ) :
    row (fun j => (f j,c)) = (f,364*c) := by
  rw [row,gridSpec,gridSpec]
  apply Prod.ext
  · funext i
    cases i <;> rfl
  · simp [← add_mul]

variable [Field K]

def step (A : Aug K) (i k : Mid) : Aug K × ℕ :=
  let B := A ∘ Equiv.swap i k
  let z := (A k (.inl i))⁻¹
  let u := row (fun j => (z * A k j,1))
  let a := grid fun r : Mid => if r = i then (u.1,0) else
    let t := B r (.inl i)
    row fun j => (B r j - t * u.1 j,2)
  (a.1,1+u.2+a.2)

theorem stepSpec (A : Aug K) (i k : Mid) :
    step A i k = (pivot A i k,186005) := by
  unfold step
  simp only [rowSpec,gridSpec]
  apply Prod.ext
  · funext r j
    simp only [pivot]
    split <;> rfl
  · dsimp only
    have h (r : Mid) :
        (if r = i then 0 else 364*2 : ℕ) = 728 - if r = i then 728 else 0 := by
      split <;> decide
    simp only [apply_ite Prod.snd,h]
    rw [Finset.sum_tsub_distrib Finset.univ (show ∀ x : Mid, x ∈ Finset.univ → (if x = i then 728 else 0 : ℕ) ≤ 728 by intros; split <;> simp)]
    simp

#print axioms tabSpec
#print axioms gridSpec
#print axioms rowSpec
#print axioms stepSpec
end V2.Dense.Metered
