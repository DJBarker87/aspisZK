import P5.Transport

noncomputable section
namespace V2.Closeout7
open Finset Sound Sound.RO Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {P X : Type} {L : ℕ} [Fintype X] [Nonempty X]
    (f : Exchange.Tape X L → Fin L → Key P) (bad : Fault P X)
    (price : Key P → ℚ)

/- Condition on every answer except the current one. Causality fixes both the
input and the price before drawing the answer. -/
attribute [-instance] Fintype.decidablePiFintype in
theorem conditional
    (law : ∀ l k, prob (event (bad l k)) ≤ price k) (ok : Causal f) (i : Fin L) :
    prob (event fun w => ¬Safe (logAt f w i.val) (f w i) (w i) ∨
      bad (logAt f w i.val) (f w i) (w i).2) ≤
    (∑ w, (price (f w i) + hashCost i.val)) / Fintype.card (Exchange.Tape X L) := by
  let e := Equiv.piSplitAt i (fun _ => Answer X)
  let z : Answer X := Classical.arbitrary _
  let v := fun r => e.symm (z,r)
  rw [mass_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  conv_lhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_le_sum
  intro r _
  let l := logAt f (v r) i.val
  let k := f (v r) i
  have h := step (fun _ _ => bad l k) (fun _ _ => law l k) l k (size f (v r) i.val)
  rw [mass_eq, div_le_iff₀ (by positivity), mul_comm] at h
  have eq (a : Answer X) (j : Fin L) (hj : j < i) : e.symm (a,r) j = v r j := by
    simp [v,e,Equiv.piSplitAt,hj.ne]
  have here (a : Answer X) : e.symm (a,r) i = a := by simp [e,Equiv.piSplitAt]
  have history (a : Answer X) : logAt f (e.symm (a,r)) i.val = l := prior f ok _ _ i.val (eq a)
  have key (a : Answer X) : f (e.symm (a,r)) i = k := ok i _ _ (eq a)
  simp only [history, key, here,
    sum_const, card_univ, nsmul_eq_mul]
  refine le_trans ?_ h
  apply sum_le_sum
  intro a _
  by_cases ha : ¬Safe l k a ∨ bad l k a.2 <;> simp only [ha, ite_true, ite_false, le_refl]

attribute [-instance] Fintype.decidablePiFintype in
theorem weighted {cap : ℚ}
    (law : ∀ l k, prob (event (bad l k)) ≤ price k) (ok : Causal f)
    (limit : ∀ w, ∑ i, price (f w i) ≤ cap) :
    prob (event fun w => ¬Clean bad (logAt f w L)) ≤ cap + J L := by
  let fail := fun (i : Fin L) (w : Exchange.Tape X L) =>
    ¬Safe (logAt f w i.val) (f w i) (w i) ∨ bad (logAt f w i.val) (f w i) (w i).2
  let c := fun i : Fin L =>
    (∑ w, (price (f w i) + hashCost i.val)) / Fintype.card (Exchange.Tape X L)
  have total : ∑ i, c i ≤ cap + J L := by
    unfold c
    rw [← sum_div, sum_comm, div_le_iff₀ (by positivity), mul_comm,
      ← nsmul_eq_mul, ← card_univ, ← sum_const]
    apply sum_le_sum
    intro w _
    rw [sum_add_distrib, ← hash_budget, ← Fin.sum_univ_eq_sum_range]
    exact add_le_add (limit w) le_rfl
  refine (cover univ (fun i => event (fail i)) c ?_
    (fun i _ => conditional f bad price law ok i)).trans total
  intro w hw
  rw [occurs] at hw
  by_contra hn
  apply hw
  suffices ∀ n, Clean bad (logAt f w n) from this L
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [logAt]
    split
    · rename_i hi
      have clear : ¬fail ⟨n,hi⟩ w :=
        fun he => hn ⟨⟨n,hi⟩,mem_univ _,occurs.mpr he⟩
      unfold next; split
      · exact ih
      · exact ⟨ih,Classical.byContradiction fun h => clear (.inl h),fun h => clear (.inr h)⟩
    · exact ih

#print axioms weighted
end V2.Closeout7
