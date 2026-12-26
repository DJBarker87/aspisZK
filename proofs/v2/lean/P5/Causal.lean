import P5.Packing

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange

variable {P X : Type} {Q : ℕ}
abbrev Tape (X : Type) (Q : ℕ) := Fin Q → Answer X

def Causal (f : Tape X Q → Fin Q → Key P) :=
  ∀ i x y, (∀ j, j < i → x j = y j) → f x i = f y i

variable (f : Tape X Q → Fin Q → Key P)

def logAt (w : Tape X Q) : ℕ → Log P X
  | 0 => []
  | n+1 => if h : n < Q then next (logAt w n) (f w ⟨n,h⟩) (w ⟨n,h⟩) else logAt w n

theorem prior (ok : Causal f) (w v : Tape X Q) (t : ℕ)
    (same : ∀ j : Fin Q, j.val < t → w j = v j) : logAt f w t = logAt f v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [logAt,logAt,ih (fun j hj => same j (by omega))]
    split
    · rename_i ht
      rw [ok ⟨t,ht⟩ w v (fun j hj => same j (Nat.lt_succ_of_lt hj)),
        same ⟨t,ht⟩ (Nat.lt_succ_self _)]
    · rfl

theorem size (w : Tape X Q) (t : ℕ) : (logAt f w t).length ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [logAt]
    split
    · unfold next; split
      · omega
      · exact Nat.succ_le_succ ih
    · omega

theorem first (w : Tape X Q) (i : Fin Q) (newKey : ∀ j, j < i → f w j ≠ f w i) :
    At (logAt f w Q) (logAt f w i.val) (f w i) (w i) := by
  have absent (t : ℕ) (ht : t ≤ i.val) : ¬∃ b, (f w i,b) ∈ logAt f w t := by
    induction t with
    | zero => simp [logAt]
    | succ t ih =>
      rw [logAt,dif_pos (show t < Q by omega),next]
      split
      · exact ih (by omega)
      · rintro ⟨b,hb⟩
        rcases List.mem_cons.mp hb with eq|old
        · exact newKey ⟨t,by omega⟩ ht (congrArg Prod.fst eq.symm)
        · exact ih (by omega) ⟨b,old⟩
  suffices ∀ t, i.val+1 ≤ t → At (logAt f w t) (logAt f w i.val) (f w i) (w i)
    from this Q i.isLt
  intro t ht
  induction t,ht using Nat.le_induction with
  | base =>
    rw [logAt,dif_pos i.isLt,next,if_neg (absent _ le_rfl)]
    exact ⟨[],rfl⟩
  | succ t ht ih =>
    rw [logAt]
    split
    · unfold next
      split
      · exact ih
      · obtain ⟨l,hl⟩ := ih
        exact ⟨_::l,by rw [List.cons_append,← hl]⟩
    · exact ih

variable [Fintype X] [Nonempty X] (bad : Fault P X)

attribute [-instance] Fintype.decidablePiFintype in
theorem bound {ε : ℚ} (law : ∀ l k, prob (event (bad l k)) ≤ ε) (ok : Causal f) :
    prob (event fun w => ¬Clean bad (logAt f w Q)) ≤ Q*ε + J Q := by
  let fail := fun (i : Fin Q) (w : Tape X Q) =>
    ¬Safe (logAt f w i.val) (f w i) (w i) ∨ bad (logAt f w i.val) (f w i) (w i).2
  have one (i : Fin Q) : prob (event (fail i)) ≤ ε + hashCost i.val := by
    let e := Equiv.piSplitAt i (fun _ => Answer X)
    let z : Answer X := Classical.arbitrary _
    let v := fun r => e.symm (z,r)
    have h := sections e (fun r => event fun a => ¬Safe (logAt f (v r) i.val) (f (v r) i) a ∨
        bad (logAt f (v r) i.val) (f (v r) i) a.2)
      (fun r => step bad law (logAt f (v r) i.val) (f (v r) i) (size f _ _))
    apply le_trans _ h
    apply prob_mono
    intro w hw
    simp only [occurs] at hw ⊢
    have eq (j : Fin Q) (hj : j < i) : w j = v (e w).2 j := by
      simp [v,e,Equiv.piSplitAt,hj.ne]
    unfold fail at hw
    rw [prior f ok w _ i.val eq,ok i w _ eq] at hw
    exact hw
  have sum : ∑ i : Fin Q, (ε + hashCost i.val) = Q*ε + J Q := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← hash_budget,
      ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [← sum]
  refine cover univ (fun i => event (fail i)) _ ?_ (fun i _ => one i)
  intro w hw
  rw [occurs] at hw
  by_contra hn
  apply hw
  suffices ∀ n, Clean bad (logAt f w n) from this Q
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

#print axioms prior
#print axioms size
#print axioms first
#print axioms bound
end V2.Sound.RO.Exchange
