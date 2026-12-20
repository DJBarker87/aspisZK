import Sound.Sampler
open Finset Polynomial
open scoped Classical
noncomputable section
namespace V2.Sound

variable {A K : Type} [Fintype A] [Nonempty A] [Field K] {n d l : ℕ}

/-- At most l candidate discrepancies, possibly zero. Only cancellation
of a nonzero discrepancy counts as an error. -/
abbrev Polys (K : Type) [Field K] (l d : ℕ) := Fin l → {f : K[X] // f.natDegree ≤ d}

def cancel (f : Polys K l d) (x : K) : Prop :=
  ∃ j, (f j).val ≠ 0 ∧ (f j).val.eval x = 0

variable [Fintype K]
omit [Nonempty A] [Fintype K] in
theorem cancels (f : Polys K l d) {r : ℚ} (hr : 0 ≤ r)
    (z : A → K) (inj : Function.Injective z) (h : 1 / (Fintype.card A : ℚ) ≤ r) :
    prob (event fun a => cancel f (z a)) ≤ d * (l:ℚ) * r := by
  have b (j : Fin l) :
      prob (event fun a => z a ∈ (f j).val.roots.toFinset) ≤ d * r := by
    apply atom_hit hr (draw := z) _ _ ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (f j).property)) (by simp only [occurs]; exact fun _ => id)
    intro x
    refine le_trans ?_ h
    unfold prob
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Finset.card_le_one.mpr fun _ ha _ hb =>
      inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) :
      ({a | z a = x} : Finset A).card ≤ 1)
  rw [mul_comm (d:ℚ), mul_assoc]
  conv_rhs => lhs; rw [← Fintype.card_fin l, ← card_univ]
  apply charge univ _ _ (fun j _ => b j)
  intro a ha
  obtain ⟨j,hn,he⟩ := occurs.mp ha
  exact ⟨j,mem_univ _,occurs.mpr (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he))⟩



/-- The first polynomial is the product of up to 133 degree-24 differences.
The second may depend on λ and combines the denominator and numerator tests. -/
abbrev CopyTrial (K : Type) [Field K] := Polys K 1 3192 × (K → Polys K 1 532)

def conceal (t : CopyTrial K) (w : K × K) :=
  cancel t.1 w.1 ∨ cancel (t.2 w.1) w.2

theorem conceal_bound (t : CopyTrial K) (h : 1 / (Fintype.card K : ℚ) ≤ atom) :
    prob (event (conceal t)) ≤ 3724 * atom := by
  have a := sections (Equiv.refl (K × K)) (fun _ => event (cancel t.1))
    (fun _ => cancels t.1 atom_nonneg id Function.injective_id h)
  have b := sections (Equiv.prodComm K K) (fun x => event (cancel (t.2 x)))
    (fun x => cancels (t.2 x) atom_nonneg id Function.injective_id h)
  apply le_trans _ ((prob_join a b).trans_eq (by push_cast; ring))
  apply prob_mono
  intro w hw
  simp only [mem_union, occurs, Equiv.refl_apply, Equiv.prodComm_apply] at *
  exact hw

abbrev Copies (K : Type) [Field K] := Fin 469 → CopyTrial K × CopyTrial K

def both (t : Copies K) (w : (K × K) × K × K) :=
  ∃ j, conceal (t j).1 w.1 ∧ conceal (t j).2 w.2

theorem copies_bound (t : Copies K) (h : 1 / (Fintype.card K : ℚ) ≤ atom) :
    prob (event (both t)) ≤ 469 * (3724 * atom)^2 := by
  let D := fun j => event fun w : (K × K) × K × K =>
    conceal (t j).1 w.1 ∧ conceal (t j).2 w.2
  have b (j) : prob (D j) ≤ (3724 * atom)^2 := by
    unfold D
    rw [independent (conceal (t j).1) (conceal (t j).2), sq]
    exact mul_le_mul (conceal_bound _ h) (conceal_bound _ h)
      (by unfold prob; positivity) (mul_nonneg (by norm_num) atom_nonneg)
  have sz : ((univ : Finset (Fin 469)).card : ℚ) = 469 := by simp
  rw [← sz]
  apply charge univ D _ (fun i _ => b i)
  intro w hw
  obtain ⟨j,hj⟩ := occurs.mp hw
  exact ⟨j,mem_univ _,occurs.mpr hj⟩


def earlier (i : Fin n) (rest : {j : Fin n // j ≠ i} → A) (defaultValue : A) :
    Fin n → A := fun j => if h : j < i then rest ⟨j,h.ne⟩ else defaultValue

def prefixAt (i : Fin n) (w : Fin n → A) : Fin n → A :=
  earlier i ((Equiv.funSplitAt i A) w).2 (Classical.arbitrary A)

omit [Field K] [Fintype K] in
theorem prefix_fresh (i : Fin n) (z : A → K) (inj : Function.Injective z) {r : ℚ}
    (h : 1 / (Fintype.card A : ℚ) ≤ r) :
    Fresh (prefixAt i) (fun w => z (w i)) r :=
  independent_draw (Equiv.funSplitAt i A) (fun t => earlier i t (Classical.arbitrary A)) z inj h

abbrev Sequence (A K : Type) [Field K] (n l d : ℕ) := Fin n → (Fin n → A) → Polys K l d

def erased (z : A → K) (t : Sequence A K n l d) (w : Fin n → A) :=
  ∃ i, cancel (t i (prefixAt i w)) (z (w i))

omit [Fintype K] in
theorem sequence_bound (z : A → K) (inj : Function.Injective z) {r : ℚ} (hr : 0 ≤ r)
    (h : 1 / (Fintype.card A : ℚ) ≤ r) (t : Sequence A K n l d) :
    prob (event (erased z t)) ≤ n * (d:ℚ) * l * r := by
  let D := fun i => event fun w : Fin n → A => cancel (t i (prefixAt i w)) (z (w i))
  have b (i) : prob (D i) ≤ d * (l:ℚ) * r := by
    have e := sections (Equiv.funSplitAt i A)
      (fun s => event fun a => cancel (t i (earlier i s (Classical.arbitrary A))) (z a))
      (fun _ => cancels _ hr z inj h)
    apply le_trans _ e
    apply prob_mono
    intro w hw
    simp only [D, occurs] at hw ⊢
    exact hw
  rw [show n * (d:ℚ) * l * r = n * (d * (l:ℚ) * r) by ring]
  conv_rhs => lhs; rw [← Fintype.card_fin n, ← card_univ]
  apply charge univ D _ (fun i _ => b i)
  intro w hw
  obtain ⟨i,hi⟩ := occurs.mp hw
  exact ⟨i,mem_univ _,occurs.mpr hi⟩

structure Rounds (K : Type) [Field K] where
  sent : Fin 10 → (Fin 10 → K) → {f : K[X] // f.natDegree ≤ 27}
  truth : Fin 10 → Fin 469 → (Fin 10 → K) → {f : K[X] // f.natDegree ≤ 27}

def wrong (t : Rounds K) (w : Fin 10 → K) :=
  ∃ i j, let s := (t.sent i (prefixAt i w)).val
         let v := (t.truth i j (prefixAt i w)).val
         s.eval 0 + s.eval 1 ≠ v.eval 0 + v.eval 1 ∧ s.eval (w i) = v.eval (w i)

theorem rounds_bound (t : Rounds K) (h : 1 / (Fintype.card K : ℚ) ≤ atom) :
    prob (event (wrong t)) ≤ 270 * 469 * atom := by
  apply wrong_claim (le_refl 469) prefixAt (fun i w => w i) atom_nonneg
    (fun i => prefix_fresh i id Function.injective_id h)
    (fun i s => (t.sent i s).val) (fun i j s => (t.truth i j s).val)
    (fun i s => (t.sent i s).property) (fun i j s => (t.truth i j s).property)
  intro w hw
  obtain ⟨i,j,ne,he⟩ := occurs.mp hw
  exact ⟨i,j,_,rfl,ne.symm,he⟩

def mismatch (t : Rounds K) (w : Fin 10 → K) (j : Fin 469) (i : Fin 10) :=
  let s := (t.sent i (prefixAt i w)).val
  let v := (t.truth i j (prefixAt i w)).val
  s.eval 0 + s.eval 1 ≠ v.eval 0 + v.eval 1

def equalAt (t : Rounds K) (w : Fin 10 → K) (j : Fin 469) (i : Fin 10) :=
  (t.sent i (prefixAt i w)).val.eval (w i) = (t.truth i j (prefixAt i w)).val.eval (w i)

/-- The partial sums are consistent if an unequal output propagates
to unequal Boolean sums in the next round. -/
def falseSum (t : Rounds K) (w : Fin 10 → K) :=
  ∃ j, mismatch t w j 0 ∧
    (∀ i : Fin 9, ¬ equalAt t w j i.castSucc → mismatch t w j i.succ) ∧
    equalAt t w j (Fin.last 9)

omit [Fintype K] in
theorem locate (t : Rounds K) (w : Fin 10 → K) (bad : falseSum t w) : wrong t w := by
  obtain ⟨j,start,step,finish⟩ := bad
  by_contra h
  have all (i : Fin 10) : mismatch t w j i := by
    induction i using Fin.induction with
    | zero => exact start
    | succ i ih => exact step i fun eq => h ⟨_,j,ih,eq⟩
  exact h ⟨_,j,all _,finish⟩

#print axioms locate
#print axioms copies_bound
#print axioms sequence_bound
#print axioms rounds_bound
end V2.Sound
