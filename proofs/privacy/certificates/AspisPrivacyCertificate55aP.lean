import AspisRR151Cells
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Certificate pass 8, part a (suffix 55): the Round151 selected-window bound for a PRODUCT law with
per-coordinate atom bounds (coordinates of min-entropy h as well as uniform ones).

Round150/151 prove, for the UNIFORM product on `(j : J) -> A j`, that
  mean (safe /\ exists j in actual, u j in windows)  <=  P * sum_{j in actual} W_j / (|A_j| - W_j).
The probabilistic content sits in three places only: the class sum, the stable-cell disintegration
and the one-coordinate window bound.  Here the same three steps are redone for a weight
`pw nu u = prod_j nu j (u j)` (each `nu j` a probability vector) whose coordinates satisfy
`nu j a <= p j`.  The result has the coordinate factor `W_j * p_j` (a union bound over the window)
in place of `W_j / (|A_j| - W_j)`; for the uniform law `p_j = 1/|A_j|`, which is smaller.
No uniformity, no conditional-uniformity premise: the premises are exactly independence of the
coordinates (the product form) and the atom bounds. -/
set_option autoImplicit false
noncomputable section
namespace PTOP.Weighted55P
open scoped BigOperators
open AspisRR.Round150 AspisRR.Round150.StableSelection AspisRR.Round151
attribute [local instance] Classical.propDecidable

section Pi
variable {T : Type} [Fintype T] [DecidableEq T] {B : T → Type} [∀ t, Fintype (B t)]

theorem sum_pi_prod (g : ∀ t, B t → ℚ) :
    ∑ z : (∀ t, B t), ∏ t, g t (z t) = ∏ t, ∑ b, g t b := by
  have := Finset.prod_univ_sum (fun t => (Finset.univ : Finset (B t))) g
  rw [Fintype.piFinset_univ] at this
  exact this.symm

/-- One coordinate of a product weight: the marginal. -/
theorem pi_marginal (ν : ∀ t, B t → ℚ) (hν : ∀ t, ∑ b, ν t b = 1) (j : T) (F : B j → ℚ) :
    ∑ z : (∀ t, B t), (∏ t, ν t (z t)) * F (z j) = ∑ b, ν j b * F b := by
  let ν' : ∀ t, B t → ℚ := Function.update ν j (fun b => ν j b * F b)
  have h1 : ∀ z : (∀ t, B t), ∏ t, ν' t (z t) = (∏ t, ν t (z t)) * F (z j) := by
    intro z
    rw [← Finset.mul_prod_erase Finset.univ (fun t => ν' t (z t)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun t => ν t (z t)) (Finset.mem_univ j)]
    have e1 : ν' j (z j) = ν j (z j) * F (z j) := by simp [ν']
    have e2 : ∏ t ∈ Finset.univ.erase j, ν' t (z t) = ∏ t ∈ Finset.univ.erase j, ν t (z t) := by
      apply Finset.prod_congr rfl
      intro t ht
      have : t ≠ j := (Finset.mem_erase.mp ht).1
      simp [ν', Function.update_of_ne this]
    rw [e1, e2]; ring
  have h2 : ∀ t, ∑ b, ν' t b = if t = j then ∑ b, ν j b * F b else 1 := by
    intro t
    by_cases h : t = j
    · subst h; simp [ν']
    · simp [ν', Function.update_of_ne h, hν t, h]
  calc ∑ z : (∀ t, B t), (∏ t, ν t (z t)) * F (z j) = ∑ z : (∀ t, B t), ∏ t, ν' t (z t) := by
        apply Finset.sum_congr rfl; intro z _; rw [h1]
    _ = ∏ t, ∑ b, ν' t b := sum_pi_prod ν'
    _ = ∑ b, ν j b * F b := by
        rw [Finset.prod_eq_single j (fun t _ ht => by rw [h2 t, if_neg ht])
          (fun h => absurd (Finset.mem_univ j) h), h2 j, if_pos rfl]

end Pi

section Cells
variable {J : Type} [Fintype J] [DecidableEq J] {A : J → Type} [∀ j, Fintype (A j)]
  [∀ j, Nonempty (A j)]

/-- The product weight. -/
def pw (ν : ∀ j, A j → ℚ) (u : ∀ j, A j) : ℚ := ∏ j, ν j (u j)

theorem pw_nonneg (ν : ∀ j, A j → ℚ) (hν0 : ∀ j a, 0 ≤ ν j a) (u : ∀ j, A j) : 0 ≤ pw ν u :=
  Finset.prod_nonneg (fun j _ => hν0 j (u j))

theorem pw_sum (ν : ∀ j, A j → ℚ) (hν : ∀ j, ∑ a, ν j a = 1) : ∑ u, pw ν u = 1 := by
  unfold pw
  rw [sum_pi_prod (fun j a => ν j a)]
  simp [hν]

/-- Inside one stable cell the weight factors: the unselected coordinates are frozen at `u`,
the selected ones range over their whole product. -/
theorem cell_sum (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (ν : ∀ j, A j → ℚ) (u : (j : J) → A j) (f : ((j : J) → A j) → ℚ) :
    ∑ v, (if Cell select u v then pw ν v * f v else 0) =
      (∏ j : {j // j ∉ select u}, ν j.1 (u j.1)) *
      ∑ z : (j : {j // j ∈ select u}) → A j.1,
        (∏ j : {j // j ∈ select u}, ν j.1 (z j)) * f ((cellEquiv select stable u) z).1 := by
  have sum : (∑ v, if Cell select u v then pw ν v * f v else 0) =
      ∑ v : {v // Cell select u v}, pw ν v.1 * f v.1 := by
    simpa only [Finset.sum_filter] using
      (Finset.sum_subtype (Finset.univ.filter (Cell select u)) (by simp) (fun v => pw ν v * f v))
  rw [sum, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (cellEquiv select stable u) _ _ (fun z => ?_)
  have e1 : ∏ j : {j // j ∈ select u}, ν j.1 (((cellEquiv select stable u) z).1 j.1) =
      ∏ j : {j // j ∈ select u}, ν j.1 (z j) :=
    Finset.prod_congr rfl (fun j _ => by simp [cellEquiv, j.2])
  have e2 : ∏ j : {j // j ∉ select u}, ν j.1 (((cellEquiv select stable u) z).1 j.1) =
      ∏ j : {j // j ∉ select u}, ν j.1 (u j.1) :=
    Finset.prod_congr rfl (fun j _ => by simp [cellEquiv, j.2])
  have key := Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ select u)
    (fun j => ν j (((cellEquiv select stable u) z).1 j))
  have hp : pw ν ((cellEquiv select stable u) z).1 =
      (∏ j : {j // j ∉ select u}, ν j.1 (u j.1)) *
        ∏ j : {j // j ∈ select u}, ν j.1 (z j) := by
    calc pw ν ((cellEquiv select stable u) z).1
        = (∏ j : {j // j ∈ select u}, ν j.1 (((cellEquiv select stable u) z).1 j.1)) *
          ∏ j : {j // j ∉ select u}, ν j.1 (((cellEquiv select stable u) z).1 j.1) := by
          unfold pw; convert key.symm
      _ = (∏ j : {j // j ∈ select u}, ν j.1 (z j)) *
          ∏ j : {j // j ∉ select u}, ν j.1 (u j.1) := by rw [e1, e2]
      _ = _ := by ring
  rw [hp]; ring

theorem cell_mass (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (ν : ∀ j, A j → ℚ) (hν : ∀ j, ∑ a, ν j a = 1) (u : (j : J) → A j) :
    ∑ v, (if Cell select u v then pw ν v else 0) =
      ∏ j : {j // j ∉ select u}, ν j.1 (u j.1) := by
  have := cell_sum select stable ν u (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  rw [sum_pi_prod (B := fun j : {j // j ∈ select u} => A j.1) (fun j a => ν j.1 a)]
  simp [hν]

/-- The mass of `v j = a`-type events inside a cell: the cell mass times the coordinate marginal. -/
theorem cell_marginal (select : ((j : J) → A j) → Finset J) (stable : Stable select)
    (ν : ∀ j, A j → ℚ) (hν : ∀ j, ∑ a, ν j a = 1) (u : (j : J) → A j) (j : J)
    (hj : j ∈ select u) (F : A j → ℚ) :
    ∑ v, (if Cell select u v then pw ν v * F (v j) else 0) =
      (∏ j : {j // j ∉ select u}, ν j.1 (u j.1)) * ∑ a, ν j a * F a := by
  rw [cell_sum select stable ν u (fun v => F (v j))]
  congr 1
  have : ∀ z : (k : {k // k ∈ select u}) → A k.1,
      F (((cellEquiv select stable u) z).1 j) = F (z ⟨j, hj⟩) := by
    intro z; simp [cellEquiv, hj]
  simp only [this]
  exact pi_marginal (T := {k // k ∈ select u}) (B := fun k => A k.1) (fun k a => ν k.1 a)
    (fun k => hν k.1) ⟨j, hj⟩ F

theorem window_atoms {a : Type} [Fintype a] [DecidableEq a] (ν : a → ℚ) (hν0 : ∀ x, 0 ≤ ν x)
    (p : ℚ) (hp0 : 0 ≤ p) (hp : ∀ x, ν x ≤ p) (qs : List a) :
    ∑ x, ν x * (if x ∈ qs then (1:ℚ) else 0) ≤ (qs.length : ℚ) * p := by
  have e : ∑ x, ν x * (if x ∈ qs then (1:ℚ) else 0) = ∑ x ∈ qs.toFinset, ν x := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp
  rw [e]
  calc ∑ x ∈ qs.toFinset, ν x ≤ qs.toFinset.card • p :=
        Finset.sum_le_card_nsmul _ _ _ (fun x _ => hp x)
    _ = (qs.toFinset.card : ℚ) * p := by simp [nsmul_eq_mul]
    _ ≤ (qs.length : ℚ) * p := by
        have h1 : (qs.toFinset.card : ℚ) ≤ qs.length := by exact_mod_cast List.toFinset_card_le qs
        exact mul_le_mul_of_nonneg_right h1 hp0

/-- Weighted class sum: one factor per reachable class. -/
theorem class_sum_w55 {T L : Type} [Fintype T] (w : T → ℚ) (hw : ∀ t, 0 ≤ w t)
    (g : T → L) (E : T → Prop) (P : Nat) (d : ℚ) (nonneg : 0 ≤ d)
    (count : (classes g).card ≤ P)
    (cell : ∀ l ∈ classes g, ∑ t, (if g t = l ∧ E t then w t else 0) ≤ d) :
    ∑ t, (if E t then w t else 0) ≤ (P : ℚ) * d := by
  have pt : ∀ t, (if E t then w t else 0) ≤
      ∑ l ∈ classes g, (if g t = l ∧ E t then w t else 0) := by
    intro t
    have nn : ∀ l ∈ classes g, 0 ≤ (if g t = l ∧ E t then w t else 0) := by
      intro l _
      split_ifs
      · exact hw t
      · exact le_rfl
    by_cases h : E t
    · have mem : g t ∈ classes g := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      simpa only [h, and_true, if_true] using Finset.single_le_sum nn mem
    · rw [if_neg h]
      exact Finset.sum_nonneg nn
  calc ∑ t, (if E t then w t else 0)
      ≤ ∑ t, ∑ l ∈ classes g, (if g t = l ∧ E t then w t else 0) := Finset.sum_le_sum (fun t _ => pt t)
    _ = ∑ l ∈ classes g, ∑ t, (if g t = l ∧ E t then w t else 0) := Finset.sum_comm
    _ ≤ ∑ _l ∈ classes g, d := Finset.sum_le_sum (fun l hl => cell l hl)
    _ = ((classes g).card : ℚ) * d := by simp
    _ ≤ (P : ℚ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast count) nonneg

/-- The restricted contribution of one stable cell: at most the cell's mass times `d`. -/
theorem cell_window_w55 [∀ j, DecidableEq (A j)] {L I O : Type}
    (g : ((j : J) → A j) → L) (l : L)
    (actual s : ((j : J) → A j) → Finset J) (stable : Stable s)
    (agree : ∀ v, g v = l → s v = actual v)
    (safe : ((j : J) → A j) → Prop) (obs : ((j : J) → A j) → O)
    (blind : ∀ v w, g v = l → g w = l → Cell s v w → safe v → safe w → obs v = obs w)
    (log : O → List I) (windows : (j : J) → I → List (A j)) (W : J → Nat)
    (budget : ∀ v j, ((log (obs v)).flatMap (windows j)).length ≤ W j)
    (ν : ∀ j, A j → ℚ) (hν0 : ∀ j a, 0 ≤ ν j a) (hν : ∀ j, ∑ a, ν j a = 1)
    (p : J → ℚ) (hp0 : ∀ j, 0 ≤ p j) (hp : ∀ j a, ν j a ≤ p j)
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ v, (∑ j ∈ actual v, (W j : ℚ) * p j) ≤ d)
    (u : (j : J) → A j) :
    ∑ v, (if Cell s u v ∧ g v = l ∧ safe v ∧ ∃ j ∈ actual v,
        v j ∈ (log (obs v)).flatMap (windows j) then pw ν v else 0) ≤
      (∏ j : {j // j ∉ s u}, ν j.1 (u j.1)) * d := by
  have Rnn : 0 ≤ ∏ j : {j // j ∉ s u}, ν j.1 (u j.1) :=
    Finset.prod_nonneg (fun j _ => hν0 _ _)
  by_cases ex : ∃ v, Cell s u v ∧ g v = l ∧ safe v
  · obtain ⟨v0, hv0, hg0, hs0⟩ := ex
    have sel : s u = actual v0 := hv0.1.symm.trans (agree v0 hg0)
    let qs : (j : J) → List (A j) := fun j => (log (obs v0)).flatMap (windows j)
    have nnj : ∀ w j, 0 ≤ (if Cell s u w then pw ν w * (if w j ∈ qs j then (1:ℚ) else 0) else 0) := by
      intro w j
      by_cases hc : Cell s u w
      · rw [if_pos hc]
        exact mul_nonneg (pw_nonneg ν hν0 w) (by by_cases hm : w j ∈ qs j <;> simp [hm])
      · rw [if_neg hc]
    have pointwise : ∀ w, (if Cell s u w ∧ g w = l ∧ safe w ∧ ∃ j ∈ actual w,
          w j ∈ (log (obs w)).flatMap (windows j) then pw ν w else 0) ≤
        ∑ j ∈ s u, (if Cell s u w then pw ν w * (if w j ∈ qs j then (1:ℚ) else 0) else 0) := by
      intro w
      by_cases h : Cell s u w ∧ g w = l ∧ safe w ∧ ∃ j ∈ actual w,
          w j ∈ (log (obs w)).flatMap (windows j)
      · obtain ⟨hc, hgw, hsw, j, hj, hmem⟩ := h
        have same : obs w = obs v0 := blind w v0 hgw hg0
          ((cell_equivalence s).trans ((cell_equivalence s).symm hc) hv0) hsw hs0
        have jmem : j ∈ s u := by rw [← hc.1, agree w hgw]; exact hj
        have hq : w j ∈ qs j := by simpa only [qs, ← same] using hmem
        rw [if_pos ⟨hc, hgw, hsw, j, hj, hmem⟩]
        calc pw ν w = (if Cell s u w then pw ν w * (if w j ∈ qs j then (1:ℚ) else 0) else 0) := by
              simp [hc, hq]
          _ ≤ ∑ j ∈ s u, (if Cell s u w then pw ν w * (if w j ∈ qs j then (1:ℚ) else 0) else 0) :=
              Finset.single_le_sum (f := fun j => if Cell s u w then
                pw ν w * (if w j ∈ qs j then (1:ℚ) else 0) else 0) (fun j _ => nnj w j) jmem
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun j _ => nnj w j)
    calc ∑ v, (if Cell s u v ∧ g v = l ∧ safe v ∧ ∃ j ∈ actual v,
          v j ∈ (log (obs v)).flatMap (windows j) then pw ν v else 0)
        ≤ ∑ v, ∑ j ∈ s u, (if Cell s u v then pw ν v * (if v j ∈ qs j then (1:ℚ) else 0) else 0) :=
          Finset.sum_le_sum (fun w _ => pointwise w)
      _ = ∑ j ∈ s u, ∑ v, (if Cell s u v then pw ν v * (if v j ∈ qs j then (1:ℚ) else 0) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ s u, ((∏ j : {j // j ∉ s u}, ν j.1 (u j.1)) * ((W j : ℚ) * p j)) := by
          apply Finset.sum_le_sum
          intro j hj
          refine (cell_marginal s stable ν hν u j hj (fun a => if a ∈ qs j then (1:ℚ) else 0)).le.trans ?_
          refine mul_le_mul_of_nonneg_left ?_ Rnn
          refine (window_atoms (ν j) (hν0 j) (p j) (hp0 j) (hp j) (qs j)).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast budget v0 j) (hp0 j)
      _ = (∏ j : {j // j ∉ s u}, ν j.1 (u j.1)) * ∑ j ∈ s u, ((W j : ℚ) * p j) := by
          rw [← Finset.mul_sum]
      _ ≤ (∏ j : {j // j ∉ s u}, ν j.1 (u j.1)) * d :=
          mul_le_mul_of_nonneg_left (by rw [sel]; exact inventory v0) Rnn
  · have off : ∀ v, ¬ (Cell s u v ∧ g v = l ∧ safe v ∧ ∃ j ∈ actual v,
        v j ∈ (log (obs v)).flatMap (windows j)) := fun v h => ex ⟨v, h.1, h.2.1, h.2.2.1⟩
    simp only [off, if_false, Finset.sum_const_zero]
    exact mul_nonneg Rnn nonneg

/-- Weighted Round151 `selected_windows`: a product law with coordinate atoms `nu j a <= p j`.
Hit mass <= P * d whenever the inventory sum of `W_j * p_j` over the actual selection is at most `d`. -/
theorem selected_windows_w55 [∀ j, DecidableEq (A j)] {L I O : Type}
    (g : ((j : J) → A j) → L) (P : Nat) (count : (classes g).card ≤ P)
    (actual : ((j : J) → A j) → Finset J)
    (ext : L → ((j : J) → A j) → Finset J)
    (stable : ∀ l, Stable (ext l)) (agree : ∀ u, ext (g u) u = actual u)
    (safe : ((j : J) → A j) → Prop) (obs : ((j : J) → A j) → O)
    (blind : ∀ u v, g u = g v → Cell (ext (g u)) u v → safe u → safe v → obs u = obs v)
    (log : O → List I) (windows : (j : J) → I → List (A j)) (W : J → Nat)
    (budget : ∀ u j, ((log (obs u)).flatMap (windows j)).length ≤ W j)
    (ν : ∀ j, A j → ℚ) (hν0 : ∀ j a, 0 ≤ ν j a) (hν : ∀ j, ∑ a, ν j a = 1)
    (p : J → ℚ) (hp0 : ∀ j, 0 ≤ p j) (hp : ∀ j a, ν j a ≤ p j)
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ u, (∑ j ∈ actual u, (W j : ℚ) * p j) ≤ d) :
    ∑ u, (if safe u ∧ ∃ j ∈ actual u, u j ∈ (log (obs u)).flatMap (windows j)
      then pw ν u else 0) ≤ (P : ℚ) * d := by
  refine (le_of_eq (Finset.sum_congr rfl (fun u _ => by split_ifs <;> rfl))).trans
    (class_sum_w55 (pw ν) (pw_nonneg ν hν0) g
    (fun u => safe u ∧ ∃ j ∈ actual u, u j ∈ (log (obs u)).flatMap (windows j)) P d nonneg count ?_)
  intro l _
  have dis : ∀ X : ((j : J) → A j) → ℚ, ∑ u, X u =
      ∑ c : Cells (ext l), ∑ u, (if Cell (ext l) (representative (ext l) c) u then X u else 0) := by
    intro X
    calc ∑ u, X u
        = ∑ u, ∑ c : Cells (ext l), (if Quotient.mk (cellSetoid (ext l)) u = c then X u else 0) := by
          apply Finset.sum_congr rfl; intro u _; simp
      _ = ∑ c : Cells (ext l), ∑ u, (if Quotient.mk (cellSetoid (ext l)) u = c then X u else 0) :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro u _
          simp only [cell_key]
  have masses : ∑ c : Cells (ext l), (∏ j : {j // j ∉ ext l (representative (ext l) c)},
      ν j.1 ((representative (ext l) c) j.1)) = 1 := by
    have h1 := dis (pw ν)
    rw [pw_sum ν hν] at h1
    rw [h1]
    apply Finset.sum_congr rfl; intro c _
    exact (cell_mass (ext l) (stable l) ν hν (representative (ext l) c)).symm
  rw [dis]
  calc _
      ≤ ∑ c : Cells (ext l), ((∏ j : {j // j ∉ ext l (representative (ext l) c)},
          ν j.1 ((representative (ext l) c) j.1)) * d) := by
        apply Finset.sum_le_sum; intro c _
        refine le_trans (le_of_eq ?_) (cell_window_w55 g l actual (ext l) (stable l)
          (fun v hv => by rw [← hv]; exact agree v) safe obs
          (fun v w hv hw hc hs ht => blind v w (hv.trans hw.symm) (by rw [hv]; exact hc) hs ht)
          log windows W budget ν hν0 hν p hp0 hp d nonneg inventory (representative (ext l) c))
        apply Finset.sum_congr rfl; intro u _
        by_cases h1 : Cell (ext l) (representative (ext l) c) u <;>
          by_cases h2 : g u = l <;> simp [h1, h2, and_assoc]
    _ = d := by rw [← Finset.sum_mul, masses, one_mul]

end Cells

end PTOP.Weighted55P

#print axioms PTOP.Weighted55P.sum_pi_prod
#print axioms PTOP.Weighted55P.pi_marginal
#print axioms PTOP.Weighted55P.pw_sum
#print axioms PTOP.Weighted55P.cell_sum
#print axioms PTOP.Weighted55P.cell_mass
#print axioms PTOP.Weighted55P.cell_marginal
#print axioms PTOP.Weighted55P.window_atoms
#print axioms PTOP.Weighted55P.class_sum_w55
#print axioms PTOP.Weighted55P.cell_window_w55
#print axioms PTOP.Weighted55P.selected_windows_w55
