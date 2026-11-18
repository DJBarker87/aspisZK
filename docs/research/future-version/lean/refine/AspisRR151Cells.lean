import AspisRR150Stable

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151
open AspisV8R19.OracleResampling Round150 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {J : Type} [Fintype J] [DecidableEq J] {A : J → Type}
variable [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]

def cellSetoid (s : ((j : J) → A j) → Finset J) : Setoid ((j : J) → A j) :=
  ⟨Cell s,cell_equivalence s⟩
abbrev Cells (s : ((j : J) → A j) → Finset J) := Quotient (cellSetoid s)
instance cellsFinite (s : ((j : J) → A j) → Finset J) : Fintype (Cells s) := Fintype.ofFinite _
def representative (s : ((j : J) → A j) → Finset J) (c : Cells s) := Quotient.out c

theorem cell_key (s : ((j : J) → A j) → Finset J) (c : Cells s) (v : (j : J) → A j) :
    Cell s (representative s c) v ↔ Quotient.mk (cellSetoid s) v = c := by
  change (cellSetoid s).r (Quotient.out c) v ↔ _
  rw [← Quotient.eq]
  rw [Quotient.out_eq]
  exact eq_comm

def cellWeight (s : ((j : J) → A j) → Finset J) (c : Cells s) : ℚ :=
  (Fintype.card {v // Cell s (representative s c) v}:ℚ) / Fintype.card ((j : J) → A j)

theorem mean_sum {T L : Type} [Fintype T] [Fintype L] (f : L → T → ℚ) :
    mean (fun t => ∑ l, f l t) = ∑ l, mean (f l) := by
  simp only [mean,Finset.sum_div]
  rw [Finset.sum_comm]

/-- Exact disintegration over the stable extension's partition. -/
theorem disintegration (s : ((j : J) → A j) → Finset J) (stable : Stable s)
    (f : ((j : J) → A j) → ℚ) :
    mean f = ∑ c : Cells s, cellWeight s c *
      mean (fun z => f ((cellEquiv s stable (representative s c)) z).val) := by
  have term (c : Cells s) := cell_weighted_sampling s stable (representative s c) f
  change mean f = ∑ c : Cells s, _
  simp only [cellWeight]
  simp_rw [← term]
  rw [← mean_sum]
  apply mean_congr; intro v
  simp only [cell_key]
  simp

theorem weights_sum (s : ((j : J) → A j) → Finset J) (stable : Stable s) :
    ∑ c : Cells s, cellWeight s c = 1 := by
  simpa only [mean_const,mul_one] using (disintegration s stable (fun _ => (1:ℚ))).symm

/-- One coordinate of the dependent product is uniform, from an explicit
product equivalence. -/
theorem coordinate_mean (j : J) (f : A j → ℚ) :
    mean (fun v : (j : J) → A j => f (v j)) = mean f := by
  have h := mean_equiv (Equiv.piSplitAt j A) (fun q => f q.1)
  change mean (fun v : (j : J) → A j => f (v j)) = _ at h
  rw [h]
  simpa only [mean_const] using (mean_prod (fun (a : A j) (_ : (k : {k // k ≠ j}) → A k.val) => f a))

theorem coordinate_window [∀ j, DecidableEq (A j)] (j : J) (qs : List (A j))
    (W : Nat) (budget : qs.length ≤ W) (range : W < Fintype.card (A j)) :
    mean (fun v : (j : J) → A j => if v j ∈ qs then (1:ℚ) else 0) ≤
      (W:ℚ)/(Fintype.card (A j)-(W:ℚ)) := by
  rw [coordinate_mean j (fun a => if a ∈ qs then (1:ℚ) else 0)]
  have h := Round141.window_list_bound 1 W qs budget range
  rw [AspisGeneric.mean_vector_succ] at h
  simpa [Fin.exists_fin_succ,mean_const] using h

/-- Generic integration helper. Class contributions remain unnormalised.
Only cells meeting the class and safe event need the ACTUAL inventory cap.
The per-cell window estimate is proved here, rather than assumed. -/
theorem selected_windows [∀ j, DecidableEq (A j)] {L I O : Type}
    (g : ((j : J) → A j) → L) (P : Nat) (count : (classes g).card ≤ P)
    (actual : ((j : J) → A j) → Finset J)
    (ext : L → ((j : J) → A j) → Finset J)
    (stable : ∀ l, Stable (ext l)) (agree : ∀ u, ext (g u) u = actual u)
    (safe : ((j : J) → A j) → Prop) (obs : ((j : J) → A j) → O)
    (blind : ∀ u v, g u = g v → Cell (ext (g u)) u v → safe u → safe v → obs u = obs v)
    (log : O → List I) (windows : (j : J) → I → List (A j)) (W : J → Nat)
    (budget : ∀ u j, ((log (obs u)).flatMap (windows j)).length ≤ W j)
    (range : ∀ j, W j < Fintype.card (A j))
    (d : ℚ) (nonneg : 0 ≤ d)
    (inventory : ∀ u, (∑ j ∈ actual u, (W j:ℚ)/(Fintype.card (A j)-(W j:ℚ))) ≤ d) :
    mean (fun u => if safe u ∧ ∃ j ∈ actual u,
      u j ∈ (log (obs u)).flatMap (windows j) then (1:ℚ) else 0) ≤ (P:ℚ)*d := by
  refine (le_of_eq ?_).trans (class_sum_bound g
    (fun u => safe u ∧ ∃ j ∈ actual u, u j ∈ (log (obs u)).flatMap (windows j)) P d nonneg count ?_)
  · apply mean_congr; intro u; split_ifs <;> rfl
  · intro l _
    rw [disintegration (ext l) (stable l)]
    calc
      _ ≤ ∑ c : Cells (ext l), cellWeight (ext l) c * d := by
        apply Finset.sum_le_sum; intro c _
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        let u := representative (ext l) c
        by_cases existsSafe : ∃ v, Cell (ext l) u v ∧ g v = l ∧ safe v
        · obtain ⟨v,hv,hg,hs⟩ := existsSafe
          have sel : ext l u = actual v := by rw [← hv.1,← hg,agree]
          let qs := fun j => (log (obs v)).flatMap (windows j)
          have bound := Round149.cover_mass
            (fun z : (j : {j // j ∈ ext l u}) → A j.val =>
              g ((cellEquiv (ext l) (stable l) u) z).val = l ∧
              safe ((cellEquiv (ext l) (stable l) u) z).val ∧
              ∃ j ∈ actual ((cellEquiv (ext l) (stable l) u) z).val,
                ((cellEquiv (ext l) (stable l) u) z).val j ∈
                  (log (obs ((cellEquiv (ext l) (stable l) u) z).val)).flatMap (windows j))
            (fun (j : {j // j ∈ ext l u}) z => z j ∈ qs j.val) (by
              intro z hz
              let w := ((cellEquiv (ext l) (stable l) u) z).val
              have hw : Cell (ext l) u w := ((cellEquiv (ext l) (stable l) u) z).property
              have same : obs w = obs v := blind w v (hz.1.trans hg.symm)
                (by rw [hz.1]; exact (cell_equivalence (ext l)).trans ((cell_equivalence (ext l)).symm hw) hv) hz.2.1 hs
              obtain ⟨j,hj,hit⟩ := hz.2.2
              have mem : j ∈ ext l u := by rw [← hw.1,← hz.1,agree]; exact hj
              refine ⟨⟨j,mem⟩,?_⟩
              change w j ∈ qs j
              simpa only [qs,← same] using hit)
          have each (j : {j // j ∈ ext l u}) := coordinate_window
            (A := fun k : {j // j ∈ ext l u} => A k.val) j (qs j.val) (W j.val)
            (budget v j.val) (range j.val)
          refine bound.trans ((Finset.sum_le_sum (fun j _ => each j)).trans ?_)
          have sum : (∑ j : {j // j ∈ ext l u}, (W j.val:ℚ)/(Fintype.card (A j.val)-(W j.val:ℚ))) =
              ∑ j ∈ actual v, (W j:ℚ)/(Fintype.card (A j)-(W j:ℚ)) := by
            rw [← sel]
            exact Finset.sum_subtype _ (by simp) _
          rw [sum]
          exact inventory v
        · have zero (z : (j : {j // j ∈ ext l u}) → A j.val) :
              ¬(g ((cellEquiv (ext l) (stable l) u) z).val = l ∧
                safe ((cellEquiv (ext l) (stable l) u) z).val) := by
            rintro ⟨hg,hs⟩
            exact existsSafe ⟨_,((cellEquiv (ext l) (stable l) u) z).property,hg,hs⟩
          have off (z : (j : {j // j ∈ ext l u}) → A j.val) :
              (if g ((cellEquiv (ext l) (stable l) u) z).val = l ∧
                safe ((cellEquiv (ext l) (stable l) u) z).val ∧
                ∃ j ∈ actual ((cellEquiv (ext l) (stable l) u) z).val,
                  ((cellEquiv (ext l) (stable l) u) z).val j ∈
                    (log (obs ((cellEquiv (ext l) (stable l) u) z).val)).flatMap (windows j)
                then (1:ℚ) else 0) = 0 := by
            split_ifs with h
            · exact False.elim (zero z ⟨h.1,h.2.1⟩)
            · rfl
          simpa only [off,mean_const] using nonneg
      _ = d := by rw [← Finset.sum_mul,weights_sum (ext l) (stable l),one_mul]

#print axioms cell_key
#print axioms disintegration
#print axioms weights_sum
#print axioms coordinate_mean
#print axioms coordinate_window
#print axioms selected_windows
end AspisRR.Round151
