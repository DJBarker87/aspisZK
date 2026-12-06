import AspisFirstPhysicalWord
import AspisFirstCircleEmbedding

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- The actual 26+3 layout is all 29 lanes, without dropping a lane. -/
theorem first_sum_lanes {M : Type} [AddCommMonoid M] (f : Fin 29 → M) :
    (∑ a : Fin 26, f ⟨a.val,Nat.lt_trans a.isLt (by decide)⟩) +
      (∑ w : Fin 3, f ⟨26+w.val,by have := w.isLt; omega⟩) = ∑ l : Fin 29, f l := by
  exact (Fin.sum_univ_add (a := 26) (b := 3) f).symm

noncomputable def firstPhysicalBatchedValue (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (j : Fin 22) (s : Fin 4) : AspisWideTower.WideExact :=
  ∑ l : Fin 29, absE (g.val[l.val]'(by simp)) * firstPhysicalWord openings hlen j l s

/-- Both source contraction loops are one query sum of signed batched slots.
All maps and finite-sum rearrangements are proved, not assumed. -/
theorem first_physical_channel_sum (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (k : Fin 4) :
    firstPhysicalChannel openings hlen queries rho g k =
      ∑ j : Fin 22, algebraMap QM31Exact AspisWideTower.WideExact (firstPhysicalCircle queries rho j k) *
        firstSigned (firstPhysicalBatchedValue openings hlen g j 0) (firstPhysicalBatchedValue openings hlen g j 1)
          (firstPhysicalBatchedValue openings hlen g j 2) (firstPhysicalBatchedValue openings hlen g j 3) k := by
  let f (l : Fin 29) (j : Fin 22) : AspisWideTower.WideExact :=
    absE (g.val[l.val]'(by simp)) *
      (algebraMap QM31Exact AspisWideTower.WideExact (firstPhysicalCircle queries rho j k) *
        firstSigned (firstPhysicalWord openings hlen j l 0) (firstPhysicalWord openings hlen j l 1)
          (firstPhysicalWord openings hlen j l 2) (firstPhysicalWord openings hlen j l 3) k)
  calc
    firstPhysicalChannel openings hlen queries rho g k =
        (∑ a : Fin 26, ∑ j : Fin 22, f ⟨a.val,Nat.lt_trans a.isLt (by decide)⟩ j) +
          ∑ w : Fin 3, ∑ j : Fin 22, f ⟨26+w.val,by have := w.isLt; omega⟩ j := by
      unfold firstPhysicalChannel
      apply congrArg₂ (fun x y : AspisWideTower.WideExact => x+y)
      · apply Finset.sum_congr rfl
        intro a _
        rw [map_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul,first_physical_base_signed_map]
      · apply Finset.sum_congr rfl
        intro w _
        rw [map_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul,first_physical_extension_signed_map]
    _ = ∑ l : Fin 29, ∑ j : Fin 22, f l j := first_sum_lanes (fun l => ∑ j : Fin 22, f l j)
    _ = ∑ j : Fin 22, ∑ l : Fin 29, f l j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        (∑ l : Fin 29, f l j) =
            algebraMap QM31Exact AspisWideTower.WideExact (firstPhysicalCircle queries rho j k) *
              ∑ l : Fin 29, absE (g.val[l.val]'(by simp)) *
                firstSigned (firstPhysicalWord openings hlen j l 0) (firstPhysicalWord openings hlen j l 1)
                  (firstPhysicalWord openings hlen j l 2) (firstPhysicalWord openings hlen j l 3) k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          dsimp only [f]
          ring
        _ = _ := by
          rw [← first_signed_weighted_sum Finset.univ (fun l : Fin 29 => absE (g.val[l.val]'(by simp)))
            (fun l s => firstPhysicalWord openings hlen j l s) k]
          simp only [firstPhysicalBatchedValue]

#print axioms first_sum_lanes
#print axioms first_physical_channel_sum
end AspisRefine
