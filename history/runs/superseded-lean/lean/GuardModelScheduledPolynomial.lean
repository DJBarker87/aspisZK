import GuardSufficiencySearch
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin

/-! A polynomial proof of scheduled interpolation. Normalized Newton
polynomials supply pivots; no concrete elimination recurrence is reduced. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.EndLink PTOP.GuardSufficiencySearch Polynomial
attribute [local instance] Classical.propDecidable Classical.decEq

theorem scheduled_polynomial_chart {k : Type*} [Field k] {n : Nat}
    (x : Fin n → k) (hx : Function.Injective x)
    (col pivotPoly : Fin n → Polynomial k)
    (hcol : ∀ d, (col d).degree ≤ d.val)
    (hcoeff : ∀ d, (col d).coeff d.val ≠ 0)
    (hdeg : ∀ d, (pivotPoly d).degree ≤ d.val)
    (hself : ∀ d, (pivotPoly d).eval (x d) = 1)
    (hbefore : ∀ d j, j < d → (pivotPoly d).eval (x j) = 0) :
    scheduledChart (fun d j => (col d).eval (x j)) := by
  let piv : Fin n → Fin n → k := fun d j => (pivotPoly d).eval (x j)
  refine ⟨piv,?_⟩
  intro d
  let b : SearchState k n := ⟨piv,fun p => decide (p.val<d.val),
    (Finset.univ.filter (fun p : Fin n => decide (p.val<d.val)=true)).card⟩
  have hi : Inv b :=
    ⟨fun p _ => ⟨hself p,fun j hj => hbefore p j hj⟩,rfl⟩
  let cast : Fin d.val → Fin n := fun p => ⟨p.val,by omega⟩
  let L := (List.finRange d.val).map cast
  let w := L.foldl (stepR b) (fun j => (col d).eval (x j))
  have hsort : L.Pairwise (· < ·) := by
    simpa only [L,List.pairwise_map,Fin.lt_def] using List.pairwise_lt_finRange d.val
  have hmem (j : Fin n) (hj : j<d) : j ∈ L :=
    List.mem_map.mpr ⟨⟨j.val,Fin.lt_def.mp hj⟩,List.mem_finRange _,Fin.ext rfl⟩
  have hz (j : Fin n) (hj : j<d) : w j=0 := by
    apply foldl_zero hi L hsort _ j (hmem j hj)
    simp [b,Fin.lt_def.mp hj]
  have heq : w = (List.finRange d.val).foldl (fun v p =>
      fun j => if p.val≤j.val then v j-v ⟨p.val,by omega⟩*piv ⟨p.val,by omega⟩ j else v j)
      (fun j => (col d).eval (x j)) := by
    dsimp [w,L]
    rw [List.foldl_map]
    congr 1
    funext v p
    unfold stepR
    have hu : b.used (cast p)=true := by simp [b,cast]
    rw [if_pos hu]
  let Ev : Polynomial k →ₗ[k] (Fin n → k) :=
    { toFun := fun p j => p.eval (x j)
      map_add' := by intro p q; funext j; exact eval_add
      map_smul' := by intro a p; funext j; simp }
  let S := (Polynomial.degreeLT k d.val).map Ev
  have hb : bspan b ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have hpd : p.val<d.val := by simpa [b] using hp
    refine ⟨pivotPoly p,?_,rfl⟩
    exact Polynomial.mem_degreeLT.mpr
      (lt_of_le_of_lt (hdeg p) (by exact_mod_cast hpd))
  obtain ⟨q,hq,hqe⟩ := hb (foldl_sub_mem hi L (fun j => (col d).eval (x j)))
  have hqdeg : q.degree<d.val := Polynomial.mem_degreeLT.mp hq
  let Q := q+col d
  have hQdeg : Q.degree≤d.val :=
    (degree_add_le q (col d)).trans (max_le hqdeg.le (hcol d))
  have hQcoeff : Q.coeff d.val=(col d).coeff d.val := by
    simp only [Q,coeff_add,coeff_eq_zero_of_degree_lt hqdeg,zero_add]
  have hQne : Q ≠ 0 := by
    intro h
    apply hcoeff d
    rw [←hQcoeff,h,coeff_zero]
  have hQeval (j : Fin n) : Q.eval (x j)=w j := by
    have he := congrFun hqe j
    change q.eval (x j)=w j-(col d).eval (x j) at he
    change (q+col d).eval (x j)=w j
    rw [eval_add,he]
    ring
  have hcard : (Finset.Iic d).card=d.val+1 := Fin.card_Iic d
  have hQlt : Q.degree<(Finset.Iic d).card := by
    rw [hcard]
    exact lt_of_le_of_lt hQdeg (by exact_mod_cast Nat.lt_succ_self d.val)
  have hwd : w d ≠ 0 := by
    intro h
    apply hQne
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (Finset.Iic d)
      hx.injOn hQlt
    intro j hj
    rw [hQeval]
    rcases lt_or_eq_of_le (Finset.mem_Iic.mp hj) with hj|rfl
    · exact hz j hj
    · exact h
  have hscaled : (C (w d)*pivotPoly d).degree≤d.val := by
    rw [degree_mul,degree_C hwd,zero_add]
    exact hdeg d
  have hQP : Q=C (w d)*pivotPoly d := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.Iic d) hx.injOn hQlt
    · rw [hcard]
      exact lt_of_le_of_lt hscaled (by exact_mod_cast Nat.lt_succ_self d.val)
    · intro j hj
      rw [hQeval,eval_mul,eval_C]
      rcases lt_or_eq_of_le (Finset.mem_Iic.mp hj) with hj|rfl
      · rw [hz j hj,hbefore d j hj,mul_zero]
      · rw [hself,mul_one]
  have hw (j : Fin n) : w j=w d*piv d j := by
    rw [←hQeval j,hQP,eval_mul,eval_C]
  rw [←heq]
  refine ⟨hwd,?_⟩
  funext j
  by_cases hj : d.val≤j.val
  · rw [if_pos hj,hw j]
    simp only [←mul_assoc,inv_mul_cancel₀ hwd,one_mul]
  · have hjd : j<d := Fin.lt_def.mpr (by omega)
    rw [if_neg hj,hz j hjd]
    exact hbefore d j hjd

#print axioms scheduled_polynomial_chart
end PTOP.GuardModel
