import I3BoundaryRaw
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def limbProjection (l : Fin 4) : QM31Exact →+ M31Exact where
  toFun x := match l.val with
    | 0 => x.re.re
    | 1 => x.re.im
    | 2 => x.im.re
    | _ => x.im.im
  map_zero' := by fin_cases l <;> rfl
  map_add' := by intro x y; fin_cases l <;> rfl

theorem limbProjection_native (q : aspis_core.field.QM31) (l : Fin 4) :
    limbProjection l (absQM31 q)=absM31 (limbWord q l.val) := by
  fin_cases l <;> rfl

theorem qpoly_boundary_formula (poly : Array aspis_core.field.QM31 28#usize) :
    (qpoly poly).eval 0+(qpoly poly).eval 1=
      2*absQM31 poly[0]!+∑ i ∈ Finset.range 27, absQM31 poly[i+1]! := by
  have hzero : (qpoly poly).eval 0=absQM31 poly[0]! := by
    rw [←Polynomial.coeff_zero_eq_eval_zero,qpoly_coeff_lt poly 0 (by decide)]
    simp only [Array.getElem!_Nat_eq,getElem!_pos,show 0<poly.val.length by rw [poly.property]; decide]
  rw [hzero]
  have hone : (qpoly poly).eval 1=∑ i ∈ Finset.range 28, absQM31 poly[i]! := by
    unfold qpoly
    simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial,one_pow,mul_one]
    rw [←Fin.sum_univ_eq_sum_range (fun i : Nat => absQM31 poly[i]!) 28]
    apply Finset.sum_congr rfl
    intro i _
    have hb : i.val<poly.val.length := by rw [poly.property]; exact i.isLt
    simp only [Array.getElem!_Nat_eq,getElem!_pos,hb]
  rw [hone,Finset.sum_range_succ']
  ring

theorem boundaryNat_projection (poly : Array aspis_core.field.QM31 28#usize) (l : Fin 4) :
    (boundaryNat poly l : M31Exact)=limbProjection l ((qpoly poly).eval 0+(qpoly poly).eval 1) := by
  rw [qpoly_boundary_formula]
  unfold boundaryNat
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,map_add,map_sum]
  have htwo : limbProjection l (2*absQM31 poly[0]!)=2*absM31 (limbWord poly[0]! l.val) := by
    simpa only [nsmul_eq_mul,limbProjection_native] using
      (map_nsmul (limbProjection l) 2 (absQM31 poly[0]!))
  rw [htwo]
  apply congrArg (fun z : M31Exact => 2*absM31 (limbWord poly[0]! l.val)+z)
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hib : i<27 := Finset.mem_range.mp hi
  have hp : i+1<poly.val.length := by rw [poly.property]; change i+1<28; omega
  have hd : i<(poly.val.drop 1).length := by rw [List.length_drop,poly.property]; change i<28-1; omega
  rw [limbProjection_native]
  simp only [getElem!_pos (poly.val.drop 1) i hd,List.getElem_drop]
  rw [Array.getElem!_Nat_eq,getElem!_pos poly.val (i+1) hp]
  simp only [Nat.add_comm,absM31]

#print axioms limbProjection_native
#print axioms qpoly_boundary_formula
#print axioms boundaryNat_projection
end I3
