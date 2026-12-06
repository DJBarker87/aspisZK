import I3LaneClaims
import I3StatementPolynomial
import I3Readback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem point_claims_polynomial (platform : I1.PlatformWord64)
    (columns : QColumns) (z : Array aspis_core.field.QM31 10#usize)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (hcols : ColumnShape columns) (hz : ∀ y ∈ z.val, CanonQM31 y)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 z[i.val]!)
    (success : host_semantic.point_claims columns z=ok (.Ok claims)) :
    (∀ w : Fin 3, ∀ y ∈ (claims[w.val]!).val, CanonQM31 y) ∧
    ∀ (w : Fin 3) (l : Fin 29), absQM31 ((claims[w.val]!)[l.val]!)=
      (lanePolynomial columns (statementPolynomial p w) l).eval x := by
  obtain ⟨points,a,b,c,va,vb,vc,hpts,ha,hva,hb,hvb,hc,hvc,hclaims⟩ := point_claims_readback columns z claims success
  obtain ⟨cpts,epts⟩ := statement_points_polynomial platform z points hz p x hp hpts
  have ha0 : a=points[0]! := by
    simpa only [show (0#usize).val=0 from rfl] using I2.index_read points 0#usize a ha
  have hb1 : b=points[1]! := by
    simpa only [show (1#usize).val=1 from rfl] using I2.index_read points 1#usize b hb
  have hc2 : c=points[2]! := by
    simpa only [show (2#usize).val=2 from rfl] using I2.index_read points 2#usize c hc
  obtain ⟨cva,eva⟩ := lane_claims_polynomial platform columns a va hcols
    (by simpa [ha0] using cpts 0) (statementPolynomial p 0) x
    (by intro i; simpa [ha0] using (epts 0 i).symm) hva
  obtain ⟨cvb,evb⟩ := lane_claims_polynomial platform columns b vb hcols
    (by simpa [hb1] using cpts 1) (statementPolynomial p 1) x
    (by intro i; simpa [hb1] using (epts 1 i).symm) hvb
  obtain ⟨cvc,evc⟩ := lane_claims_polynomial platform columns c vc hcols
    (by simpa [hc2] using cpts 2) (statementPolynomial p 2) x
    (by intro i; simpa [hc2] using (epts 2 i).symm) hvc
  refine ⟨?_,?_⟩
  · intro w
    fin_cases w
    · simpa [hclaims,Array.getElem!_Nat_eq] using cva
    · simpa [hclaims,Array.getElem!_Nat_eq] using cvb
    · simpa [hclaims,Array.getElem!_Nat_eq] using cvc
  · intro w l
    fin_cases w
    · simpa [hclaims,Array.getElem!_Nat_eq] using eva l
    · simpa [hclaims,Array.getElem!_Nat_eq] using evb l
    · simpa [hclaims,Array.getElem!_Nat_eq] using evc l

theorem claims_degree (columns : QColumns) (base : Fin 10 → QM31Exact)
    (j : Fin 10) (w : Fin 3) (l : Fin 29) :
    (lanePolynomial columns (statementPolynomial (coordinatePolynomial base j) w) l).natDegree≤
      if w=1 then j.val+1 else 1 := by
  exact statement_mle_degree _ base j w

#print axioms point_claims_polynomial
#print axioms claims_degree
end I3
