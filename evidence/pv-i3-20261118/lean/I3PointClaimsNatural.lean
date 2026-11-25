import I3FlattenPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem point_claims_natural_polynomial (platform : I1.PlatformWord64)
    (columns : QColumns) (point : Array aspis_core.field.QM31 10#usize)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (hcols : ColumnShape columns) (cpoint : ∀ q ∈ point.val, CanonQM31 q)
    (coord : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (ec : ∀ i : Fin 10, (coord i).eval x=absQM31 point[i.val]!)
    (success : host_semantic.point_claims columns point=ok (.Ok claims)) :
    (∀ w : Fin 3, ∀ q ∈ (claims[w.val]!).val, CanonQM31 q) ∧
      ∀ w l, w < 3 → l < 29 →
        (claimAtPolynomial columns coord w l).eval x=absQM31 (claims[w]!)[l]! := by
  obtain ⟨cc,ee⟩ := point_claims_polynomial platform columns point claims hcols cpoint coord x ec success
  refine ⟨cc,?_⟩
  intro w l hw hl
  simpa only [claimAtPolynomial,dif_pos hw,dif_pos hl] using (ee ⟨w,hw⟩ ⟨l,hl⟩).symm

#print axioms point_claims_natural_polynomial
end I3
