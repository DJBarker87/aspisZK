import I3PointClaims
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def flattenPolynomial (p : Nat → Nat → Polynomial QM31Exact) (i : Nat) :=
  if i < 84 then p (i/28) (i%28) else 0

theorem flattenPolynomial_cell (p : Nat → Nat → Polynomial QM31Exact) (w l : Nat) (hw : w < 3) (hl : l < 28) :
    flattenPolynomial p (w*28+l)=p w l := by
  have hb : w*28+l < 84 := by omega
  have hd : (w*28+l)/28=w := by omega
  have hm : (w*28+l)%28=l := by omega
  simp only [flattenPolynomial,if_pos hb,hd,hm]

def claimAtPolynomial (columns : QColumns) (point : Fin 10 → Polynomial QM31Exact) (w l : Nat) :=
  if hw : w < 3 then if hl : l < 29 then
    lanePolynomial columns (statementPolynomial point ⟨w,hw⟩) ⟨l,hl⟩ else 0 else 0

theorem claimAtPolynomial_degree (columns : QColumns) (base : Fin 10 → QM31Exact) (j : Fin 10)
    (w l : Nat) (hw : w < 3) (hl : l < 29) :
    (claimAtPolynomial columns (coordinatePolynomial base j) w l).natDegree ≤ if w=1 then j.val+1 else 1 := by
  simpa only [claimAtPolynomial,dif_pos hw,dif_pos hl,Fin.ext_iff,show (1 : Fin 3).val=1 from rfl] using claims_degree columns base j ⟨w,hw⟩ ⟨l,hl⟩

#print axioms flattenPolynomial_cell
#print axioms claimAtPolynomial_degree
end I3
