import I3CompleteCompositionDegree
import I3SelectorDegree
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem selectorLine_coordinate (base : Nat → QM31Exact) (j : Fin 10) :
    (fun i : Fin 10 => selectorLine base j.val i.val)=coordinatePolynomial (fun i => base i.val) j := by
  funext i
  simp only [selectorLine,coordinatePolynomial,Fin.ext_iff]

#print axioms selectorLine_coordinate
end I3
