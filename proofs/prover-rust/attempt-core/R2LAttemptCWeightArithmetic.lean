import SourceStatementValidity

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The endpoint recurrence's native double returns canonically. No inverse
or successful caller computation is assumed. -/
theorem weight_double_canonical {Q : Type} [CommSemiring Q]
    (platform : PlatformWord64) (D : K → Q)
    (addRef : QM31AddRefinement ValueCanonical D)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (x : K) (canonical : ValueCanonical x) :
    ∃ out, weights.double x=ok out ∧ ValueCanonical out := by
  obtain ⟨square,hsquare,csquare,_⟩ := mulRef x x canonical canonical
  obtain ⟨twice,htwice,ctwice,_⟩ := addRef square square csquare csquare
  obtain ⟨out,hout,cout⟩ := value_sub_canonical platform twice _ ctwice value_one_canonical
  exact ⟨out,by simp only [weights.double,hsquare,htwice,hout,bind_ok],cout⟩

#print axioms weight_double_canonical
end PTOP.R2L.C
end
