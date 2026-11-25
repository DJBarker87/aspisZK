import ModelJoin40b
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows

/-- One emitted round has the model's strict numeric degree bound. -/
theorem fixed_round_lt40 (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (base : Nat → QM31Exact) (round : U32)
    (hr : round.val + (U32.wrapping_sub 9#u32 round).val = 9) :
    (roundOracleTerm(sp,columns,c,eta,coefficients,base,round)).natDegree < 28 :=
  Nat.lt_succ_of_le (fixed_round_degree sp columns c eta coefficients base round hr)

/-- A degree-bound polynomial realizes a suffix sum when its evaluations agree.
The evaluation equality is ADDED and remains unproved. -/
theorem round_of_evaluation40 {F : Type} [Field F] (p : Polynomial F)
    (suffix : F → F) (degree : p.natDegree < 28)
    (added_evaluation : ∀ x, p.eval x = suffix x) :
    ∃ q : Polynomial F, q.natDegree < 28 ∧ ∀ x, q.eval x = suffix x :=
  ⟨p, degree, added_evaluation⟩

#print axioms fixed_round_lt40
#print axioms round_of_evaluation40
end I3
