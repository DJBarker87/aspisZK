import I3FlattenPolynomial
import I3MLEBoolean
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Lane `l` of the first statement point, at a Boolean point, is the table entry of that row.
This file deliberately imports no more than the lane definition, so that the field and
default-element instances are the ones the definition itself used. -/
theorem lane0_eval (columns : QColumns) (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact) (r : Nat)
    (hr : r < 1024)
    (hp : ∀ i : Fin 10, (p i).eval x=(if (r/2^(9-i.val))%2=0 then 0 else 1))
    (l : Nat) (hl : l < 29) :
    (claimAtPolynomial columns p 0 l).eval x=absQM31 (columns[l]!).val[r]! := by
  unfold claimAtPolynomial
  simp only [show (0:Nat)<3 by norm_num,hl,dif_pos]
  unfold lanePolynomial
  have hs : statementPolynomial p ⟨0,by norm_num⟩=p := by
    unfold statementPolynomial
    simp only [show (⟨0,by norm_num⟩ : Fin 3)=0 from rfl,if_true]
  rw [hs]
  exact mle_boolean _ p x r hr hp

#print axioms lane0_eval
end I3
