import I3InitialVariant
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def scalarLanePolynomial (variant : SemanticVariant) (present : Bool)
    (input output transfer withdrawal : Polynomial QM31Exact) (k : Nat) : Polynomial QM31Exact :=
  if k=0 then input else match variant with
  | .PrivateTransfer => output+transfer
  | .Withdrawal => if present then output+withdrawal else output

theorem scalar_lanes_polynomial (variant : SemanticVariant) (present : Bool)
    (input output transfer withdrawal : aspis_core.field.QM31)
    (ci : CanonQM31 input) (co : CanonQM31 output) (ct : CanonQM31 transfer) (cw : CanonQM31 withdrawal)
    (pi po pt pw : Polynomial QM31Exact) (x : QM31Exact)
    (ei : absQM31 input=pi.eval x) (eo : absQM31 output=po.eval x)
    (et : absQM31 transfer=pt.eval x) (ew : absQM31 withdrawal=pw.eval x)
    (out : Array aspis_core.field.QM31 2#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes variant present input output transfer withdrawal=ok out) :
    ∀ k : Fin 2, CanonQM31 out[k.val]! ∧ absQM31 out[k.val]! =
      (scalarLanePolynomial variant present pi po pt pw k.val).eval x := by
  cases variant with
  | PrivateTransfer =>
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes at success
    obtain ⟨s,hs,success⟩ := I1.bind_returns _ _ _ success
    cases Result.ok_injective success
    obtain ⟨cs,es⟩ := qm31_add_polynomial output transfer s co ct po pt x eo et hs
    intro k
    fin_cases k
    · simpa [Array.getElem!_Nat_eq,scalarLanePolynomial] using And.intro ci ei
    · simpa [Array.getElem!_Nat_eq,scalarLanePolynomial] using And.intro cs es
  | Withdrawal =>
    cases present with
    | false =>
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes at success
      cases Result.ok_injective success
      intro k
      fin_cases k
      · simpa [Array.getElem!_Nat_eq,scalarLanePolynomial] using And.intro ci ei
      · simpa [Array.getElem!_Nat_eq,scalarLanePolynomial] using And.intro co eo
    | true =>
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes at success
      obtain ⟨s,hs,success⟩ := I1.bind_returns _ _ _ success
      cases Result.ok_injective success
      obtain ⟨cs,es⟩ := qm31_add_polynomial output withdrawal s co cw po pw x eo ew hs
      intro k
      fin_cases k
      · simpa [Array.getElem!_Nat_eq,scalarLanePolynomial] using And.intro ci ei
      · simpa [Array.getElem!_Nat_eq,scalarLanePolynomial] using And.intro cs es

theorem scalarLanePolynomial_degree (variant : SemanticVariant) (present : Bool)
    (input output transfer withdrawal : Polynomial QM31Exact) (k d : Nat)
    (hi : input.natDegree ≤ d) (ho : output.natDegree ≤ d)
    (ht : transfer.natDegree ≤ d) (hw : withdrawal.natDegree ≤ d) :
    (scalarLanePolynomial variant present input output transfer withdrawal k).natDegree ≤ d := by
  have hot := (Polynomial.natDegree_add_le output transfer).trans (max_le ho ht)
  have how := (Polynomial.natDegree_add_le output withdrawal).trans (max_le ho hw)
  cases variant <;> cases present <;> simp only [scalarLanePolynomial,ite_false,ite_true]
  all_goals split_ifs <;> assumption

#print axioms scalar_lanes_polynomial
#print axioms scalarLanePolynomial_degree
end I3
