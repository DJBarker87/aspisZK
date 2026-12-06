import I3MorePolynomialOperations
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

abbrev SemanticVariant := aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant

def initialVariantPolynomial (variant : SemanticVariant) (a b c : Polynomial QM31Exact) (k : Nat) : Polynomial QM31Exact :=
  match variant with
  | .PrivateTransfer => match k with | 0 => a | 1 => 0 | 2 => a+b | _ => c
  | .Withdrawal => if k=1 then a+b+c else 0

def tuple4At {T : Type} (t : T × T × T × T) (k : Nat) : T :=
  match k with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | _ => t.2.2.2

theorem initial_variant_polynomial (variant : SemanticVariant)
    (a b c : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b) (cc : CanonQM31 c)
    (pa pb pc : Polynomial QM31Exact) (x : QM31Exact)
    (ea : absQM31 a=pa.eval x) (eb : absQM31 b=pb.eval x) (ec : absQM31 c=pc.eval x)
    (out : aspis_core.field.QM31 × aspis_core.field.QM31 × aspis_core.field.QM31 × aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors variant a b c=ok out) :
    ∀ k : Fin 4, CanonQM31 (tuple4At out k.val) ∧
      absQM31 (tuple4At out k.val)=(initialVariantPolynomial variant pa pb pc k.val).eval x := by
  cases variant with
  | PrivateTransfer =>
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors at success
    obtain ⟨sum,hs,success⟩ := I1.bind_returns _ _ _ success
    cases Result.ok_injective success
    obtain ⟨cs,es⟩ := qm31_add_polynomial a b sum ca cb pa pb x ea eb hs
    intro k
    fin_cases k
    · exact ⟨ca,ea⟩
    · exact ⟨qm31_zero_canon,by simp [tuple4At,initialVariantPolynomial,absQM31_zero]⟩
    · exact ⟨cs,es⟩
    · exact ⟨cc,ec⟩
  | Withdrawal =>
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors at success
    obtain ⟨sum,hs,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨sum1,hs1,success⟩ := I1.bind_returns _ _ _ success
    cases Result.ok_injective success
    obtain ⟨cs,es⟩ := qm31_add_polynomial a b sum ca cb pa pb x ea eb hs
    obtain ⟨cs1,es1⟩ := qm31_add_polynomial sum c sum1 cs cc (pa+pb) pc x es ec hs1
    intro k
    fin_cases k
    · exact ⟨qm31_zero_canon,by simp [tuple4At,initialVariantPolynomial,absQM31_zero]⟩
    · exact ⟨cs1,es1⟩
    · exact ⟨qm31_zero_canon,by simp [tuple4At,initialVariantPolynomial,absQM31_zero]⟩
    · exact ⟨qm31_zero_canon,by simp [tuple4At,initialVariantPolynomial,absQM31_zero]⟩

theorem initialVariantPolynomial_degree (variant : SemanticVariant) (a b c : Polynomial QM31Exact) (k d : Nat)
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) (hc : c.natDegree ≤ d) :
    (initialVariantPolynomial variant a b c k).natDegree ≤ d := by
  have hab := (Polynomial.natDegree_add_le a b).trans (max_le ha hb)
  have habc := (Polynomial.natDegree_add_le (a+b) c).trans (max_le hab hc)
  cases variant <;> simp only [initialVariantPolynomial]
  · split <;> (first | assumption | simp)
  · split <;> (first | exact habc | simp)

#print axioms initial_variant_polynomial
#print axioms initialVariantPolynomial_degree
end I3
