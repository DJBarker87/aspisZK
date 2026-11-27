import I3ArrayFromCopy
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def externalMatrixRow {F : Type*} [CommRing F] (output : Nat) (a b c d : F) : F :=
  match output with
  | 0 => 2*a+3*b+c+d
  | 1 => a+2*b+3*c+d
  | 2 => a+b+2*c+3*d
  | _ => 3*a+b+c+2*d

def externalMatrixRowNat (output a b c d : Nat) : Nat :=
  match output with
  | 0 => 2*a+3*b+c+d
  | 1 => a+2*b+3*c+d
  | 2 => a+b+2*c+3*d
  | _ => 3*a+b+c+2*d

theorem externalMatrixRowNat_bound (output a b c d : Nat)
    (ha : a<2^32) (hb : b<2^32) (hc : c<2^32) (hd : d<2^32) :
    externalMatrixRowNat output a b c d<2^36 := by
  unfold externalMatrixRowNat
  split <;> omega

theorem externalMatrixRow_degree (output : Nat) (a b c d : Polynomial QM31Exact) (bound : Nat)
    (ha : a.natDegree≤bound) (hb : b.natDegree≤bound) (hc : c.natDegree≤bound) (hd : d.natDegree≤bound) :
    (externalMatrixRow output a b c d).natDegree≤bound := by
  have two_degree : ∀ p : Polynomial QM31Exact, p.natDegree≤bound → ((2 : Polynomial QM31Exact)*p).natDegree≤bound := by
    intro p hp
    exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_ofNat,zero_add] using hp)
  have three_degree : ∀ p : Polynomial QM31Exact, p.natDegree≤bound → ((3 : Polynomial QM31Exact)*p).natDegree≤bound := by
    intro p hp
    exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_ofNat,zero_add] using hp)
  have add_degree : ∀ p q : Polynomial QM31Exact, p.natDegree≤bound → q.natDegree≤bound → (p+q).natDegree≤bound := by
    intro p q hp hq
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hp hq)
  unfold externalMatrixRow
  split
  · exact add_degree _ _ (add_degree _ _ (add_degree _ _ (two_degree a ha) (three_degree b hb)) hc) hd
  · exact add_degree _ _ (add_degree _ _ (add_degree _ _ ha (two_degree b hb)) (three_degree c hc)) hd
  · exact add_degree _ _ (add_degree _ _ (add_degree _ _ ha hb) (two_degree c hc)) (three_degree d hd)
  · exact add_degree _ _ (add_degree _ _ (add_degree _ _ (three_degree a ha) hb) hc) (two_degree d hd)

#print axioms externalMatrixRowNat_bound
#print axioms externalMatrixRow_degree
end I3
