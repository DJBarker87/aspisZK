import I3ValuePackedModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

theorem valueReconstructionPolynomial_degree (z succ xor : Nat → Polynomial QM31Exact)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) : (valueReconstructionPolynomial z succ xor).natDegree ≤ 10 := by
  have a := reconstructionPolynomial_degree z 10 10 (fun j _ => (hz j).trans (by decide))
  have b := reconstructionPolynomial_degree succ 10 10 (fun j _ => hs j)
  have c := reconstructionPolynomial_degree xor 10 10 (fun j _ => (hx j).trans (by decide))
  have b1 : (reconstructionPolynomial succ 10*C (2^10)).natDegree ≤ 10 :=
    Polynomial.natDegree_mul_le.trans (by simpa using b)
  have c1 : (reconstructionPolynomial xor 10*C (2^20)).natDegree ≤ 10 :=
    Polynomial.natDegree_mul_le.trans (by simpa using c)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le a b1)) c1)

theorem valueRawPolynomial_degree (z succ xor : Nat → Polynomial QM31Exact)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (j : Nat) : (valueRawPolynomial z succ xor j).natDegree ≤ 20 := by
  have hr := valueReconstructionPolynomial_degree z succ xor hz hs hx
  have hd : (z 10-valueReconstructionPolynomial z succ xor).natDegree ≤ 20 :=
    (Polynomial.natDegree_sub_le _ _).trans (by have := hz 10; omega)
  apply updatePolynomial_degree
  · apply updatePolynomial_degree
    · exact updatePolynomial_degree _ _ _ j 20 (valueBooleanPolynomial_degree z succ xor hz hs hx j) hd
    · exact (hs 10).trans (by decide)
  · exact (hx 10).trans (by decide)

theorem valuePackedPolynomial_degree (fee : Polynomial QM31Exact) (hf : fee.natDegree ≤ 0)
    (high low z succ xor old : Nat → Polynomial QM31Exact)
    (hh : ∀ j, (high j).natDegree ≤ 1) (hl : ∀ j, (low j).natDegree ≤ 1)
    (hz : ∀ j, (z j).natDegree ≤ 1) (hs : ∀ j, (succ j).natDegree ≤ 10)
    (hx : ∀ j, (xor j).natDegree ≤ 1) (ho : ∀ j, (old j).natDegree ≤ 26) (j : Nat) :
    (valuePackedPolynomial fee high low z succ xor old j).natDegree ≤ 26 := by
  have hr := valueRangeSelectorPolynomial_degree high low hh hl
  have hraw := valueRawPolynomial_degree z succ xor hz hs hx
  have hcons : (valueConservationSelector high low).natDegree ≤ 2 := rowSelectorPolynomial_degree high low _ 1 1 hh hl
  unfold valuePackedPolynomial
  apply preweightedPolynomial_degree
  · intro k
    apply preweightedPolynomial_degree
    · intro l
      apply preweightedPolynomial_degree _ _ _ _ l 26 ho
      intro i
      exact Polynomial.natDegree_mul_le.trans (by have := hraw i; omega)
    · intro i
      have hp := partialRangePolynomial_degree z succ xor hz hs hx i
      exact Polynomial.natDegree_mul_le.trans (by omega)
  · intro i
    unfold valueConservationPolynomial
    apply Polynomial.natDegree_mul_le.trans
    split_ifs
    · have h01 : (z 0-z 1).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le (hz 0) (hz 1))
      have h012 : (z 0-z 1-z 2).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le h01 (hz 2))
      omega
    · have h01 : (succ 0-succ 1).natDegree ≤ 10 := (Polynomial.natDegree_sub_le _ _).trans (max_le (hs 0) (hs 1))
      have hfee : (succ 0-succ 1-fee).natDegree ≤ 10 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le h01 (hf.trans (by decide)))
      omega

#print axioms valueReconstructionPolynomial_degree
#print axioms valueRawPolynomial_degree
#print axioms valuePackedPolynomial_degree
end I3
