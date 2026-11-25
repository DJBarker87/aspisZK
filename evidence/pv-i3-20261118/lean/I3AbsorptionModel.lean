import I3MorePolynomialOperations
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase

def absorptionBlocksPolynomial (fixed two eight nodes : Polynomial QM31Exact) (lane : Nat) :=
  if lane < 2 then fixed else if lane < 8 then fixed+two else fixed+two+eight+nodes

def absorptionLanePolynomial (low fixed two eight nodes : Polynomial QM31Exact)
    (opening : Nat → Polynomial QM31Exact) (lane : Nat) : Polynomial QM31Exact :=
  low*absorptionBlocksPolynomial fixed two eight nodes lane*opening lane

theorem absorptionBlocksPolynomial_degree (fixed two eight nodes : Polynomial QM31Exact) (lane d : Nat)
    (hf : fixed.natDegree ≤ d) (ht : two.natDegree ≤ d) (he : eight.natDegree ≤ d) (hn : nodes.natDegree ≤ d) :
    (absorptionBlocksPolynomial fixed two eight nodes lane).natDegree ≤ d := by
  unfold absorptionBlocksPolynomial
  split_ifs
  · exact hf
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le hf ht)
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le hf ht)) he)) hn)

theorem absorptionLanePolynomial_degree (low fixed two eight nodes : Polynomial QM31Exact)
    (opening : Nat → Polynomial QM31Exact) (lane dl dh dz : Nat)
    (hl : low.natDegree ≤ dl) (hf : fixed.natDegree ≤ dh) (ht : two.natDegree ≤ dh)
    (he : eight.natDegree ≤ dh) (hn : nodes.natDegree ≤ dh) (hz : (opening lane).natDegree ≤ dz) :
    (absorptionLanePolynomial low fixed two eight nodes opening lane).natDegree ≤ dl+dh+dz := by
  have hb := absorptionBlocksPolynomial_degree fixed two eight nodes lane dh hf ht he hn
  have hm : (low*absorptionBlocksPolynomial fixed two eight nodes lane).natDegree ≤ dl+dh :=
    Polynomial.natDegree_mul_le.trans (by omega)
  exact Polynomial.natDegree_mul_le.trans (by omega)

#print axioms absorptionLanePolynomial_degree
end I3
