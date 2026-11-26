import GuardBridgeEarlyMGRound

/-! Degree and canonical coefficient dictionary for the derived M/G delta
round. No degree or source polynomial equality is assumed. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyMGEncode2
open Polynomial PTOP.EarlyRows PTOP.GuardBridgeEarlyDelta2
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlySplit
open PTOP.GuardBridgeEarlyPolynomialCore PTOP.GuardBridgeEarlyMGRound
variable {F : Type*} [Field F]

theorem linearPower_natDegree (a b : F) (e : Nat) :
    (linearPower a b e).natDegree ≤ e := by
  have hl : (C a+C b*X : Polynomial F).natDegree ≤ 1 := by
    apply le_trans (Polynomial.natDegree_add_le _ _)
    apply max_le
    · simp
    · exact le_trans Polynomial.natDegree_mul_le (by simp)
  unfold linearPower
  calc
    ((C a+C b*X)^e).natDegree ≤ e*(C a+C b*X).natDegree := Polynomial.natDegree_pow_le
    _ ≤ e*1 := Nat.mul_le_mul_left e hl
    _ = e := Nat.mul_one e

theorem roundPolynomial_natDegree (scale a b constant : F) (e : Nat) (bit : Bool) :
    (roundPolynomial scale a b constant e bit).natDegree ≤ e+1 := by
  have hs : (linearPower a b e+C constant).natDegree ≤ e :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (linearPower_natDegree a b e) (by simp))
  have hb : (if bit then X else 1-X : Polynomial F).natDegree ≤ 1 := by
    cases bit
    · exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    · simp
  unfold roundPolynomial
  calc
    (C scale*((linearPower a b e+C constant)*(if bit then X else 1-X))).natDegree ≤
      (C scale).natDegree+((linearPower a b e+C constant)*(if bit then X else 1-X)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0+(e+1) := Nat.add_le_add (by simp)
      (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hs hb))
    _ = e+1 := Nat.zero_add _

/-- The 28-node canonical encoder returns the exact delta-source round
coefficients. ADDED inputs are node injectivity, prefix length and e<=26. -/
theorem canonicalEncode_round {p q : Nat} (left : Fin p → Bool) (bit : Bool)
    (right : Fin q → Bool) (aw : Fin p → F) (bw : Fin q → F)
    (b tower constant v : F) (e : Nat) (x : List F) (lane : Fin 29)
    (nodes : Fin 28 → F) (AddedNodesInjective : Function.Injective nodes)
    (AddedPrefixLength : x.length=p) (AddedExponentBound : e ≤ 26) :
    canonicalEncode nodes (fun X => cube q (fun s => mask
      (fun _ => weightPower (Fin.append aw (Fin.cons b bw)) tower constant e)
      (Pi.single lane (Pi.single (Fin.append left (Fin.cons bit right)) v)) (x++X::s))) =
      coeffWire (roundPolynomial (rowWeight left x*tower*v)
        (linearForm aw x+linearForm bw (booleanPoint right)) b constant e bit) := by
  have h : (fun X => cube q (fun s => mask
      (fun _ => weightPower (Fin.append aw (Fin.cons b bw)) tower constant e)
      (Pi.single lane (Pi.single (Fin.append left (Fin.cons bit right)) v)) (x++X::s))) =
      fun X => (roundPolynomial (rowWeight left x*tower*v)
        (linearForm aw x+linearForm bw (booleanPoint right)) b constant e bit).eval X := by
    funext X
    exact cube_round_weightPower left bit right aw bw b tower constant v e x X lane AddedPrefixLength
  rw [h]
  apply canonicalEncode_polynomial nodes AddedNodesInjective
  have hd := roundPolynomial_natDegree (rowWeight left x*tower*v)
    (linearForm aw x+linearForm bw (booleanPoint right)) b constant e bit
  omega

#print axioms linearPower_natDegree
#print axioms roundPolynomial_natDegree
#print axioms canonicalEncode_round
end PTOP.GuardBridgeEarlyMGEncode2
