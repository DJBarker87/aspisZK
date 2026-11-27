import GuardBridgeEarlySplit

/-! Delta-source M/G round polynomial derived from the actual cube and mask.
The weight function is displayed explicitly; identification with the issued
public weight reader is still required and is not a hidden hypothesis. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyMGRound
open Polynomial PTOP.EarlyRows PTOP.GuardBridgeEarlyDelta2
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlySplit
open PTOP.GuardBridgeEarlyPolynomialCore
variable {F : Type*} [Field F]

def weightPower {n : Nat} (w : Fin n → F) (tower constant : F) (e : Nat)
    (x : List F) : F := tower*((linearForm w x)^e+constant)

def roundPolynomial (scale a b constant : F) (e : Nat) (bit : Bool) : Polynomial F :=
  C scale*((linearPower a b e+C constant)*(if bit then X else 1-X))

theorem cube_round_mask {p q : Nat} (left : Fin p → Bool) (bit : Bool)
    (right : Fin q → Bool) (x : List F) (X : F) (w : Fin 29 → List F → F)
    (lane : Fin 29) (v : F) (AddedPrefixLength : x.length=p) :
    cube q (fun s => mask w
      (Pi.single lane (Pi.single (Fin.append left (Fin.cons bit right)) v)) (x++X::s)) =
      rowWeight left x*(if bit then X else 1-X)*w lane (x++X::booleanPoint right)*v := by
  have h : (fun s => mask w
      (Pi.single lane (Pi.single (Fin.append left (Fin.cons bit right)) v)) (x++X::s)) =
      fun s => v*(rowWeight (Fin.append left (Fin.cons bit right)) (x++X::s)*
        w lane (x++X::s)) := by
    funext s
    rw [mask_single]
    ring
  rw [h,cube_mul,cube_round_delta left bit right x X (w lane) AddedPrefixLength]
  ring

/-- Coverage_linear is the prefix contribution plus the one Boolean suffix;
the current variable contributes b*X separately. -/
theorem weightPower_round {p q : Nat} (aw : Fin p → F) (bw : Fin q → F)
    (b tower constant : F) (e : Nat) (right : Fin q → Bool) (x : List F) (X : F)
    (AddedPrefixLength : x.length=p) :
    weightPower (Fin.append aw (Fin.cons b bw)) tower constant e
      (x++X::booleanPoint right) =
      tower*((linearForm aw x+linearForm bw (booleanPoint right)+b*X)^e+constant) := by
  unfold weightPower
  rw [linearForm_append aw (Fin.cons b bw) x _ AddedPrefixLength,linearForm_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]
  congr 2
  ring

theorem roundPolynomial_eval (scale a b constant X : F) (e : Nat) (bit : Bool) :
    (roundPolynomial scale a b constant e bit).eval X =
      scale*((a+b*X)^e+constant)*(if bit then X else 1-X) := by
  cases bit <;> simp [roundPolynomial,linearPower,mul_assoc]

/-- The actual suffix sum on a delta source is the displayed round
polynomial. No interpolation or coefficient dictionary is assumed. -/
theorem cube_round_weightPower {p q : Nat} (left : Fin p → Bool) (bit : Bool)
    (right : Fin q → Bool) (aw : Fin p → F) (bw : Fin q → F)
    (b tower constant v : F) (e : Nat) (x : List F) (X : F) (lane : Fin 29)
    (AddedPrefixLength : x.length=p) :
    cube q (fun s => mask (fun _ => weightPower (Fin.append aw (Fin.cons b bw))
      tower constant e)
      (Pi.single lane (Pi.single (Fin.append left (Fin.cons bit right)) v)) (x++X::s)) =
    (roundPolynomial (rowWeight left x*tower*v)
      (linearForm aw x+linearForm bw (booleanPoint right)) b constant e bit).eval X := by
  rw [cube_round_mask left bit right x X _ lane v AddedPrefixLength,
    weightPower_round aw bw b tower constant e right x X AddedPrefixLength,
    roundPolynomial_eval]
  ring

theorem roundPolynomial_coeff (scale a b constant : F) (e k : Nat) (bit : Bool) :
    (roundPolynomial scale a b constant e bit).coeff (k+1) =
      scale*(if bit then (linearPower a b e+C constant).coeff k else
        (linearPower a b e+C constant).coeff (k+1)-
          (linearPower a b e+C constant).coeff k) := by
  unfold roundPolynomial
  rw [Polynomial.coeff_C_mul]
  have h := round_coeff (linearPower a b e+C constant) bit k
  cases bit <;> simpa using congrArg (fun z : F => scale*z) h

#print axioms cube_round_mask
#print axioms weightPower_round
#print axioms roundPolynomial_eval
#print axioms cube_round_weightPower
#print axioms roundPolynomial_coeff
end PTOP.GuardBridgeEarlyMGRound
