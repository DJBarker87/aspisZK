import R1SecondFoldRestoration
import R1FoldCoefficientBridge

/-! Forward second-fold encoder identity on the unchanged ordered log-18
geometry. Natural-basis and inverse lemmas are symbolic; no stored node,
permutation, coefficient table or word universe is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSecondFold
open AspisR1.SecondFoldRestoration
open AspisCircleGroupOrder AspisCircleTensorBinding
open AspisV5FriReleasedLineGeometry AspisV7ExactOneFoldDomains
open AspisV5FriConcreteEncoderApplicability AspisV5FriConcreteEncoderCommutation
open AspisWide.FinalEncoder
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod P) K]
open scoped BigOperators
noncomputable def secondEncoderLinear :
    SmallMessage K →ₗ[K] ParentWord K where
  toFun := AspisR1.ConcreteProjection.secondEncoder
  map_add' a b := by
    funext i
    simp [AspisR1.ConcreteProjection.secondEncoder, AspisR1.naturalEval,
      add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [AspisR1.ConcreteProjection.secondEncoder, AspisR1.naturalEval,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro j _hj
    ring

theorem secondEncoderLinear_eq_eval (a : SmallMessage K) (i : Fin 65536) :
    secondEncoderLinear a i =
      (naturalCoefficientPolynomial a).eval
        (algebraMap (ZMod P) K (storedLine16X i)) := by
  change AspisR1.naturalEval a _ = _
  rw [naturalCoefficientPolynomial_eval_eq_sum (by omega)]
  rfl

theorem exactFinal_join_radix4 (b : Fin 4 → SmallMessage K)
    (k : Fin 262144) :
    exactFinalEncoder (join b) k =
      AspisV5FriConcreteEncoderCommutation.radix4Evaluate
        (x0 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (x1 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (x2 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (fun s => secondEncoderLinear (b s)
          (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (AspisV5FriConcreteEncoderCommutation.slotIndex (n := 65536) k) := by
  let encoder := secondEncoderLinear (K := K)
  let parentPoint : Fin 65536 → K :=
    fun i => algebraMap (ZMod P) K (storedLine16X i)
  let childPoint : Fin 262144 → K :=
    fun i => algebraMap (ZMod P) K (storedFirstLineX18 i)
  have hLift := AspisV5FriConcreteEncoderApplicability.radix4LiftEncoder_eq_natural_eval
    (K := K) (n := 64) (m := 65536) (by omega)
    encoder parentPoint x0 x1 x2 childPoint
    (by
      intro message i
      exact secondEncoderLinear_eq_eval (K := K) message i)
    (concreteGeometry (K := K)) (join b) k
  have hExact := AspisR1.ConcreteProjection.exactFinal_eq_naturalEval
    (K := K) (join b) k
  have hpoly : (naturalCoefficientPolynomial (join b)).eval
      (algebraMap (ZMod P) K (storedFirstLineX18 k)) =
        AspisR1.naturalEval (join b)
          (algebraMap (ZMod P) K (storedFirstLineX18 k)) := by
    rw [naturalCoefficientPolynomial_eval_eq_sum (by omega)]
    rfl
  calc
    exactFinalEncoder (join b) k = AspisR1.naturalEval (join b)
        (algebraMap (ZMod P) K (storedFirstLineX18 k)) := hExact
    _ = (naturalCoefficientPolynomial (join b)).eval
        (algebraMap (ZMod P) K (storedFirstLineX18 k)) := hpoly.symm
    _ = AspisV5FriConcreteEncoderCommutation.radix4LiftEncoder
        encoder x0 x1 x2 (join b) k := hLift.symm
    _ = AspisV5FriConcreteEncoderCommutation.radix4Evaluate
        (x0 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (x1 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (x2 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (fun s => secondEncoderLinear (b s)
          (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
        (AspisV5FriConcreteEncoderCommutation.slotIndex (n := 65536) k) := by
      rw [← AspisV5FriConcreteEncoderCommutation.childIndex_parentIndex_slotIndex
        (n := 65536) k]
      rw [AspisV5FriConcreteEncoderCommutation.radix4LiftEncoder_apply_child]
      simp only [AspisV5FriConcreteEncoderCommutation.parentIndex_childIndex,
        AspisV5FriConcreteEncoderCommutation.slotIndex_childIndex]
      have hvec :
          (fun lane : Fin 4 => encoder
            (AspisV5FriConcreteEncoderCommutation.coefficientLane 64 lane (join b))
            (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k)) =
          (fun lane => secondEncoderLinear (b lane)
            (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k)) := by
        funext lane
        rw [lane_join]
      exact congrArg (fun v : Fin 4 → K =>
        AspisV5FriConcreteEncoderCommutation.radix4Evaluate
          (x0 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
          (x1 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k))
          (x2 (AspisV5FriConcreteEncoderCommutation.parentIndex (n := 65536) k)) v
          (AspisV5FriConcreteEncoderCommutation.slotIndex (n := 65536) k)) hvec


theorem encoded_channels (q : Fin 256 → K) (s : Fin 4) (i : Fin 65536) :
    channels (exactFinalEncoder q) s i =
      AspisR1.ConcreteProjection.secondEncoder (coefficientLane 64 s q) i := by
  have hj : join (fun s => coefficientLane 64 s q) = q := by
    funext k
    simp only [join, coefficientLane_apply, childIndex_parentIndex_slotIndex]
  have he (t : Fin 4) := exactFinal_join_radix4 (fun s => coefficientLane 64 s q)
    (AspisR1.childIndex i t)
  have hi (t : Fin 4) : parentIndex (n := 65536) (AspisR1.childIndex i t) = i :=
    parentIndex_childIndex i t
  have hs (t : Fin 4) : slotIndex (n := 65536) (AspisR1.childIndex i t) = t :=
    slotIndex_childIndex i t
  simp only [hj, hi, hs] at he
  change transform i (fun t => exactFinalEncoder q (AspisR1.childIndex i t)) s = _
  have hv : (fun t => exactFinalEncoder q (AspisR1.childIndex i t)) =
      radix4Evaluate (x0 i) (x1 i) (x2 i)
        (fun s => secondEncoderLinear (coefficientLane 64 s q) i) := funext he
  rw [hv, channel_encode_decode]
  rfl

theorem fold_encoded (q : Fin 256 → K) (alpha : K) :
    foldWord alpha (exactFinalEncoder q) =
      AspisR1.ConcreteProjection.secondEncoder (AspisR1.RoundPairing.primalFold (n := 64) alpha q) := by
  funext i
  simp only [foldWord, encoded_channels]
  rw [← AspisR1.FoldCoefficientBridge.coefficientFoldLayer_eq_primalFold (n := 64)]
  exact (encoder_coefficientFoldLayer_apply (secondEncoderLinear (K := K)) alpha q i).symm

#print axioms secondEncoderLinear_eq_eval
#print axioms exactFinal_join_radix4
#print axioms encoded_channels
#print axioms fold_encoded
end AspisRefine.HonestSecondFold
