import AspisHonestOpeningMatches

/-! Symbolic locality of the two encoder folds. Only the four reached symbols
are used; equality of entire committed words is unnecessary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFibreTransport
open AspisR1 AspisPool.AlgorithmicCircleDecoderV7
open AspisV5ComponentCConcreteFoldLinearity
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod AspisCircleGroupOrder.P) K]

theorem first (alpha : K) (f g : InitialWord K) (u : Fin 262144)
    (h : ∀ slot, f (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) =
      g (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot)) :
    FirstFold.foldWord alpha f u = FirstFold.foldWord alpha g u := by
  have hf : FirstFold.fibre f u = FirstFold.fibre g u := funext h
  simp only [FirstFold.foldWord, FirstFold.channels, hf]

theorem batched (gamma : K) (W W' : Fin 29 → InitialWord K) (u : Fin 262144)
    (h : ∀ lane slot, W lane (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) =
      W' lane (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot)) (slot : Fin 4) :
    TwoFoldExtraction.batchedWord W gamma (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) =
      TwoFoldExtraction.batchedWord W' gamma (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) := by
  unfold TwoFoldExtraction.batchedWord AspisV6Width29CorrelatedAgreement.width29CurveValue
  exact congrArg (fun values => AspisV6Width29CorrelatedAgreement.width29Batch values gamma)
    (funext (fun lane => h lane slot))

theorem second (alpha : K) (V V' : FinalWord K) (u : Fin 65536)
    (h : ∀ slot, V (AspisR1.childIndex u slot) = V' (AspisR1.childIndex u slot)) :
    AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
      (SecondFoldRestoration.channels V) alpha u =
    AspisV5FriDegreeThreeCorrelatedAgreement.curveValue
      (SecondFoldRestoration.channels V') alpha u := by
  have hf : (fun slot => V (AspisR1.childIndex u slot)) =
      (fun slot => V' (AspisR1.childIndex u slot)) := funext h
  simp only [AspisV5FriDegreeThreeCorrelatedAgreement.curveValue, SecondFoldRestoration.channels, hf]

#print axioms first
#print axioms batched
#print axioms second
end AspisRefine.HonestFibreTransport
