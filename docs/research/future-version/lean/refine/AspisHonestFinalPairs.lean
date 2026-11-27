import AspisHonestRestoredFinalChecks

/-! Fix the certificate pairs independently of roots, slots and certificate
bytes. Their final equations follow by symbolic field projections. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestFinalPairs
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestOpeningFolds HonestRestoredFoldChecks HonestRestoredFunctionals
attribute [local instance] Classical.propDecidable

abbrev ideal (d : HonestSpend.Data) := HonestOpeningMatches.matching (m d)
  (HonestOpeningRows.rows zeroCS 0 0) gamma 0 0 0 0

def rounds (d : HonestSpend.Data) := HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK
  (fun _ => 0) (ideal d) HonestMergedOrder.queries 0 0

theorem rounds_length (d : HonestSpend.Data) : (rounds d).length = 6 :=
  HonestOpeningFinalChecks.rounds6_length ..

def pairs (d : HonestSpend.Data) (i : Fin 6) : HonestCertificate.Pair :=
  ((rounds d)[i.val]'(by rw [rounds_length]; exact i.isLt)).2

theorem rounds_congr (iota : AspisV8R15.ExactTowerBase.QM31Exact →+* WideExact)
    (ch : Fin 6 → AspisV8R15.ExactTowerBase.QM31Exact)
    (a b : MatchingSupport.Data WideExact) (q : Fin 22 → Fin 262144)
    (rho lam : AspisV8R15.ExactTowerBase.QM31Exact)
    (hf : a.f = b.f) (hw : AspisAcceptance.relW a = AspisAcceptance.relW b) :
    HonestOpeningFinalChecks.rounds6 iota ch a q rho lam =
      HonestOpeningFinalChecks.rounds6 iota ch b q rho lam := by
  unfold HonestOpeningFinalChecks.rounds6
  have hu : AspisAcceptance.uvecg iota a q rho lam = AspisAcceptance.uvecg iota b q rho lam := by
    unfold AspisAcceptance.uvecg
    rw [hw]
  exact congrArg₂ (HonestFinalSumcheck.rounds iota (List.ofFn ch))
    (congrArg AspisAcceptance.natVec hf) hu

theorem rounds_of_functionals (coeffs : Coeffs) (rows : Rows)
    (g k a0 a1 : WideExact) (rt : State)
    (W : Fin 29 → InitialWord WideExact) (V' : FinalWord WideExact)
    (F' : Fin 6 → ConcreteBinding.Functional WideExact) (F0' : ConcreteBinding.Functional WideExact)
    (hF : F' = F rows) (hF0 : F0' = F0 rows)
    (rho lam : AspisV8R15.ExactTowerBase.QM31Exact)
    (ch : Fin 6 → AspisV8R15.ExactTowerBase.QM31Exact) :
    HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK ch
      (SelectedOpeningData.data (payloads coeffs rows g k a0 a1 rt) W V' F' F0' g k a0 a1)
      HonestMergedOrder.queries rho lam =
    HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK ch
      (HonestOpeningMatches.matching coeffs rows g k a0 a1 0) HonestMergedOrder.queries rho lam := by
  apply rounds_congr
  · rfl
  · have hw := congrArg₂ (fun F F0 => FunctionalWeights.weights F F0 k) hF hF0
    exact congrArg (fun weight => RoundPairing.dualFold (n := 64) a1
      (RoundPairing.dualFold (n := 256) a0 weight)) hw

theorem rounds_agree (d : HonestSpend.Data) (root r0 : State) (p : SemanticPrefixCodec.Full)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (cert : Fin 6 → HonestCertificate.Pair) :
    HonestOpeningFinalChecks.rounds6 LiteralOpeningView.eK (fun _ => 0)
      (data d zeroCS root r0 p s n0 n1 n2 cert) HonestMergedOrder.queries 0 0 = rounds d := by
  apply rounds_of_functionals (m d) (HonestOpeningRows.rows zeroCS 0 0) gamma 0 0 0 root
  · exact (view_functionals (selected d zeroCS root r0 p s n0 n1 n2 cert) p).1
  · exact (view_functionals (selected d zeroCS root r0 p s n0 n1 n2 cert) p).2

theorem challenges (d : HonestSpend.Data) : (rounds d).map Prod.fst = List.ofFn (fun _ : Fin 6 => (0 : AspisV8R15.ExactTowerBase.QM31Exact)) :=
  HonestFinalSumcheck.challenges_read ..

theorem challenge_at (d : HonestSpend.Data) (i : Fin 6) :
    ((rounds d)[i.val]'(by rw [rounds_length]; exact i.isLt)).1 = 0 := by
  have h := congrArg (fun xs => xs[i.val]?) (challenges d)
  rw [List.getElem?_map,List.getElem?_eq_getElem (by rw [rounds_length]; exact i.isLt)] at h
  simp only [Option.map_some,List.getElem?_ofFn,dite_eq_left i.isLt] at h
  exact Option.some.inj h

#print axioms rounds_congr
#print axioms rounds_length
#print axioms rounds_of_functionals
#print axioms rounds_agree
#print axioms challenges
#print axioms challenge_at
end AspisRefine.HonestFinalPairs
