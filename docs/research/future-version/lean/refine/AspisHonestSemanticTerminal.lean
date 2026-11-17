import AspisHonestRestoredFinalChecks
import AspisHonestSumcheckChecks

/-! Identify the unchanged semantic terminal at the reached zero challenges
with the placed trace's serialized virtual polynomial. No endpoint is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestSemanticTerminal
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestRestoredFoldChecks HonestRestoredFunctionals
attribute [local instance] Classical.propDecidable
attribute [local irreducible] R0P.SemSource.terminalValue R0P.Mask.maskClaimsR0

abbrev zeroAlpha : Fin 10 → SemanticCoefficientCodec.LowWide := fun _ => ⟨0,rfl⟩
abbrev payloads (d : HonestSpend.Data) (root : State) :=
  HonestPlacedSerialization.payloads d rowEquiv 0 0 (fun _ => 0) zeroAlpha root
abbrev sem (w : CanonicalCutEnrichedTranscript.Words) (d : HonestSpend.Data) (root : State) :=
  SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2)
    (payloads d root) (fun _ => 0)
abbrev view (w : CanonicalCutEnrichedTranscript.Words) (d : HonestSpend.Data) (root : State) :=
  HonestReaderAssembly.view w (sem w d root) (by simp only [sem,SemanticPayloadView.pairs,List.length_ofFn])

theorem getD_zeros {K : Type} [Zero K] (n i : Nat) :
    (List.ofFn (fun _ : Fin n => (0 : K))).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split <;> rfl

theorem alpha_zero : SelectedOpeningFunctionals.alpha (zeroCS.map Subtype.val) =
    fun _ : Fin 10 => (0 : WideExact) := by
  funext j
  rw [zeroCS_values,HonestOpeningAlpha.alpha_ofFn]

theorem rows_read (d : HonestSpend.Data) :
    R0P.SemSource.rowsOf rowEquiv (tuple (m d)) =
      HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d) := by
  rw [HonestOpeningConstruction.tuple_read]
  exact HonestCommittedWords.rows_read d rowEquiv

theorem point_claims (d : HonestSpend.Data) (root : State) (j : Fin 3) (lane : Fin 29) :
    SelectedOpeningClaims.Y (openingData d zeroCS root).row25 (openingData d zeroCS root).row26
      (openingData d zeroCS root).row27 ⟨j.val,by omega⟩ lane =
    R0P.SemSource.honestClaims (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
      (fun _ => 0) j lane := by
  have h := HonestOpeningConstruction.honest_point_claims d zeroCS 0 0 gamma 0 0 0 root j lane
  rw [alpha_zero,rows_read] at h
  exact h

theorem extra_claims (d : HonestSpend.Data) (root : State) (lane : Fin 29) :
    SelectedOpeningClaims.Y (openingData d zeroCS root).row25 (openingData d zeroCS root).row26
      (openingData d zeroCS root).row27 3 lane =
    R0P.Mask.honestExtra rowEquiv (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
      (fun _ => 0) lane := by
  have h := HonestOpeningConstruction.honest_extra_claims d zeroCS 0 0 gamma 0 0 0 root lane
  rw [alpha_zero,rows_read] at h
  exact h

theorem terminal (d : HonestSpend.Data) (root semRoot : State)
    (pub : R0P.Public SemanticPublicWire.M31) (w : CanonicalCutEnrichedTranscript.Words)
    (W : Fin 29 → InitialWord WideExact) (V : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact) :
    R3SemanticRemainingJoins.terminal pub (view w d semRoot)
      (SelectedOpeningData.data (openingData d zeroCS root) W V F F0 gamma 0 0 0) =
    HonestSelectedSerialized.G rowEquiv (HonestPlacedSerialization.pub d)
      (HonestPlacedSerialization.cells d) 0 0 (fun _ => 0) (fun _ => 0) := by
  have hy : (fun j : Fin 3 => fun lane => SelectedOpeningClaims.Y
      (openingData d zeroCS root).row25 (openingData d zeroCS root).row26
      (openingData d zeroCS root).row27 ⟨j.val,by omega⟩ lane) =
      R0P.SemSource.honestClaims (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun _ => 0) := funext (fun j => funext (point_claims d root j))
  have hx : SelectedOpeningClaims.Y (openingData d zeroCS root).row25
      (openingData d zeroCS root).row26 (openingData d zeroCS root).row27 3 =
      R0P.Mask.honestExtra rowEquiv (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun _ => 0) := funext (extra_claims d root)
  simp only [R3SemanticRemainingJoins.terminal,view,HonestReaderAssembly.view,
    sem,semantic_values,getD_zeros,SelectedOpeningData.data]
  simp only [R0P.Mask.terminalZ,zero_mul,add_zero]
  change R0P.Mask.maskClaimsR0 ConcretePackBasis.basis
    (fun lane => SelectedOpeningClaims.Y _ _ _ 0 lane) (SelectedOpeningClaims.Y _ _ _ 3) (fun _ => 0) = _
  have hy0 := congrFun hy 0
  change (fun lane => SelectedOpeningClaims.Y (openingData d zeroCS root).row25
    (openingData d zeroCS root).row26 (openingData d zeroCS root).row27 0 lane) = _ at hy0
  rw [hy0,hx]
  unfold HonestSelectedSerialized.G R0P.Mask.virtualPolyZ
  simp only [zero_mul,add_zero]

#print axioms getD_zeros
#print axioms alpha_zero
#print axioms rows_read
#print axioms point_claims
#print axioms extra_claims
#print axioms terminal
end AspisRefine.HonestSemanticTerminal
