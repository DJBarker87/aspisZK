import AspisHonestWordPacking
import AspisHonestFibreTransport
import AspisHonestRestoredMatching

/-! First-fold matching of actual selected-map words. The packed families
are fixed from the placed coefficient construction before query selection. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredFoldChecks
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestOpeningFolds HonestWordPacking
open OraclePortStoredDecisionDraftC4
attribute [local instance] Classical.propDecidable

abbrev m (d : HonestSpend.Data) := HonestOpeningConstruction.coeffs d
abbrev w1 (d : HonestSpend.Data) := HonestCommittedWords.c1 d rowEquiv
abbrev w2 (d : HonestSpend.Data) := HonestCommittedWords.c2 d rowEquiv
abbrev gamma : WideExact := R0C.ModuloField.gamma 0
abbrev wV (d : HonestSpend.Data) := HonestOpeningFolds.V (m d) gamma 0
abbrev openingData (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide) (root : State) :=
  HonestOpeningConstruction.data d cs 0 0 gamma 0 0 0 root

variable (d : HonestSpend.Data) (cs : List SemanticCoefficientCodec.LowWide)
    (root r0 : State) (p : SemanticPrefixCodec.Full)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev selected := HonestWordPacking.selected r0 p (openingData d cs root)
  (w1 d) (w2 d) (wV d) s n0 n1 n2 pairs
abbrev data := HonestRestoredMatching.data r0 p (openingData d cs root)
  (c1 (w1 d)) (c2 (w2 d)) (folded (wV d)) s n0 n1 n2 pairs HonestMergedOrder.queries

theorem word_fibre (lane : Fin 29) (pos : Fin 22) (slot : Fin 4) :
    (data d cs root r0 p s n0 n1 n2 pairs).W lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) =
    HonestOpeningMatches.W (m d) lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) := by
  have h := HonestWordPacking.word_fibre r0 p (openingData d cs root)
    (w1 d) (w2 d) (wV d) s n0 n1 n2 pairs ExactBaseProjection.embed LiteralOpeningView.eK lane pos slot
  have hw := congrFun (congrFun (HonestOpeningConstruction.word_read d).symm lane)
    (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot)
  exact h.trans hw

theorem match_first (pos : Fin 22) :
    MatchingSupport.match0 (data d cs root r0 p s n0 n1 n2 pairs) (HonestMergedOrder.queries pos) := by
  change FirstFold.foldWord 0 (TwoFoldExtraction.batchedWord
    (data d cs root r0 p s n0 n1 n2 pairs).W gamma) (HonestMergedOrder.queries pos) =
      (selected d cs root r0 p s n0 n1 n2 pairs).final (HonestMergedOrder.queries pos)
  calc
    _ = FirstFold.foldWord 0 (TwoFoldExtraction.batchedWord (HonestOpeningMatches.W (m d)) gamma)
        (HonestMergedOrder.queries pos) :=
      HonestFibreTransport.first _ _ _ _ (HonestFibreTransport.batched _ _ _ _
        (word_fibre d cs root r0 p s n0 n1 n2 pairs · pos ·))
    _ = wV d (HonestMergedOrder.queries pos) :=
      HonestOpeningMatches.match_first (m d) (HonestOpeningRows.rows cs 0 0) gamma 0 0 0 root _
    _ = _ := (HonestWordPacking.folded_query r0 p (openingData d cs root)
      (w1 d) (w2 d) (wV d) s n0 n1 n2 pairs pos).symm

theorem second_of_fibres (coeffs : Coeffs) (rows : Rows)
    (g k a0 a1 : WideExact) (rt : State)
    (W : Fin 29 → InitialWord WideExact) (V' : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact)
    (q : Fin 262144)
    (hV : ∀ slot, V' (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) q) slot) =
      V coeffs g a0 (AspisR1.childIndex (AspisR1.parentIndex (n := 65536) q) slot)) :
    MatchingSupport.match1 (SelectedOpeningData.data (payloads coeffs rows g k a0 a1 rt)
      W V' F F0 g k a0 a1) q :=
  (HonestFibreTransport.second a1 V' (V coeffs g a0) (AspisR1.parentIndex (n := 65536) q) hV).trans
    (HonestOpeningMatches.match_second coeffs rows g k a0 a1 rt q)

theorem match_second (pos : Fin 22) :
    MatchingSupport.match1 (data d cs root r0 p s n0 n1 n2 pairs) (HonestMergedOrder.queries pos) := by
  apply second_of_fibres (m d) (HonestOpeningRows.rows cs 0 0) gamma 0 0 0 root
  intro slot
  have hp : AspisR1.parentIndex (HonestMergedOrder.queries pos) =
      (⟨pos.val, by have := pos.isLt; omega⟩ : Fin 65536) := by
    apply Fin.ext
    change 4*pos.val/4 = pos.val
    omega
  rw [hp]
  exact HonestWordPacking.folded_fibre r0 p (openingData d cs root)
    (w1 d) (w2 d) (wV d) s n0 n1 n2 pairs pos slot

theorem first_batch (rho : AspisV8R15.ExactTowerBase.QM31Exact) :
    AspisAcceptance.FirstBatch LiteralOpeningView.eK rho
      (data d cs root r0 p s n0 n1 n2 pairs) HonestMergedOrder.queries :=
  HonestOpeningFinalChecks.first_batch_of_matching _ _ _ _
    (match_first d cs root r0 p s n0 n1 n2 pairs)

#print axioms word_fibre
#print axioms match_first
#print axioms second_of_fibres
#print axioms match_second
#print axioms first_batch
end AspisRefine.HonestRestoredFoldChecks
