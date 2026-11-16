import AspisFirstChannelSum
import AspisAcceptanceAlgebra

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisV5ComponentCConcreteFoldLinearity AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder AspisCircleTensorBinding AspisV7ExactOneFoldDomains AspisWide.FinalEncoder

/-- Input representation only: each physically decoded lane slot is the
corresponding child of one global model word. This does not assert a fold. -/
def FirstInitialRepresentation (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact) : Prop :=
  ∀ j l s, firstPhysicalWord openings hlen j l s = d.W l (childIndex (q j) s)

/-- Exact selected V input representation, without assuming parent uniqueness
or deriving byte equality from equality of hashes. -/
def FirstSelectedRepresentation (openings : Slice U8) (queries : Array U32 22#usize)
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact) : Prop :=
  ∀ j : Fin 22, firstRightValue (Parser.byteSlice openings (j.val*832) 832)
    ⟨(queries.val[j.val]'(by simp)).val%4,Nat.mod_lt _ (by decide)⟩ = d.V (q j)

theorem first_physical_batched_model (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (hw : FirstInitialRepresentation openings hlen q d)
    (hg : ∀ l : Fin 29, absE (g.val[l.val]'(by simp)) = d.gamma^l.val)
    (j : Fin 22) (s : Fin 4) :
    firstPhysicalBatchedValue openings hlen g j s =
      AspisR1.TwoFoldExtraction.batchedWord d.W d.gamma (childIndex (q j) s) := by
  unfold firstPhysicalBatchedValue AspisR1.TwoFoldExtraction.batchedWord
    AspisV6Width29CorrelatedAgreement.width29CurveValue
    AspisV6Width29CorrelatedAgreement.width29Batch
  apply Finset.sum_congr rfl
  intro l _
  rw [hg l,hw j l s,mul_comm]

theorem first_fold_decoder {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K] (alpha : K)
    (f : Fin 1048576 → K) (u : Fin 262144) :
    coefficientFoldValue alpha (AspisV5FriConcreteEncoderCommutation.radix4Decode
      (2*exactCircleY u)⁻¹ (-(2*exactCircleY u)⁻¹) (2*exactCircleX u)⁻¹
      ![f (childIndex u 0),f (childIndex u 1),f (childIndex u 2),f (childIndex u 3)]) =
      AspisR1.FirstFold.foldWord alpha f u := by
  have hv : ![f (childIndex u 0),f (childIndex u 1),f (childIndex u 2),f (childIndex u 3)] =
      (fun s : Fin 4 => f (childIndex u s)) := by
    funext s
    fin_cases s <;> rfl
  simp only [AspisR1.FirstFold.foldWord,AspisR1.FirstFold.channels,AspisR1.FirstFold.fibreTransform,AspisR1.FirstFold.fibre]
  exact congrArg (fun v : Fin 4 → K => coefficientFoldValue alpha
    (AspisV5FriConcreteEncoderCommutation.radix4Decode
      (2*exactCircleY u)⁻¹ (-(2*exactCircleY u)⁻¹) (2*exactCircleX u)⁻¹ v)) hv

/-- Physical source cubic, on the global-word input representation domain,
is exactly the model's batched first-fold left side. -/
theorem first_physical_cubic_model (openings : Slice U8) (hlen : 18304 ≤ openings.val.length)
    (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (q : Fin 22 → Fin 262144) (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (hq : ∀ j : Fin 22, (queries.val[j.val]'(by simp)).val = (q j).val)
    (hw : FirstInitialRepresentation openings hlen q d)
    (hg : ∀ l : Fin 29, absE (g.val[l.val]'(by simp)) = d.gamma^l.val) :
    firstCubic d.alpha0
      (firstPhysicalChannel openings hlen queries rho g 0) (firstPhysicalChannel openings hlen queries rho g 1)
      (firstPhysicalChannel openings hlen queries rho g 2) (firstPhysicalChannel openings hlen queries rho g 3) =
      ∑ j : Fin 22, (algebraMap QM31Exact AspisWideTower.WideExact (absQM31 rho))^j.val *
        AspisR1.FirstFold.foldWord d.alpha0 (AspisR1.TwoFoldExtraction.batchedWord d.W d.gamma) (q j) := by
  have hc (k : Fin 4) : firstPhysicalChannel openings hlen queries rho g k =
      ∑ j : Fin 22, firstRadixWeight ((algebraMap QM31Exact AspisWideTower.WideExact (absQM31 rho))^j.val)
        (exactCircleX (K := AspisWideTower.WideExact) (q j)) (exactCircleY (K := AspisWideTower.WideExact) (q j)) k *
        firstSigned (firstPhysicalBatchedValue openings hlen g j 0) (firstPhysicalBatchedValue openings hlen g j 1)
          (firstPhysicalBatchedValue openings hlen g j 2) (firstPhysicalBatchedValue openings hlen g j 3) k := by
    refine (first_physical_channel_sum openings hlen queries rho g k).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun x : AspisWideTower.WideExact => x * _) (first_physical_circle_model queries rho q hq j k)
  conv_lhs => rw [hc 0,hc 1,hc 2,hc 3]
  conv_lhs => rw [first_radix_cubic_sum Finset.univ]
  conv_lhs => simp only [first_physical_batched_model openings hlen g q d hw hg]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun v : AspisWideTower.WideExact => _ * v)
  exact first_fold_decoder _ _ _

theorem first_physical_rhs_model (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31) (q : Fin 22 → Fin 262144)
    (d : AspisR1.MatchingSupport.Data AspisWideTower.WideExact)
    (hv : FirstSelectedRepresentation openings queries q d) :
    firstPhysicalRhs openings queries rho =
      ∑ j : Fin 22, (algebraMap QM31Exact AspisWideTower.WideExact (absQM31 rho))^j.val * d.V (q j) := by
  unfold firstPhysicalRhs
  apply Finset.sum_congr rfl
  intro j _
  rw [hv j,map_pow,mul_comm]

#print axioms first_fold_decoder
#print axioms first_physical_batched_model
#print axioms first_physical_cubic_model
#print axioms first_physical_rhs_model
end AspisRefine
