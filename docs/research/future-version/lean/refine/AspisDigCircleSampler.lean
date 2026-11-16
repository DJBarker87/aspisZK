import AspisDigCircleMap
import contracts.CoreOptionResultCombinators_unwrapOrElse

set_option autoImplicit false
noncomputable section
namespace AspisRefine.CircleMap
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open AspisV8R19.SamplerCirclePolicy AspisV8R19.SourceDuplexStep
open R0P.SemSource
attribute [local instance] Classical.propDecidable
abbrev Row := aspis_core.r0_transcript.CircleRow

theorem ood_good (t : CircleK) (ht : CanonQM31 t) (hi : (absQM31 t).im≠0) :
    ∃ p, aspis_core.circle.secure_ood_circle_point_from_parameter t = .ok (.Ok p) ∧
      CanonPoint p ∧ absPoint p=point (absQM31 t) := by
  obtain ⟨r,hr,hm,hc⟩ := ood_model t ht
  rw [outside_map _ hi] at hm
  cases r with
  | Ok p => exact ⟨p,hr,hc p rfl,Except.ok.inj hm⟩
  | Err e => cases e <;> cases hm

theorem ood_rejected (t : CircleK) (ht : CanonQM31 t) (hi : (absQM31 t).im=0) :
    ∃ e, aspis_core.circle.secure_ood_circle_point_from_parameter t = .ok (.Err e) := by
  obtain ⟨r,hr,hm,hc⟩ := ood_model t ht
  cases r with
  | Err e => exact ⟨e,hr⟩
  | Ok p =>
    by_cases hd : 1+absQM31 t^2=0 <;> simp [mapValue,pureMap,hd,hi] at hm

def fallbackParameter : Row → CircleK
  | .First => ⟨aspis_core.field.CM31.ZERO,aspis_core.field.CM31.ONE⟩
  | .Second => ⟨aspis_core.field.CM31.ONE,aspis_core.field.CM31.ONE⟩

def modelParameter : Row → QM31Exact
  | .First => circleFallbackParameter0
  | .Second => circleFallbackParameter1

def rowIndex : Row → Usize | .First => 0#usize | .Second => 1#usize

theorem fallback_parameter (row : Row) :
    CanonQM31 (fallbackParameter row) ∧
    absQM31 (fallbackParameter row)=modelParameter row ∧
    (modelParameter row).im≠0 := by
  cases row <;> simp [fallbackParameter,modelParameter,CanonQM31,cm31_zero_canon,
    cm31_one_canon,absQM31,absCM31_zero,absCM31_one,
    circleFallbackParameter0,circleFallbackParameter1]

theorem fallback_model (row : Row) :
    ∃ p, aspis_core.transcript.circle_fallback_point (rowIndex row) = .ok p ∧
      CanonPoint p ∧ absPoint p=point (modelParameter row) := by
  obtain ⟨hc,ha,hi⟩ := fallback_parameter row
  obtain ⟨p,hp,hcp,hap⟩ := ood_good (fallbackParameter row) hc (by rw [ha]; exact hi)
  refine ⟨p,?_,hcp,by simpa only [ha] using hap⟩
  have hm0 : (0#usize % 2#usize : Result Usize) = .ok 0#usize := by
    change UScalar.rem _ _ = _
    simp [UScalar.rem]
    apply UScalar.val_eq_imp
    simp [UScalar.val, BitVec.toNat_umod]
  have hm1 : (1#usize % 2#usize : Result Usize) = .ok 1#usize := by
    change UScalar.rem _ _ = _
    simp [UScalar.rem]
    apply UScalar.val_eq_imp
    have hs : 2 < 2 ^ System.Platform.numBits := by
      simpa [UScalar.size, UScalarTy.numBits, Usize.size, Usize.numBits] using (2#usize).hSize
    simp [UScalar.val, BitVec.toNat_umod, Nat.mod_eq_of_lt hs]
  cases row <;> dsimp only [fallbackParameter] at hp <;>
    simp [aspis_core.transcript.circle_fallback_point,rowIndex,hm0,hm1,
      aspis_core.transcript.CIRCLE_FALLBACK_PARAMETERS, Array.index_usize,
      hp]

def sampleCoords (row : Row) (t : QM31Exact) : QM31Exact × QM31Exact :=
  if t.im≠0 then point t else point (modelParameter row)

theorem sample_model (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse) (s : State) (row : Row) :
    ∃ p, aspis_r1_cost_probe.sampler.circle_sample (bytesOf s) row = .ok p ∧
      CanonPoint p ∧ absPoint p=sampleCoords row (qm31Sample s) := by
  unfold AspisContracts.CoreOptionResultCombinators.unwrapOrElse at contract
  obtain ⟨q,hq,hcq,haq⟩ := SamplerValues.qm31_sample_refines s
  by_cases hi : (absQM31 q).im≠0
  · obtain ⟨p,hp,hcp,hap⟩ := ood_good q hcq hi
    refine ⟨p,?_,hcp,?_⟩
    · simp [aspis_r1_cost_probe.sampler.circle_sample,hq,hp,contract]
    · simp only [sampleCoords,←haq,if_pos hi,hap]
  · obtain ⟨e,he⟩ := ood_rejected q hcq (by simpa using hi)
    obtain ⟨p,hp,hcp,hap⟩ := fallback_model row
    refine ⟨p,?_,hcp,?_⟩
    · simp only [aspis_r1_cost_probe.sampler.circle_sample,hq,he,bind_ok,
        contract]
      cases row <;> simpa [rowIndex,
        aspis_r1_cost_probe.sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once] using hp
    · simp only [sampleCoords,←haq,if_neg hi,hap]

def embedPair (p : QM31Exact × QM31Exact) : AspisWideTower.WideExact × AspisWideTower.WideExact :=
  (algebraMap QM31Exact AspisWideTower.WideExact p.1,algebraMap QM31Exact AspisWideTower.WideExact p.2)

def widePoint (p : Point) := embedPair (absPoint p)

def selectedSample (row : Row) (s : State) :=
  match row with | .First => circleSample0 s | .Second => circleSample1 s

theorem coords_model (row : Row) (s : State) :
    embedPair (sampleCoords row (qm31Sample s)) = (selectedSample row s).val := by
  cases row <;>
    simp only [selectedSample,circleSample0,circleSample1,circleSampleParameter0,
      circleSampleParameter1,circleSampleParameterWith,sampleCoords]
  all_goals split <;> simp [embedPair,embedCirclePoint,circleFallback0,circleFallback1,modelParameter]

theorem circle_sample_model (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse) (s : State) (row : Row) :
    ∃ p, aspis_r1_cost_probe.sampler.circle_sample (bytesOf s) row = .ok p ∧
      CanonPoint p ∧ widePoint p=(selectedSample row s).val := by
  obtain ⟨p,hp,hc,ha⟩ := sample_model contract s row
  exact ⟨p,hp,hc,by rw [widePoint,ha,coords_model]⟩

#print axioms ood_good
#print axioms ood_rejected
#print axioms fallback_parameter
#print axioms fallback_model
#print axioms sample_model
#print axioms coords_model
#print axioms circle_sample_model
end AspisRefine.CircleMap
