import AspisDigFieldFacts
import AspisDigSamplerValues
import R0P.CircleSampler

set_option autoImplicit false
noncomputable section
namespace AspisRefine.CircleMap
attribute [local instance] Classical.propDecidable
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase AspisV8R15.CircleChord
open AspisV8R19.SamplerCirclePolicy
abbrev Point := aspis_core.circle.SecureCirclePoint
abbrev Error := aspis_core.circle.CirclePointError
abbrev RawResult := core.result.Result Point Error

def absPoint (p : Point) : QM31Exact × QM31Exact := (absQM31 p.x,absQM31 p.y)
def CanonPoint (p : Point) : Prop := CanonQM31 p.x ∧ CanonQM31 p.y

theorem cm_zero_iff (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    x = aspis_core.field.CM31.ZERO ↔ absCM31 x=0 := by
  constructor
  · intro h; rw [h,absCM31_zero]
  · intro h
    have ha : x.a=aspis_core.field.M31.ZERO := absM31_injective_on _ _ hx.1 m31_zero_canon
      (by simpa [absCM31, absM31_zero] using congrArg (fun z : CM31Exact => z.re) h)
    have hb : x.b=aspis_core.field.M31.ZERO := absM31_injective_on _ _ hx.2 m31_zero_canon
      (by simpa [absCM31, absM31_zero] using congrArg (fun z : CM31Exact => z.im) h)
    cases x
    simp_all [aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]

theorem cm_eq (x y : aspis_core.field.CM31) :
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq x y = .ok (decide (x=y)) := by
  cases x with | mk a b =>
    cases y with | mk c d =>
      by_cases ha : a=c <;> by_cases hb : b=d <;>
        simp [aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
          aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,ha,hb]

theorem parameter_singular (t : CircleK) (ht : CanonQM31 t)
    (hd : 1+absQM31 t^2=0) :
    aspis_core.circle.secure_circle_point_from_parameter t = .ok (.Err .SingularParameter) := by
  obtain ⟨sq,hsq,hcsq,hasq⟩ := fieldFact_QM31_square t ht
  obtain ⟨d,hdop,hcd,had⟩ := fieldFact_QM31_add _ sq qm31_one_canon hcsq
  have hz : absQM31 d=0 := by rw [had,absQM31_one,hasq]; exact hd
  have hi := (fieldFact_QM31_try_inv d hcd).1 hz
  simp [aspis_core.circle.secure_circle_point_from_parameter,hsq,hdop,hi]

theorem parameter_regular (t : CircleK) (ht : CanonQM31 t)
    (hd : 1+absQM31 t^2≠0) :
    ∃ p, aspis_core.circle.secure_circle_point_from_parameter t = .ok (.Ok p) ∧
      CanonPoint p ∧ absPoint p=point (absQM31 t) := by
  obtain ⟨sq,hsq,hcsq,hasq⟩ := fieldFact_QM31_square t ht
  obtain ⟨d,hdop,hcd,had⟩ := fieldFact_QM31_add _ sq qm31_one_canon hcsq
  have hdv : absQM31 d=1+absQM31 t^2 := by rw [had,absQM31_one,hasq]
  obtain ⟨v,hv,hcv,hav⟩ := (fieldFact_QM31_try_inv d hcd).2 (by rw [hdv]; exact hd)
  obtain ⟨num,hn,hcn,han⟩ := fieldFact_QM31_sub _ sq qm31_one_canon hcsq
  obtain ⟨x,hx,hcx,hax⟩ := fieldFact_QM31_mul num v hcn hcv
  obtain ⟨twice,h2,hc2,ha2⟩ := fieldFact_QM31_add t t ht ht
  obtain ⟨y,hy,hcy,hay⟩ := fieldFact_QM31_mul twice v hc2 hcv
  refine ⟨⟨x,y⟩,?_,⟨hcx,hcy⟩,?_⟩
  · simp only [aspis_core.circle.secure_circle_point_from_parameter,hsq,hdop,hv,hn,hx,h2,hy,bind_ok]
  · change (absQM31 x, absQM31 y) = (px (absQM31 t), py (absQM31 t))
    apply Prod.ext
    · change absQM31 x = (1-absQM31 t^2)/(1+absQM31 t^2)
      rw [hax,han,hav,hdv,hasq,absQM31_one,div_eq_mul_inv]
    · change absQM31 y = (2*absQM31 t)/(1+absQM31 t^2)
      rw [hay,ha2,hav,hdv,div_eq_mul_inv,two_mul]

def mapValue : RawResult → Except MapError (QM31Exact × QM31Exact)
  | .Ok p => .ok (absPoint p)
  | .Err .SingularParameter => .error .singular
  | .Err .ParameterInCm31Subfield => .error .subfield

/-- Whole canonical domain, including the singular-before-subfield ordering. -/
theorem ood_model (t : CircleK) (ht : CanonQM31 t) :
    ∃ r, aspis_core.circle.secure_ood_circle_point_from_parameter t = .ok r ∧
      mapValue r = pureMap (absQM31 t) ∧
      (∀ p, r=.Ok p → CanonPoint p) := by
  classical
  by_cases hd : 1+absQM31 t^2=0
  · refine ⟨.Err .SingularParameter,?_,?_,?_⟩
    · simp [aspis_core.circle.secure_ood_circle_point_from_parameter,
        parameter_singular t ht hd,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [mapValue,pureMap,hd]
    · intro p h; cases h
  · obtain ⟨p,hp,hcp,hap⟩ := parameter_regular t ht hd
    have hi : (t.c1=aspis_core.field.CM31.ZERO) ↔ (absQM31 t).im=0 := cm_zero_iff t.c1 ht.2
    by_cases hz : (absQM31 t).im=0
    · refine ⟨.Err .ParameterInCm31Subfield,?_,?_,?_⟩
      · simp [aspis_core.circle.secure_ood_circle_point_from_parameter,hp,
          core.result.Result.Insts.CoreOpsTry.branch, cm_eq,hi.mpr hz]
      · simp [mapValue,pureMap,hd,hz]
      · intro p h; cases h
    · refine ⟨.Ok p,?_,?_,?_⟩
      · have hn : t.c1≠aspis_core.field.CM31.ZERO := fun he => hz (hi.mp he)
        simp [aspis_core.circle.secure_ood_circle_point_from_parameter,hp,
          core.result.Result.Insts.CoreOpsTry.branch,cm_eq,hn]
      · simp [mapValue,pureMap,hd,hz,hap]
      · intro q h; cases h; exact hcp

#print axioms cm_zero_iff
#print axioms cm_eq
#print axioms parameter_singular
#print axioms parameter_regular
#print axioms ood_model
end AspisRefine.CircleMap
