import TranscriptAndOodRefine

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.ProverRefine2 V2.ProverRefine3
open aspis_core.field.quintic
open scoped V2.Sound.Concrete
noncomputable section

theorem optionTry_ok : OptionTrySpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro T x
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or_some,
      bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  · intro T
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.ok_or_none,
      bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  · intro T
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.option.Option.ok_or_none, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem drop_ok : CoreMemDropSpec := fun _ => rfl

private theorem twoF : (2 : F) ≠ 0 := by
  have h2 : (2 : M) ≠ 0 := by decide
  intro h
  rw [← map_ofNat (algebraMap M F) 2] at h
  exact h2 ((algebraMap M F).injective (h.trans (map_zero _).symm))

/-- The inverse projection is defined off the pole. -/
theorem stereo_of_circle (x y : F) (hc : x ^ 2 + y ^ 2 = 1) (hp : x ≠ -1) :
    let t := y / (1 + x)
    (x, y) = ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)) := by
  have hx : 1 + x ≠ 0 := by rw [add_comm]; exact fun h => hp (eq_neg_of_add_eq_zero_left h)
  have hd : 1 + (y / (1 + x)) ^ 2 ≠ 0 := by rw [add_comm]; exact f_sq_add_one_ne_zero _
  dsimp only
  apply Prod.ext <;> dsimp only <;> apply (eq_div_iff hd).2
  · field_simp
    linear_combination (x + 1) * hc
  · field_simp
    linear_combination y * hc

/-- The sampler already supplies the forward equations with its own parameter. -/
theorem sampled_circle {a : F} {z : QuinticCirclePoint} (h : OnCircleF a z) :
    absF z.x ^ 2 + absF z.y ^ 2 = 1 ∧ absF z.x ≠ -1 := by
  rw [h.2.2.1, h.2.2.2]
  have hd := f_sq_add_one_ne_zero a
  constructor
  · field_simp
    ring
  · intro e
    have he := (div_eq_iff hd).mp e
    apply twoF
    linear_combination he

def inverseParam (z : QuinticCirclePoint) := absF z.y / (1 + absF z.x)

theorem sampled_triple {a b c : F} {u v w : QuinticCirclePoint}
    (hu : OnCircleF a u) (hv : OnCircleF b v) (hw : OnCircleF c w) :
    ∃ ts : Fin 3 → F,
      (absF u.x, absF u.y) = ((1 - ts 0 ^ 2) / (1 + ts 0 ^ 2), 2 * ts 0 / (1 + ts 0 ^ 2)) ∧
      (absF v.x, absF v.y) = ((1 - ts 1 ^ 2) / (1 + ts 1 ^ 2), 2 * ts 1 / (1 + ts 1 ^ 2)) ∧
      (absF w.x, absF w.y) = ((1 - ts 2 ^ 2) / (1 + ts 2 ^ 2), 2 * ts 2 / (1 + ts 2 ^ 2)) :=
  ⟨![inverseParam u, inverseParam v, inverseParam w],
   stereo_of_circle _ _ (sampled_circle hu).1 (sampled_circle hu).2,
   stereo_of_circle _ _ (sampled_circle hv).1 (sampled_circle hv).2,
   stereo_of_circle _ _ (sampled_circle hw).1 (sampled_circle hw).2⟩

#print axioms optionTry_ok
#print axioms drop_ok
#print axioms stereo_of_circle
#print axioms sampled_circle
#print axioms sampled_triple
end
end V2.ProverRefine4
