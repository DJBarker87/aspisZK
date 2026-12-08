import R2LAttemptCEarlyWeights
import R2LAttemptCWeightExtra

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- The exact source formulas for the four early weight kinds. Statement-point
and extra-field attachment are supplied by the constructor, not postulated. -/
def earlyRawFormula (w : weights.Weights) (kind j : Nat) :=
  if kind=4 then
    if j<56 then absQM31 w.extra.val[j/28]!^(j%28) else 0
  else binaryEvaluationWeight 10 (nativeBinaryFactor absQM31 w.points.val[kind-1]!) (rowPerm j)

/-- All four early raw kinds, including the complete extra zero tail, are
produced by one actual returning constructor on canonical alpha. -/
theorem early_weights_all_raw (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha) :
    ∃ w : weights.Weights,
      weights.Weights.new .S2 alpha earlyEndpoints=ok (.Ok w) ∧
      w.variant=.S2 ∧
      aspis_core.state_only_prefix.r0.statement_points alpha=ok w.points ∧
      w.extra=Array.make 2#usize [alpha.val[8]!,alpha.val[9]!] ∧
      (∀ j kind : Usize,j.val<1024 → 1 ≤ kind.val → kind.val<5 →
        ∃ out,weights.Weights.raw w kind j=ok out ∧ CanonQM31 out ∧
          absQM31 out=earlyRawFormula w kind.val j.val) := by
  obtain ⟨w,points,hw,hpoints,hv,hp,he,semantic⟩ := early_weights_semantic platform alpha ca
  have ce : ∀ i,i<2 → CanonQM31 w.extra.val[i]! := by
    intro i hi
    rw [he]
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with h | h <;> subst i
    · change CanonQM31 alpha.val[8]!
      exact ca 8 (by decide)
    · change CanonQM31 alpha.val[9]!
      exact ca 9 (by decide)
  refine ⟨w,hw,hv,by rw [hp];exact hpoints,he,?_⟩
  intro j kind hj lower upper
  by_cases extra : kind.val=4
  · have same : kind=4#usize := UScalar.eq_of_val_eq extra
    obtain ⟨out,returned,co,decoded⟩ := weight_extra_raw w j ce
    refine ⟨out,by rw [same];exact returned,co,?_⟩
    simpa only [earlyRawFormula,extra,ite_true] using decoded
  · obtain ⟨out,returned,co,decoded⟩ := semantic kind j lower (by omega) hj
    refine ⟨out,returned,co,?_⟩
    simpa only [earlyRawFormula,extra,ite_false,hp] using decoded

/-- Choose one value table from the established native returns. This table
carries the concrete arithmetic law, not a desired rank or guard equation. -/
theorem early_weight_values (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha) :
    ∃ (w : weights.Weights) (values : Nat → Nat → K),
      weights.Weights.new .S2 alpha earlyEndpoints=ok (.Ok w) ∧
      w.variant=.S2 ∧
      aspis_core.state_only_prefix.r0.statement_points alpha=ok w.points ∧
      w.extra=Array.make 2#usize [alpha.val[8]!,alpha.val[9]!] ∧
      (∀ j kind : Usize,j.val<1024 → 1 ≤ kind.val → kind.val<5 →
        weights.Weights.raw w kind j=ok (values j.val kind.val) ∧ CanonQM31 (values j.val kind.val) ∧
          absQM31 (values j.val kind.val)=earlyRawFormula w kind.val j.val) := by
  obtain ⟨w,hw,hv,hp,he,raw⟩ := early_weights_all_raw platform alpha ca
  have cells (j k : Nat) (hj : j<1024) (lower : 1 ≤ k) (upper : k<5) :
      ∃ out,weights.Weights.raw w (Usize.ofNatCore k (by scalar_tac))
        (Usize.ofNatCore j (by scalar_tac))=ok out ∧ CanonQM31 out ∧
        absQM31 out=earlyRawFormula w k j := by
    obtain ⟨out,returned,canonical,decoded⟩ := raw
      (Usize.ofNatCore j (by scalar_tac)) (Usize.ofNatCore k (by scalar_tac)) hj lower upper
    refine ⟨out,returned,canonical,?_⟩
    rw [Usize.ofNatCore_val_eq,Usize.ofNatCore_val_eq] at decoded
    exact decoded
  let values : Nat → Nat → K := fun j k =>
    if h : j<1024 ∧ 1 ≤ k ∧ k<5 then Classical.choose (cells j k h.1 h.2.1 h.2.2)
    else aspis_core.field.QM31.ZERO
  refine ⟨w,values,hw,hv,hp,he,?_⟩
  intro j kind hj lower upper
  have valid : j.val<1024 ∧ 1 ≤ kind.val ∧ kind.val<5 := ⟨hj,lower,upper⟩
  have chosen := Classical.choose_spec (cells j.val kind.val hj lower upper)
  have samej : Usize.ofNatCore j.val (by scalar_tac)=j := UScalar.eq_of_val_eq (by simp only [Usize.ofNatCore_val_eq])
  have samek : Usize.ofNatCore kind.val (by scalar_tac)=kind := UScalar.eq_of_val_eq (by simp only [Usize.ofNatCore_val_eq])
  simpa only [values,dif_pos valid,samej,samek] using chosen

#print axioms early_weights_all_raw
#print axioms early_weight_values
end PTOP.R2L.C
end
