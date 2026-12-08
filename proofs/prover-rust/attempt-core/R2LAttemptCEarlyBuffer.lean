import R2LAttemptCEarlyRaw
import R2LAttemptCWeightRowsReadback
import R2LAttemptCGuardCoverageDecision

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

abbrev earlyZeroRaw : GuardRaw := Array.repeat 1024#usize
  (Array.repeat 112#usize aspis_core.field.M31.ZERO)

theorem early_zero_cell (r k : Nat) (hr : r<1024) (hk : k<112) :
    (earlyZeroRaw[r]!)[k]! = aspis_core.field.M31.ZERO := by
  simp only [earlyZeroRaw,Array.getElem!_Nat_eq,Array.repeat_val,
    show (1024#usize).val=1024 from rfl,show (112#usize).val=112 from rfl,
    List.getElem!_replicate,hr,hk,ite_true]

theorem early_zero_canonical :
    ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (earlyZeroRaw[r]!)[k]! := by
  intro r hr k hk
  rw [early_zero_cell r k hr hk]
  exact m31_zero_canon

/-- Exact whole early16 native result and full buffer readback. The only
external premises are platform width and canonical alpha. The named model
bridge still needs these decoded cell formulas identified with GuardModel's
issued claimPoints, extra functional and inactive-row balancing. -/
theorem early16_native_buffer_decision (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha) :
    ∃ (w : weights.Weights) (values : Nat → Nat → K) (raw : GuardRaw),
      weights.Weights.new .S2 alpha earlyEndpoints=ok (.Ok w) ∧
      aspis_core.state_only_prefix.r0.statement_points alpha=ok w.points ∧
      w.extra=Array.make 2#usize [alpha.val[8]!,alpha.val[9]!] ∧
      (∀ j kind : Usize,j.val<1024 → 1 ≤ kind.val → kind.val<5 →
        weights.Weights.raw w kind j=ok (values j.val kind.val) ∧ CanonQM31 (values j.val kind.val) ∧
          absQM31 (values j.val kind.val)=earlyRawFormula w kind.val j.val) ∧
      prover.guard_weight_columns earlyZeroRaw w 5#usize=ok raw ∧
      (∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!) ∧
      (∀ r,r<1024 → ∀ k,k<112 → (raw[r]!)[k]! = if k<16
        then weightLimb (values (PVSim.Guard.inverseRow r) (k/4+1)) (k%4)
        else aspis_core.field.M31.ZERO) ∧
      prover.trace_guard_early16 alpha=ok (decide (guardRawCoveredFrom raw 16#usize 0)) := by
  obtain ⟨w,values,hw,_,hp,he,rawValues⟩ := early_weight_values platform alpha ca
  obtain ⟨raw,build,canonical,post⟩ := weight_columns_readback platform w 5#usize values
    (by decide) (by decide)
    (by intro j hj k lower upper;exact ⟨(rawValues j k hj lower upper).1,(rawValues j k hj lower upper).2.1⟩)
    earlyZeroRaw early_zero_canonical
  refine ⟨w,values,raw,hw,hp,he,rawValues,build,canonical,?_,?_⟩
  · intro r hr k hk
    have readback := post r hr k hk
    change (raw[r]!)[k]! = (if k<16 then
      weightLimb (values (PVSim.Guard.inverseRow r) (k/4+1)) (k%4) else (earlyZeroRaw[r]!)[k]!) at readback
    simpa only [early_zero_cell r k hr hk] using readback
  · have hw' := hw
    have build' := build
    dsimp only [earlyEndpoints] at hw'
    dsimp only [earlyZeroRaw] at build'
    simp only [prover.trace_guard_early16,hw',bind_ok,build',
      guard_covered_rank_decision hAny hPair platform raw 16#usize (by decide) canonical]

#print axioms early_zero_cell
#print axioms early_zero_canonical
#print axioms early16_native_buffer_decision
end PTOP.R2L.C
end
