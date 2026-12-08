import R2LAttemptCEarlyBuffer
import R2LAttemptCExtraBridge
import R2LAttemptCGuardModelDecision

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Native limb order agrees with the model tower coordinates, on all words. -/
theorem weight_limb_decode (v : K) (k : Fin 4) :
    absM31 (weightLimb v k.val) = PTOP.GuardModel.limb (iota (absQM31 v)) k := by
  fin_cases k <;> rfl

/-- Decode the actual early16 raw buffer without retaining its chosen value
witness. This is the physical-row formula, prior to issued-record attachment. -/
theorem early_raw_decode (w : weights.Weights) (values : Nat → Nat → K)
    (raw : GuardRaw)
    (formulas : ∀ j kind : Usize,j.val<1024 → 1 ≤ kind.val → kind.val<5 →
      absQM31 (values j.val kind.val)=earlyRawFormula w kind.val j.val)
    (cells : ∀ r,r<1024 → ∀ k,k<16 → (raw[r]!)[k]! =
      weightLimb (values (PVSim.Guard.inverseRow r) (k/4+1)) (k%4))
    (r : Nat) (hr : r<1024) (k : Fin 16) :
    absM31 (raw[r]!)[k.val]! = PTOP.GuardModel.limb
      (iota (earlyRawFormula w (k.val/4+1) (PVSim.Guard.inverseRow r)))
      ⟨k.val%4,by omega⟩ := by
  rw [cells r hr k.val k.isLt,weight_limb_decode _ ⟨k.val%4,by omega⟩]
  have form := formulas
    (Usize.ofNatCore (PVSim.Guard.inverseRow r) (by have := inverseRow_bound r; scalar_tac))
    (Usize.ofNatCore (k.val/4+1) (by
      have small : k.val/4+1<5 := by omega
      scalar_tac))
    (by simpa only [Usize.ofNatCore_val_eq] using inverseRow_bound r)
    (by simp only [Usize.ofNatCore_val_eq];omega)
    (by simp only [Usize.ofNatCore_val_eq];omega)
  simp only [Usize.ofNatCore_val_eq] at form
  rw [form]

/-- Native balancing now exposes the exact model-tower limbs of each weight.
The only remaining model work concerns the weight functions and inactivity. -/
theorem early16_decoded_buffer (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha) :
    ∃ (w : weights.Weights) (raw : GuardRaw),
      weights.Weights.new .S2 alpha earlyEndpoints=ok (.Ok w) ∧
      aspis_core.state_only_prefix.r0.statement_points alpha=ok w.points ∧
      w.extra=Array.make 2#usize [alpha.val[8]!,alpha.val[9]!] ∧
      prover.guard_weight_columns earlyZeroRaw w 5#usize=ok raw ∧
      (∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!) ∧
      (∀ (r : Usize),r.val<1024 → ∀ k : Fin 16,
        guardPrivateVector raw 16#usize r k =
        let row := fun s => PTOP.GuardModel.limb
          (iota (earlyRawFormula w (k.val/4+1) (PVSim.Guard.inverseRow s)))
          ⟨k.val%4,by omega⟩
        if guardNativeInactive r then row r.val-row 1023 else row r.val) ∧
      prover.trace_guard_early16 alpha=ok (decide (guardRawCoveredFrom raw 16#usize 0)) := by
  obtain ⟨w,values,raw,hw,hp,he,formulas,build,canonical,cells,result⟩ :=
    early16_native_buffer_decision hAny hPair platform alpha ca
  have decode := early_raw_decode w values raw
    (fun j kind hj lower upper => (formulas j kind hj lower upper).2.2)
    (by intro r hr k hk;simpa only [hk,ite_true] using cells r hr k (by omega))
  refine ⟨w,raw,hw,hp,he,build,canonical,?_,result⟩
  intro r hr k
  dsimp only
  unfold guardPrivateVector
  rw [decode r.val hr k,decode 1023 (by decide) k]

#print axioms weight_limb_decode
#print axioms early_raw_decode
#print axioms early16_decoded_buffer
end PTOP.R2L.C
end
