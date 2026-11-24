import AspisRRSalt16Comb
import AspisRRGhostTable

/-! Finite product resampling and arbitrary finite mixtures of background oracles. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt17
open AspisV8R19.OracleResampling
open AspisRR.GhostTable
open AspisRR.RoundSalt16
open AspisRR.RoundSalt11 AspisRR.RoundSalt2 AspisRR.Round191
open AspisV8PairedCommitment AspisR1
open AspisRR.Round196
open AspisRR.RoundSalt3 AspisRR.RoundSalt8
open AspisRR.RoundSalt15 AspisRR.RoundSalt13 AspisRR.RoundSalt14 AspisRR.RoundSalt6
open AspisRR.Round186 AspisRR.Round197 AspisRR.Round201 AspisRR.Round205 AspisRR.Round206
open AspisRR.RoundSalt9 AspisRR.RoundSalt4 AspisRR.RoundSalt12
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Uniform finite oracle coordinates decompose into the reserved answers and
independent background coordinates. The background's reserved entries are ignored. -/
theorem finite_oracle_product {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (reserved : Finset I) (f : (I → A) → ℚ) :
    mean f = mean (fun H : I → A => mean (fun v : reserved → A => f (splice reserved H v))) := by
  have h := mean_equiv (swap (A := A) reserved) (fun p => f p.1)
  simp only [swap, Equiv.coe_fn_mk] at h
  rw [mean_prod (fun (H : I → A) (_ : reserved → A) => f H),
      mean_prod (fun (H : I → A) (v : reserved → A) => f (splice reserved H v))] at h
  simpa only [mean_const] using h.symm

/-- Averaging any finite family of backgrounds preserves round 16's bound,
with seeds outside the background average. -/
theorem combined_finite_background {B : Type} [Fintype B] [Nonempty B]
    {n : Nat} (D : R3Data) (C : CampN n) (Hs : B → Bytes → State)
    (hτ : D.tag ≠ 16) (Qv : Fin n → Nat)
    (budget : ∀ (m : Fin n) (K : Bytes → State) (t : Fin (8 * n) → NZ),
      (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K C m.val).1.length ≤ Qv m) :
    mean (fun t : Fin (8 * n) → NZ => mean (fun b : B =>
      mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C (Hs b) t w))) ≤
      ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, (8 * (Qv m : ℚ)) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, nhCall (Qv m + 6291457) := by
  rw [mean_comm (fun (t : Fin (8 * n) → NZ) (b : B) =>
    mean (fun w : Fin n → Fin 24 → Om1 => TotR3 D C (Hs b) t w))]
  exact (FS.mean_mono (fun b => combined_touch_nodehit D C (Hs b) hτ Qv budget)).trans
    (le_of_eq (mean_const _))

#print axioms finite_oracle_product
#print axioms combined_finite_background
end AspisRR.RoundSalt17
end
