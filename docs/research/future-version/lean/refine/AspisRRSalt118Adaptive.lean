import AspisRRSalt117Window
import AspisRR221Domain

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt118
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.UniformStateFirstHit
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- A candidate string selected from the table before the next first read. -/
def WindowBad (choose : Bytes → Table Bytes State → Bytes) :
    Bytes → Table Bytes State → State → Prop :=
  fun address table answer => Round56.SuppliedLabel (choose address table) answer

def oneCoordinate : (Fin 1 → State) ≃ State where
  toFun f := f 0
  invFun x := fun _ => x
  left_inv f := by funext i; have : i = 0 := Subsingleton.elim _ _; subst i; rfl
  right_inv _ := rfl

/-- The candidate may depend on the entire past table and the next address. -/
theorem window_density (choose : Bytes → Table Bytes State → Bytes)
    (address : Bytes) (table : Table Bytes State) :
    mean (fun answer : State => indicator (WindowBad choose address table answer)) ≤
      (((choose address table).length - 31 : Nat) : ℚ) / (2 : ℚ)^256 := by
  have h := RoundSalt117.fixed_stored_windows 1 (choose address table)
  have eq : (fun labels : Fin 1 → State =>
      if ∃ i, Round56.SuppliedLabel (choose address table) (labels i) then (1:ℚ) else 0) =
      (fun labels => indicator (WindowBad choose address table (oneCoordinate labels))) := by
    funext labels
    by_cases hlabel : Round56.SuppliedLabel (choose address table) (labels 0) <;>
      simp [WindowBad, oneCoordinate, indicator, Fin.exists_fin_one, hlabel]
  rw [eq] at h
  have he := mean_equiv oneCoordinate (fun answer => indicator (WindowBad choose address table answer))
  change mean (fun labels => (fun answer => indicator (WindowBad choose address table answer)) (oneCoordinate labels)) = _ at he
  rw [he] at h
  simpa using h

/-- Adaptive first-read bound for any past-table candidate with a uniform window budget. -/
theorem adaptive_first_read_windows {O : Type} (Q W : Nat)
    (p : Program Bytes State O) (choose : Bytes → Table Bytes State → Bytes)
    (budget : ∀ H : Bytes → State, firstReads emptyTable (eval H p).1 ≤ Q)
    (width : ∀ a t, (choose a t).length - 31 ≤ W) :
    lazyMean p emptyTable (fun v => indicator (hitsBad (WindowBad choose) emptyTable v.1)) ≤
      (Q : ℚ) * W / (2 : ℚ)^256 := by
  have hn : FirstReadsBound p (emptyTable : Table Bytes State) Q := by
    apply firstReadsBound_of_traces
    exact budget
  have density (a : Bytes) (t : Table Bytes State) :
      mean (fun f : State => indicator (WindowBad choose a t f)) ≤
        (W : ℚ) / (2 : ℚ)^256 := by
    apply le_trans (window_density choose a t)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast width a t
  have h := FS.lemmaA p emptyTable Q (WindowBad choose) ((W : ℚ) / (2 : ℚ)^256)
    (by positivity) density hn
  calc
    _ ≤ (Q : ℚ) * ((W : ℚ) / (2 : ℚ)^256) := h
    _ = _ := by ring

#print axioms window_density
#print axioms adaptive_first_read_windows
end AspisRR.RoundSalt118
end
