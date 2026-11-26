import ComposeCheckZeroRowValue
import ComposeCheckZeroSparse

/-! An adversarial core for the ACTUAL model helper, independent of an emission.
This is not yet a complete sampled-tape CheckedCut45 counterexample. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open EarlyRows TypedSpecPivot ComposeArithmetic23P
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F : Type} [Field F]

def bumped : Columns F 10 :=
  replace_row 0 (TraceModelP.physicalRow 11) (fun l => if l = 0 then 1 else 0)

theorem bumped_openings :
    (fun l : Fin 16 => (bumped : Columns F 10) ⟨l.val, by omega⟩ (TraceModelP.physicalRow 11)) =
      (fun l : Fin 16 => if l = 0 then 1 else 0) := by
  funext l
  simp only [bumped, replace_row, ite_true, Fin.ext_iff, Fin.val_zero]

theorem bumped_typed (base : Subfield F) : (bumped : Columns F 10) ∈ typedColumns base := by
  intro l hl r
  change (if r = TraceModelP.physicalRow 11 then (if l = 0 then 1 else 0) else (0 : F)) ∈ base
  split_ifs <;> first | exact base.one_mem | exact base.zero_mem

theorem bumped_changes_helper (index : Nat) (variant : R0P.Variant) (chi : F) :
    TraceValidityP.helperR (bumped : Columns F 10) index variant 1 chi (TraceModelP.physicalRow 11) ≠
      TraceValidityP.helperR (0 : Columns F 10) index variant 1 chi (TraceModelP.physicalRow 11) := by
  rw [helperR_row11, helperR_row11, bumped_openings]
  have h := row11_values_different (F := F) index variant chi
  rw [row11_value, row11_value] at h
  exact h

theorem field_card_from_rep [Fintype F] (rep : _root_.Equiv PVSim.Causal.Q4 F) :
    8192 < Fintype.card F := by
  calc
    8192 < 2147483647^4 := by norm_num
    _ = Fintype.card PVSim.Causal.Q4 := by
      simp [PVSim.Causal.Q4, PVSim.Semantic.Q]
    _ = Fintype.card F := Fintype.card_congr rep

/-- One of the two explicitly described typed witnesses has a nonzero total
at a common non-pole challenge. No balance-failure premise is assumed. -/
theorem exists_typed_clear_unbalanced [Fintype F] (base : Subfield F)
    (rep : _root_.Equiv PVSim.Causal.Q4 F) (index : Nat) (variant : R0P.Variant) :
    ∃ pre : Columns F 10, pre ∈ typedColumns base ∧ ∃ chi : F,
      helperClear23 pre index variant 1 chi ∧
      (∑ r, TraceValidityP.helperR pre index variant 1 chi r) ≠ 0 := by
  obtain ⟨chi,h0,hb⟩ := helper_common_clear (0 : Columns F 10) (bumped : Columns F 10)
    index variant 1 (field_card_from_rep rep)
  have diff := bumped_changes_helper (F := F) index variant chi
  have nz := helper_one_total_nonzero (0 : Columns F 10) (TraceModelP.physicalRow 11)
    (fun l => if l = 0 then 1 else 0) index variant 1 chi diff
  rcases nz with nz | nz
  · exact ⟨0, (typedColumns base).zero_mem, chi, h0, nz⟩
  · exact ⟨bumped, bumped_typed base, chi, hb, nz⟩

/-- Counterexample to the proposed pure core "validCov forces helper balance".
The terminal is explicitly zero; the conclusion is about helperR, not a full
attempt receipt, a sampled tape, or an extracted program. -/
theorem validCov_not_helper_balance
    {E A B Ch C : Type*} [Field E] [AddCommGroup A] [AddCommGroup B] [Fintype F]
    {m nq : Nat} (pivot : Fin 10 → Bool) (base : Subfield F)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : C → SpecAttempt.Public F E Ch 10 m nq) (cov : Prop) (clear : C → Prop)
    (rep : _root_.Equiv PVSim.Causal.Q4 F) (index : Nat) (variant : R0P.Variant) :
    ¬ (∀ pre : Columns F 10, pre ∈ typedColumns base →
      ComposeFinalW.validCov pivot base aSource bSource (fun _ _ _ => 0)
        bTyped issued cov clear (fun _ => pre) →
      ∀ chi, helperClear23 pre index variant 1 chi →
        (∑ r, TraceValidityP.helperR pre index variant 1 chi r) = 0) := by
  intro h
  obtain ⟨pre,ht,chi,hc,hn⟩ := exists_typed_clear_unbalanced base rep index variant
  exact hn (h pre ht
    (validCov_zero_terminal pivot base aSource bSource bTyped issued cov clear (fun _ => pre)) chi hc)

#print axioms bumped_openings
#print axioms bumped_typed
#print axioms bumped_changes_helper
#print axioms field_card_from_rep
#print axioms exists_typed_clear_unbalanced
#print axioms validCov_not_helper_balance
end PTOP.ComposeCheckZero
end
