import V1FieldKernel
import ComposeFinalWf

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- The public field expectation is normalized even when specPass fails. The
existing symbolic support witness discharges nonemptiness for every record. -/
theorem publicFieldExpect_const {F E A B Ch : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E]
    [Fintype A] [Fintype B] {n m nq : Nat}
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (g : Public F E Ch n m nq) (v : ℚ) :
    publicFieldExpect pivot base aSource bSource terminal bTyped g (fun _ => v) = v := by
  have hn := PTOP.ComposeSupportW.supportT_nonemptyW pivot base terminal (fun _ : Unit => g) ()
  have hc : ((supportT pivot base terminal g).card : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hn))
  unfold publicFieldExpect
  split
  · simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel_left₀ v hc
  · rfl

#print axioms publicFieldExpect_const
end V1Close
