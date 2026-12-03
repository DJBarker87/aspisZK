import V1FieldNormalization
import V1PublicJoint

noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.PublicSampler
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.CallLawPivot PTOP.ComposeTerminal31P
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxHeartbeats 500000
attribute [local irreducible] Finset.univ

/-- A finite public support can be sampled without enumerating the raw output
type. The equation support is already proved nonempty by supportT_nonemptyW. -/
def fieldDraw {F E A B Ch : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E]
    [Fintype A] [Fintype B] {n m nq : Nat}
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (g : Public F E Ch n m nq) (y : ↥(supportT pivot base terminal g)) :
    Option (URecord F nq × V F E n m nq) :=
  if specPassT pivot base aSource bSource g bTyped then some (y.val.1.val,y.val.2) else none

theorem fieldDraw_law {F E A B Ch : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E]
    [Fintype A] [Fintype B] {n m nq : Nat}
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (g : Public F E Ch n m nq)
    (test : Option (URecord F nq × V F E n m nq) → ℚ) :
    average (fun y => test (fieldDraw pivot base aSource bSource terminal bTyped g y)) =
      publicFieldExpect pivot base aSource bSource terminal bTyped g test := by
  have hn := PTOP.ComposeSupportW.supportT_nonemptyW pivot base terminal (fun _ : Unit => g) ()
  letI : Nonempty ↥(supportT pivot base terminal g) := hn.to_subtype
  unfold fieldDraw publicFieldExpect
  by_cases hp : specPassT pivot base aSource bSource g bTyped
  · simp only [hp,ite_true,average,Fintype.card_coe]
    rw [Finset.sum_coe_sort (supportT pivot base terminal g) (fun y => test (some (y.1.val,y.2)))]
  · simp only [hp,ite_false,average_const]

/-- Collapse a failure coin only after sampling it; no balanced successful
fibres or assertion about the failure probability is needed. -/
theorem failure_choice {X Y : Type} [Fintype X] [Nonempty X]
    (draw : X → Option Y) (failed passed : ℚ) :
    average (fun x => if draw x = none then failed else passed) =
      push uniform draw none * failed + (1-push uniform draw none) * passed := by
  have point (x : X) : (if draw x = none then failed else passed) =
      indicator (draw x = none) * failed + (1-indicator (draw x = none)) * passed := by
    by_cases h : draw x = none <;> simp only [h,indicator,ite_true,ite_false] <;> ring
  simp_rw [point]
  rw [average_add,average_mul_right,average_mul_right,average_sub31,average_const]
  simp only [push,mass_uniform_average,indicator]

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.fieldDraw_law
#print axioms ManySpend.PublicSampler.failure_choice
