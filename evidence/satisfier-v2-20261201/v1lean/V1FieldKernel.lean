import ComposeStaged32P

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Field
variable {F E A B Ch C : Type} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E]
  [Fintype A] [Fintype B] [Fintype C] {n m nq : Nat}
  (pivot : Fin n → Bool) (base : Subfield F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)

/-- Field expectation at a single public record. The challenge carrier and
its selected label are absent; only the issued public record is consumed. -/
def publicFieldExpect (g : Public F E Ch n m nq)
    (test : Option (URecord F nq × V F E n m nq) → ℚ) : ℚ :=
  if specPassT pivot base aSource bSource g bTyped then
    (∑ y ∈ supportT pivot base terminal g, test (some (y.1.val,y.2))) /
      (supportT pivot base terminal g).card
  else test none

local instance outputFiniteKernel : Fintype
    (SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold SpecAttemptPivot.Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance

/-- Eliminating a point-mass challenge label removes all dependence on its
carrier, even when the equation support is empty. No validity premise. -/
theorem field_expect_delta (issued : C → Public F E Ch n m nq) (c : C)
    (test : SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) → ℚ) :
    expect (publicLawT pivot base aSource bSource terminal bTyped issued
      (fun d => if d = c then 1 else 0)) test =
    publicFieldExpect pivot base aSource bSource terminal bTyped (issued c)
      (fun y => test (y.map (fun z => (c,z)))) := by
  unfold expect publicLawT publicFieldExpect
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hp : specPassT pivot base aSource bSource (issued c) bTyped
  · simp only [hp, ite_true]
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    simp [publishT]
  · simp [hp]

end Field
#print axioms field_expect_delta
end V1Close
