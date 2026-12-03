import ProgramFuel

/-! Finite answer branching gives finite output and address supports without
executing any concrete program. Output types may contain functions, full stores,
or journals; no Fintype instance for those unrestricted types is assumed. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.FiniteTree
open HonestCall ManySpend.TraceFold PTOP.PrivacyGame.Chain
variable {Q A R : Type} [Fintype A]

def outputs : Program Q A R → Finset R
  | .done r => {r}
  | .ask _ next => Finset.univ.biUnion (fun a => outputs (next a))

def addresses : Program Q A R → Finset Q
  | .done _ => ∅
  | .ask q next => insert q (Finset.univ.biUnion (fun a => addresses (next a)))

theorem eval_mem_outputs (H : Q → A) (p : Program Q A R) :
    evalProgram H p ∈ outputs p := by
  induction p with
  | done r => exact Finset.mem_singleton_self r
  | ask q next ih =>
    exact Finset.mem_biUnion.mpr ⟨H q, Finset.mem_univ _, ih (H q)⟩

theorem supported_addresses (p : Program Q A R) : Supported (addresses p) p := by
  have mono : ∀ (p : Program Q A R) (D E : Finset Q), D ⊆ E → Supported D p → Supported E p := by
    intro p
    induction p with
    | done r => intros; trivial
    | ask q next ih =>
      intro D E h s
      exact ⟨h s.1,fun a => ih a D E h (s.2 a)⟩
  induction p with
  | done r => trivial
  | ask q next ih =>
    refine ⟨Finset.mem_insert_self _ _,fun a => mono _ _ _ ?_ (ih a)⟩
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hx⟩)

/-- Exact finite output image for the capped observer. Budget failure remains
an explicit candidate; it is never identified with a completed campaign. -/
theorem cap_output (H : Q → A) (n : Nat) (p : Program Q A R) :
    evalProgram H (cap n p) = none ∨
      ∃ r ∈ outputs p, evalProgram H (cap n p) = some r := by
  by_cases h : queries H p ≤ n
  · exact Or.inr ⟨evalProgram H p,eval_mem_outputs H p,cap_exact H n p h⟩
  · exact Or.inl (cap_over H n p (by omega))

/-- A finite address family selected by a complete result covers the actual
selected family. The union is purely a carrier, with no probability factor. -/
def outputUnion (p : Program Q A R) (family : R → Finset Q) : Finset Q :=
  (outputs p).biUnion family

theorem selected_subset (H : Q → A) (p : Program Q A R) (family : R → Finset Q) :
    family (evalProgram H p) ⊆ outputUnion p family := by
  intro q hq
  exact Finset.mem_biUnion.mpr ⟨evalProgram H p,eval_mem_outputs H p,hq⟩

end ManySpend.FiniteTree
end
#print axioms ManySpend.FiniteTree.eval_mem_outputs
#print axioms ManySpend.FiniteTree.supported_addresses
#print axioms ManySpend.FiniteTree.cap_output
#print axioms ManySpend.FiniteTree.selected_subset
