import ProgramFiniteSupport

noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.FiniteTree
open HonestCall ManySpend.TraceFold PTOP.PrivacyGame.Chain
variable {Q A R : Type} [Fintype A]

/-- The failure candidate is explicit and also makes the index type nonempty.
Its data must be handled separately when applying a security theorem. -/
abbrev Candidate (p : Program Q A R) := Option ↥(outputs p)

def select (p : Program Q A R) : Option R → Candidate p
  | none => none
  | some r => if h : r ∈ outputs p then some ⟨r,h⟩ else none

def candidateValue (p : Program Q A R) : Candidate p → Option R
  | none => none
  | some r => some r.val

theorem select_eval (p : Program Q A R) (H : Q → A) :
    candidateValue p (select p (some (evalProgram H p))) = some (evalProgram H p) := by
  simp [select,candidateValue,eval_mem_outputs]

/-- Candidate selection keeps the entire output on every execution, including
budget failure. There is no projection of stores or journals in this lemma. -/
theorem select_cap (p : Program Q A R) (H : Q → A) (n : Nat) :
    candidateValue p (select p (evalProgram H (cap n p))) = evalProgram H (cap n p) := by
  rcases cap_output H n p with h | ⟨r,hr,h⟩
  · simp only [h,select,candidateValue]
  · simp [h,select,candidateValue,hr]

def extendTable (D : Finset Q) (outside : Q → A) (table : ↥D → A) (q : Q) : A :=
  if h : q ∈ D then table ⟨q,h⟩ else outside q

@[simp] theorem extendTable_inside (D : Finset Q) (outside : Q → A) (table : ↥D → A) (q : ↥D) :
    extendTable D outside table q.val = table q := by simp [extendTable,q.property]

theorem extendTable_outside (D : Finset Q) (outside : Q → A) (table : ↥D → A)
    (q : Q) (h : q ∉ D) : outside q = extendTable D outside table q := by
  simp [extendTable,h]

/-- Fixed-budget tree selection is a finite index even when the raw result
contains function-valued continuations and hence has no Fintype instance. -/
theorem select_tree (D : Finset Q) (outside : Q → A) (table : ↥D → A)
    (n : Nat) (p : Program Q A R) :
    candidateValue p (select p (real (cappedTree D outside n p) table)) =
      real (cappedTree D outside n p) table := by
  have core := compileOutside_run D outside (extendTable D outside table)
    (extendTable_outside D outside table) n (cap n p) (cap_bounded n p)
  have restricted : (fun q : ↥D => extendTable D outside table q.val) = table := by
    funext q; exact extendTable_inside D outside table q
  rw [restricted] at core
  change candidateValue p (select p (real (compileOutside D outside n (cap n p) (cap_bounded n p)) table)) =
    real (compileOutside D outside n (cap n p) (cap_bounded n p)) table
  rw [core]
  exact select_cap p _ n

end ManySpend.FiniteTree
end
#print axioms ManySpend.FiniteTree.select_eval
#print axioms ManySpend.FiniteTree.select_cap
#print axioms ManySpend.FiniteTree.select_tree
