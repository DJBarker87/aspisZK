import ProgramFiniteSelection
import ProgramFiniteBind
import V1UniformCoordinates

/-! A single finite uniform campaign oracle splits into selected coordinates
and independent complement coordinates. The selected carrier is fixed before
the table; it may depend on separately sampled rest, never on table answers. -/
noncomputable section
open Classical
open scoped BigOperators
set_option autoImplicit false
namespace ManySpend.FiniteTree
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
variable {Q A : Type}

abbrev Outside (D U : Finset Q) := {q : ↥D // q.val ∉ U}

def mergeTable (D U : Finset Q) (inside : ↥U → A) (outside : Outside D U → A)
    (q : ↥D) : A :=
  if h : q.val ∈ U then inside ⟨q.val,h⟩ else outside ⟨q,h⟩

def splitTable (D U : Finset Q) (sub : U ⊆ D) :
    _root_.Equiv (↥D → A) ((↥U → A) × (Outside D U → A)) where
  toFun h := (fun q => h ⟨q.val,sub q.property⟩,fun q => h q.val)
  invFun h := mergeTable D U h.1 h.2
  left_inv h := by
    funext q
    simp only [mergeTable]
    split <;> rfl
  right_inv h := by
    apply Prod.ext
    · funext q
      simp only [mergeTable,dif_pos q.property]
    · funext q
      simp only [mergeTable,dif_neg q.property]

/-- The fixed outside oracle is extended only by complement answers. Values
at U are irrelevant: the observer's selected table will override them. -/
def outsideTable (D U : Finset Q) (fixed : Q → A) (outside : Outside D U → A) (q : Q) : A :=
  if hd : q ∈ D then if hu : q ∈ U then fixed q else outside ⟨⟨q,hd⟩,hu⟩ else fixed q

theorem extend_merge (D U : Finset Q) (sub : U ⊆ D) (fixed : Q → A)
    (inside : ↥U → A) (outside : Outside D U → A) :
    extendTable D fixed (mergeTable D U inside outside) =
      extendTable U (outsideTable D U fixed outside) inside := by
  funext q
  by_cases hu : q ∈ U
  · simp only [extendTable,mergeTable,dif_pos hu,dif_pos (sub hu)]
  · by_cases hd : q ∈ D <;>
      simp only [extendTable,mergeTable,outsideTable,dif_neg hu,hd,ite_false,ite_true,
        dite_false,dite_true]

variable [Fintype A]

/-- Full joint split, retaining the outside answers in the test. Thus no
conditioning on the prefix is used, and no candidate-cardinality loss occurs. -/
theorem average_split (D U : Finset Q) (sub : U ⊆ D)
    (test : (↥D → A) → ℚ) :
    average test = average (fun outside : Outside D U → A =>
      average (fun inside : ↥U → A => test (mergeTable D U inside outside))) := by
  have h := average_equiv ((splitTable (A := A) D U sub).symm)
    test
  rw [average_prod] at h
  rw [← h]
  exact average_comm _

theorem average_extend_split (D U : Finset Q) (sub : U ⊆ D)
    (fixed : Q → A) (test : (Q → A) → ℚ) :
    average (fun table : ↥D → A => test (extendTable D fixed table)) =
      average (fun outside : Outside D U → A =>
        average (fun inside : ↥U → A => test (extendTable U (outsideTable D U fixed outside) inside))) := by
  rw [average_split D U sub]
  simp only [extend_merge D U sub]

end ManySpend.FiniteTree
end
#print axioms ManySpend.FiniteTree.extend_merge
#print axioms ManySpend.FiniteTree.average_extend_split
