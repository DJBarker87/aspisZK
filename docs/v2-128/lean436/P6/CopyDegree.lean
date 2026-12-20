import P6.Payment

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

set_option maxRecDepth 2048 in
theorem widths (i : Link) :
    (edge i).src.width ≤ 24 ∧ (edge i).dst.width ≤ 24 := by
  have all : ∀ e ∈ edges, e.src.width ≤ 24 ∧ e.dst.width ≤ 24 := by decide
  exact all _ (List.getElem_mem _)

variable (s : Statement) (a : BaseTrace)
attribute [local irreducible] edge pattern
theorem compareBound (i : Link) : ((links s a).compare i).natDegree ≤ 3192 := by
  unfold Links.compare
  apply (natDegree_prod_le _ _).trans
  apply (sum_le_sum (g := fun _ => 24) ?_).trans
  · have h := card_le_univ (links s a).enabled
    rw [Fintype.card_fin] at h
    rw [sum_const,smul_eq_mul]
    omega
  intro j _
  exact natDegree_sub_le _ _ |>.trans (max_le
    ((link_degree i a (edge i).src).trans (widths i).1) ((link_degree j a (edge j).dst).trans (widths j).2))

theorem rootsBound (v : Finset F) : (Links.roots v).natDegree ≤ v.card := by
  unfold Links.roots
  apply (natDegree_prod_le _ _).trans
  simp

variable (L : Links F) (x : F)

theorem valuesBound (v : Link → F[X]) : (L.values x v).card ≤ 133 :=
  card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem residuesBound (v : Link → F[X]) : (L.residues x v).natDegree ≤ 132 := by
  apply natDegree_sum_le_of_forall_le
  intro y hy
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (rootsBound _).trans
  rw [card_erase_of_mem hy]
  have := valuesBound L x v
  omega

theorem numeratorBound : (L.guard x * L.numerator x).natDegree ≤ 532 := by
  have g : (L.guard x).natDegree ≤ 267 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    refine Nat.add_le_add_left (m := 266) ?_ 1
    apply (natDegree_prod_le _ _).trans
    apply (sum_le_sum (g := fun _ => 2) ?_).trans
    · simp
    intro i _
    apply natDegree_mul_le.trans
    simp
  have h (u v : Link → F[X]) :
      (L.residues x u * Links.roots (L.values x v)).natDegree ≤ 265 :=
    natDegree_mul_le.trans (Nat.add_le_add (residuesBound L x u)
      ((rootsBound _).trans (valuesBound L x v)))
  exact natDegree_mul_le.trans (Nat.add_le_add g
    ((natDegree_sub_le _ _).trans (max_le (h _ _) (h _ _))))

def test (i : Link) : CopyTrial F :=
  (fun _ => ⟨_,compareBound s a i⟩,fun x _ => ⟨_,numeratorBound (links s a) x⟩)

attribute [local irreducible] links Links.guard Links.numerator Links.compare
theorem trial (i : Link) : (links s a).Trial i (test s a i) :=
  ⟨⟨0,rfl⟩,fun _ => ⟨0,rfl⟩⟩

#print axioms widths
#print axioms compareBound
#print axioms rootsBound
#print axioms valuesBound
#print axioms residuesBound
#print axioms numeratorBound
#print axioms trial
end V2.Sound.IOP.Payment
