import ComposeChallenge40P

noncomputable section
open Classical
set_option pp.fullNames true
namespace V1Close
open PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open AspisV8R19.SourceDuplexStep

/-- A pure decoder test, not an alleged fixed-protocol execution. -/
def noRole : Code33 Unit := .done ()
def oneRole : Code33 Unit := .ask ((0, .arithmetic, 1), []) (fun _ => .done ())

theorem noRole_cover : indexCover33 noRole = {(.statement,0)} := by
  ext r
  simp only [indexCover33, Finset.mem_insert, Finset.mem_image, mem_roles33,
    noRole, roleSet33, Set.mem_empty_iff_false, false_and, exists_false,
    or_false, Finset.mem_singleton]

theorem absent_role_reads_zero : tcReader40 noRole (fun _ => 1) .arithmetic 1 = 0 := by
  have hn : ¬ ∃ r : TCIndex33 noRole, r.val.val = (.arithmetic,1) := by
    rintro ⟨r,hr⟩
    have hm : (Block33.arithmetic,1) ∈ indexCover33 noRole := hr ▸ r.val.property
    simpa only [noRole_cover, Finset.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and] using hm
  simp only [tcReader40, dite_eq_right hn]
  rfl

theorem present_role_reads_one : tcReader40 oneRole (fun _ => 1) .arithmetic 1 = 1 := by
  have hm : (.arithmetic,1) ∈ indexCover33 oneRole := by
    apply index_mem33 oneRole (0,.arithmetic,1)
    rw [mem_roles33]
    exact Or.inl rfl
  have ht : tcIndex33 (.arithmetic,1) := by trivial
  have he : ∃ r : TCIndex33 oneRole, r.val.val = (.arithmetic,1) :=
    ⟨⟨⟨(.arithmetic,1),hm⟩,ht⟩,rfl⟩
  simp only [tcReader40, dite_eq_left he]

#print axioms noRole_cover
#print axioms absent_role_reads_zero
#print axioms present_role_reads_one
end V1Close
