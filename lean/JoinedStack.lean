import Triangular

/-! Authored model: sections of a certified image, with no ambient-rank claim.
All maps are frozen along one public passing history. Publicness/chronological
availability and source support membership remain attachment obligations. -/
noncomputable section
namespace PTOP.JoinedStack
open PTOP.EndCertified
variable {A Y H R : Type*} [AddCommGroup A] [AddCommGroup Y]
  [AddCommGroup H] [AddCommGroup R]

/-- Restricting the source by a condition on its output takes the same section
of its image. In particular this handles the row25 coordinates omitted by E. -/
theorem section_image (K : AddSubgroup A) (L : A →+ Y)
    (W S : AddSubgroup Y) (image : K.map L = W) :
    (K ⊓ S.comap L).map L = W ⊓ S := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨image ▸ (show L a ∈ K.map L from ⟨a, ha.1, rfl⟩), ha.2⟩
  · rintro ⟨hy, hs⟩
    rw [← image] at hy
    obtain ⟨a, ha, he⟩ := hy
    exact ⟨a, ⟨ha, by change L a ∈ S; rw [he]; exact hs⟩, he⟩

/-- Guard4's horizontal equality is W intersect ker O. Fix row25 by R,
then project/reorder into the actual later wire stack by P. -/
theorem after_row25 {T Q : Type*} [AddCommGroup T] [AddCommGroup Q]
    (E : A →+ Q) (L : A →+ Y) (O : Y →+ H) (R25 : Y →+ R)
    (P : Y →+ T) (W : AddSubgroup Y)
    (horizontal : E.ker.map L = W ⊓ O.ker) :
    (E.ker ⊓ (R25.comp L).ker).map (P.comp L) =
      ((W ⊓ O.ker) ⊓ R25.ker).map P := by
  have h := section_image E.ker L (W ⊓ O.ker) R25.ker horizontal
  have hk : R25.ker.comap L = (R25.comp L).ker := by ext a; rfl
  rw [hk] at h
  rw [← AddSubgroup.map_map, h]

/-- A supported affine fibre is precisely the coset of the certified image.
The public support centre still has to be associated with this attained centre. -/
theorem affine_image (K : AddSubgroup A) (L : A →+ Y)
    (W : AddSubgroup Y) (image : K.map L = W) (a0 : A) (c y : Y) :
    (∃ a, a - a0 ∈ K ∧ L a + c = y) ↔ y - (L a0 + c) ∈ W := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← image]
    refine ⟨a - a0, ha, ?_⟩
    rw [map_sub]
    abel
  · intro hy
    rw [← image] at hy
    obtain ⟨d, hd, he⟩ := hy
    refine ⟨a0 + d, by simpa using hd, ?_⟩
    rw [map_add, he]
    abel

section Successive
variable {n : ℕ} {D : Fin n → Type*} [∀ i, AddCommGroup (D i)]

/-- A later suffix is existentially free, not forced to zero. Thus this is
projection of the zero-prefix SECTION of W, not intersection with an axis. -/
def direction (W : AddSubgroup ((i : Fin n) → D i)) (j : Fin n) :
    AddSubgroup (D j) :=
  (W ⊓ prefixDirection (AddMonoidHom.id _) j.val).map (Pi.evalAddMonoidHom D j)

theorem successive_image (K : AddSubgroup A)
    (L : A →+ ((i : Fin n) → D i)) (W : AddSubgroup ((i : Fin n) → D i))
    (image : K.map L = W) (j : Fin n) :
    (K ⊓ prefixDirection L j.val).map ((Pi.evalAddMonoidHom D j).comp L) =
      direction W j := by
  have h := section_image K L W
    (prefixDirection (AddMonoidHom.id _) j.val) image
  have hk : (prefixDirection (AddMonoidHom.id _) j.val).comap L =
      prefixDirection L j.val := by ext a; rfl
  rw [hk] at h
  rw [← AddSubgroup.map_map, h]
  rfl

/-- Correct membership formula: some completion in W has zero earlier blocks.
No extra hidden datum is needed for directions; affine supports also need a
public nonempty fibre/centre and actual source completeness. -/
theorem mem_direction (W : AddSubgroup ((i : Fin n) → D i))
    (j : Fin n) (v : D j) :
    v ∈ direction W j ↔ ∃ w ∈ W, (∀ i, i.val < j.val → w i = 0) ∧ w j = v := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw.1, hw.2, he⟩
  · rintro ⟨w, hw, hz, he⟩
    exact ⟨w, ⟨hw, hz⟩, he⟩

/-- Coset support at an attained chronological prefix. Combine with the
source public-centre/completeness attachment to obtain Record.support. -/
theorem successive_support (K : AddSubgroup A)
    (L : A →+ ((i : Fin n) → D i)) (W : AddSubgroup ((i : Fin n) → D i))
    (image : K.map L = W) (j : Fin n) (a0 : A) (c v : D j) :
    (∃ a, a - a0 ∈ K ⊓ prefixDirection L j.val ∧ L a j + c = v) ↔
      v - (L a0 j + c) ∈ direction W j :=
  affine_image (K ⊓ prefixDirection L j.val)
    ((Pi.evalAddMonoidHom D j).comp L) (direction W j)
    (successive_image K L W image j) a0 c v

/-- The early onto product and the later public image are different interfaces.
KA0=top; KA after the early records is ker Eearly. Apply this with the public
row25 section from after_row25, not with the whole raw later block. -/
theorem joined_directions [Fintype A] [DecidableEq A] {m : ℕ} {C : Fin m → Type*}
    [∀ i, AddCommGroup (C i)]
    (Eearly : A →+ ((i : Fin m) → C i)) (onto : Function.Surjective Eearly)
    (Llate : A →+ ((i : Fin n) → D i)) (Wlate : AddSubgroup ((i : Fin n) → D i))
    (image : Eearly.ker.map Llate = Wlate) :
    (∀ j : Fin m, (prefixDirection Eearly j.val).map
      ((Pi.evalAddMonoidHom C j).comp Eearly) = ⊤) ∧
    (∀ j : Fin n, (Eearly.ker ⊓ prefixDirection Llate j.val).map
      ((Pi.evalAddMonoidHom D j).comp Llate) = direction Wlate j) := by
  constructor
  · intro j
    ext v
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨a, ha, he⟩ := fresh_onto Eearly onto j v
      exact ⟨a, ha, he⟩
  · exact fun j => successive_image Eearly.ker Llate Wlate image j
end Successive

#print axioms affine_image
#print axioms successive_support
#print axioms section_image
#print axioms after_row25
#print axioms successive_image
#print axioms mem_direction
#print axioms joined_directions
end PTOP.JoinedStack
