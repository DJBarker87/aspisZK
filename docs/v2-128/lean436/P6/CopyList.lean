import P6.CopyDegree

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

theorem cover {Y : Type} [Nonempty Y] {P : Y → Prop} {n : ℕ}
    (h : ∃ s : Finset Y, (∀ y, y ∈ s ↔ P y) ∧ s.card ≤ n) :
    ∃ f : Fin n → Y, ∀ y, P y → ∃ j, f j = y := by
  obtain ⟨s,eq,cap⟩ := h
  let e := s.equivFin
  refine ⟨fun j => if lt : j.val < s.card then (e.symm ⟨j,lt⟩).val else Classical.arbitrary _,?_⟩
  intro y hy
  let z : ↥s := ⟨y,(eq y).mpr hy⟩
  refine ⟨Fin.castLE cap (e z),?_⟩
  dsimp only [Fin.val_castLE]
  rw [dif_pos (e z).isLt,Equiv.symm_apply_apply]

variable (s : Statement) (D : Geometry M F G) (C : Codes D)
abbrev ListWord := Fin 27 → F[X]

include C in
theorem projected (t : Circle → Fin 27 → M) :
    ∃ f : Fin 469 → ListWord, ∀ T : Messages M F G, T.base = t →
      ∀ y, projectedList D T y → ∃ j, f j = y := by
  obtain ⟨l,eq,cap⟩ := caps Parameters.circle
    (by simp [Circle,Line₁,Line₂]) _ (D.b.injective.comp (distinctNodes D C))
    (fun i j => D.b (t i j))
  obtain ⟨f,h⟩ := cover (P := fun y => y ∈ l) ⟨l,fun _ => Iff.rfl,cap⟩
  refine ⟨f,fun T ht y hy => h y ?_⟩
  change y ∈ (↑l : Set _)
  rw [eq,matches_iff]
  rw [← ht]
  exact hy

def chooseTest (a : BaseTrace) : CopyTrial F :=
  if h : ∃ i, (links s a).broken i then test s a h.choose else test s a 0

def copies (t : Circle → Fin 27 → M) : Copies F := fun j =>
  let a := fun c => D.read ((projected D C t).choose j c)
  (chooseTest s a,chooseTest s a)

attribute [local irreducible] links test
theorem chosen (a : BaseTrace) (h : ∃ i, (links s a).broken i) :
    (links s a).Trial h.choose (chooseTest s a) := by
  have e : chooseTest s a = test s a h.choose := dif_pos h
  exact e ▸ trial s a h.choose

theorem captures (T : Messages M F G) (u : ListWord) (hu : projectedList D T u) :
    let L := links s (fun j => D.read (u j))
    (∃ i, L.broken i) → ∃ i, L.broken i ∧ ∃ j,
      let pair := copies s D C T.base j
      L.Trial i pair.1 ∧ L.Trial i pair.2 := by
  intro L h
  obtain ⟨j,hj⟩ := (projected D C T.base).choose_spec T rfl u hu
  refine ⟨h.choose,h.choose_spec,j,?_⟩
  simp only [copies,hj]
  exact ⟨chosen s _ h,chosen s _ h⟩

#print axioms chosen
#print axioms cover
#print axioms projected
#print axioms captures
end V2.Sound.IOP.Payment
