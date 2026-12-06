import EndRecord

/-! Generic correspondence tools only. No concrete Rust guard is instantiated.
The dictionary premises identify maps, coordinate changes and equation encodings;
they do not assume a specification guard. All sources may be viewed additively. -/
noncomputable section
namespace PTOP.GuardBridge
open PTOP.EndRecord PTOP.FoldCoset

variable {A B Z H D X Y Q R S : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup Z]
  [AddCommGroup H] [AddCommGroup D] [AddCommGroup X]
  [AddCommGroup Y] [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]

/-- A square chart with a right inverse covers any surjective projection of its
rows. `earlyDictionary` includes the change from nonconstant to free rows. -/
theorem chart_projection_onto (chart : D →+ D) (sectionMap : D →+ A)
    (rightInverse : D →+ D) (project : D →+ H) (E : A →+ H)
    (chartInverse : chart.comp rightInverse = AddMonoidHom.id D)
    (projectOnto : Function.Surjective project)
    (earlyDictionary : E.comp sectionMap = project.comp chart) :
    Function.Surjective E := by
  intro h
  obtain ⟨d, hd⟩ := projectOnto h
  refine ⟨sectionMap (rightInverse d), ?_⟩
  have he := DFunLike.congr_fun earlyDictionary (rightInverse d)
  have hi := DFunLike.congr_fun chartInverse d
  change chart (rightInverse d) = d at hi
  change E (sectionMap (rightInverse d)) = project (chart (rightInverse d)) at he
  rw [he, hi, hd]

/-- Equality of observation images suffices for the range-valued b-map.
`imageEquality` is an algebraic coverage premise, not a dictionary premise. -/
theorem observation_image_onto (U : Z →+ X) (source : B →+ Z)
    (imageEquality : (U.comp source).range = U.range) :
    Function.Surjective (U.rangeRestrict.comp source) := by
  rintro ⟨x, hx⟩
  have hx' : x ∈ (U.comp source).range := by rw [imageEquality]; exact hx
  obtain ⟨b, hb⟩ := hx'
  refine ⟨b, ?_⟩
  apply Subtype.ext
  exact hb

/-- Transport a design coverage equality along explicit source, early, slot and
equation encodings. The two equation dictionaries are map identities, including
the zero-u selector. Both directions allow redundant equation codomains. -/
theorem design_to_endGuard (sourceCoordinates : A ≃+ Z)
    (earlyCoordinates : H ≃+ D) (slotCoordinates : X →+ Y)
    (equationCoordinates : Q →+ R × S)
    (residualRecovery : R × S →+ Q)
    (E : A →+ H) (L : A →+ X) (VP : (H × X) →+ Q)
    (slotSectionInjective : Set.InjOn slotCoordinates {x | VP (0,x) = 0})
    (Ed : Z →+ D) (Ld : Z →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (earlyDictionary : Ed.comp sourceCoordinates.toAddMonoidHom =
      earlyCoordinates.toAddMonoidHom.comp E)
    (recordDictionary : Ld.comp sourceCoordinates.toAddMonoidHom = slotCoordinates.comp L)
    (equationDictionary : (Vd.prod O).comp slotCoordinates =
      equationCoordinates.comp (VP.comp (laterIn (H := H))))
    (residualDictionary : VP.comp (laterIn (H := H)) =
      residualRecovery.comp ((Vd.prod O).comp slotCoordinates))
    (designCoverage : Ed.ker.map Ld = Vd.ker ⊓ O.ker) : endGuard E L VP := by
  have early (a : A) : Ed (sourceCoordinates a) = earlyCoordinates (E a) :=
    DFunLike.congr_fun earlyDictionary a
  have record (a : A) : Ld (sourceCoordinates a) = slotCoordinates (L a) :=
    DFunLike.congr_fun recordDictionary a
  have equations (x : X) : (Vd (slotCoordinates x), O (slotCoordinates x)) =
      equationCoordinates (VP (0,x)) := DFunLike.congr_fun equationDictionary x
  have recover (x : X) (hy : slotCoordinates x ∈ Vd.ker ⊓ O.ker) :
      VP (0,x) = 0 := by
    have he := DFunLike.congr_fun residualDictionary x
    change VP (0,x) = residualRecovery
      (Vd (slotCoordinates x), O (slotCoordinates x)) at he
    rw [show Vd (slotCoordinates x) = 0 from hy.1,
      show O (slotCoordinates x) = 0 from hy.2] at he
    exact he.trans (map_zero residualRecovery)
  apply le_antisymm
  · rintro x ⟨a, ha, rfl⟩
    have hz : sourceCoordinates a ∈ Ed.ker := by
      change Ed (sourceCoordinates a) = 0
      rw [early, show E a = 0 from ha, map_zero]
    have hy : slotCoordinates (L a) ∈ Vd.ker ⊓ O.ker := by
      rw [← designCoverage, ← record]
      exact ⟨sourceCoordinates a, hz, rfl⟩
    exact recover (L a) hy
  · intro x hx
    have hv : VP (0,x) = 0 := hx
    have hy : slotCoordinates x ∈ Vd.ker ⊓ O.ker := by
      have he := equations x
      rw [hv, map_zero] at he
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    rw [← designCoverage] at hy
    obtain ⟨z, hz, hzx⟩ := hy
    let a := sourceCoordinates.symm z
    have hza : sourceCoordinates a = z := sourceCoordinates.apply_symm_apply z
    have hea : E a = 0 := by
      apply earlyCoordinates.injective
      rw [map_zero, ← early, hza]
      exact hz
    have hla : VP (0,L a) = 0 := by
      apply recover
      rw [← record, hza, hzx]
      have he := equations x
      rw [hv, map_zero] at he
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    refine ⟨a, hea, ?_⟩
    apply slotSectionInjective hla hv
    rw [← record, hza, hzx]

/-- A missing physical equation supplies a concrete obstruction to endGuard.
For example `physicalEquation` can select a non-base-field opening limb. -/
theorem missing_equation_obstruction (E : A →+ H) (L : A →+ X)
    (VP : (H × X) →+ Q) (physicalEquation : X →+ R)
    (physicalDictionary : physicalEquation.comp L = 0)
    (x : X) (publicZero : VP (0,x) = 0) (physicalNonzero : physicalEquation x ≠ 0) :
    ¬ endGuard E L VP := by
  intro guard
  have hx : x ∈ VP.ker.comap (laterIn (H := H)) := publicZero
  rw [← guard] at hx
  obtain ⟨a, _, ha⟩ := hx
  apply physicalNonzero
  rw [← ha]
  exact DFunLike.congr_fun physicalDictionary a

#print axioms chart_projection_onto
#print axioms observation_image_onto
#print axioms design_to_endGuard
#print axioms missing_equation_obstruction
end PTOP.GuardBridge
