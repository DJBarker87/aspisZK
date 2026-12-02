import EndLinkPivot

/-! S5 containment from the existing typed honest-completeness theorem and
forward coordinate identities. No reverse residual-recovery identity is used.
This still requires source typing, linear wire shape and public geometry. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace PTOP.GuardSufficiencyHonestContainment
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot
open PTOP.TypedGuardBridgePivot
variable {A Z H D X Y Q R S : Type*}
  [AddCommGroup A] [AddCommGroup Z] [AddCommGroup H] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Q]
  [AddCommGroup R] [AddCommGroup S]

/-- Pure transport core: honest completeness gives containment, not coverage.
Forward source/record/equation identities suffice; no kernel-rank assumption. -/
theorem design_containment_of_honest
    (sourceCoordinates : A ≃+ Z) (earlyCoordinates : H ≃+ D)
    (slotCoordinates : X →+ Y) (equationCoordinates : Q →+ R × S)
    (early : A →+ H) (record : A →+ X) (VP : H × X →+ Q)
    (Ed : Z →+ D) (Ld : Z →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (AddedEarlyDictionary : Ed.comp sourceCoordinates.toAddMonoidHom =
      earlyCoordinates.toAddMonoidHom.comp early)
    (AddedRecordDictionary : Ld.comp sourceCoordinates.toAddMonoidHom =
      slotCoordinates.comp record)
    (AddedEquationDictionary : (Vd.prod O).comp slotCoordinates =
      equationCoordinates.comp (VP.comp (laterIn (H:=H))))
    (AddedHonestCompleteness : ∀ a, early a = 0 → VP (0,record a) = 0) :
    Ed.ker.map Ld ≤ Vd.ker ⊓ O.ker := by
  rintro y ⟨z,hz,rfl⟩
  let a := sourceCoordinates.symm z
  have hza : sourceCoordinates a = z := sourceCoordinates.apply_symm_apply z
  have he : Ed (sourceCoordinates a) = earlyCoordinates (early a) :=
    DFunLike.congr_fun AddedEarlyDictionary a
  have ha : early a = 0 := by
    apply earlyCoordinates.injective
    rw [map_zero,← he,hza]
    exact hz
  have hr : Ld z = slotCoordinates (record a) := by
    have h := DFunLike.congr_fun AddedRecordDictionary a
    change Ld (sourceCoordinates a) = slotCoordinates (record a) at h
    rwa [hza] at h
  have hq := DFunLike.congr_fun AddedEquationDictionary (record a)
  change (Vd (slotCoordinates (record a)),O (slotCoordinates (record a))) =
    equationCoordinates (VP (0,record a)) at hq
  rw [AddedHonestCompleteness a ha,map_zero] at hq
  rw [hr]
  exact ⟨congrArg Prod.fst hq,congrArg Prod.snd hq⟩

/-- Pure residual-carrier instance preflight before the typed transport. -/
theorem typed_residual_zero {F E : Type*} [Field F] [Field E]
    (base : Subfield F) (n nq : ℕ) :
    ∃ x : TypedResidual base E n nq, x = 0 := ⟨0,rfl⟩

/-- Typed pivot specialization removes the added honest-containment premise
under the existing source/shape/geometry and forward dictionary obligations.
No terminal validity, boundary witness or new reverse recovery is introduced. -/
theorem typed_design_honest_containment
    {F E Ch : Type*} [Field F] [Field E] {n m nq : ℕ}
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (c : SpecAttempt.Public F E Ch n m nq)
    (sourceCoordinates : A ≃+ Z) (earlyCoordinates : Chart F n ≃+ D)
    (slotCoordinates : Full F E n m nq →+ Y)
    (equationCoordinates : TypedResidual base E n nq →+ R × S)
    (Ed : Z →+ D) (Ld : Z →+ Y) (Vd : Y →+ R) (O : Y →+ S)
    (AddedEarlyDictionary : Ed.comp sourceCoordinates.toAddMonoidHom =
      earlyCoordinates.toAddMonoidHom.comp (sE pivot aSource c))
    (AddedRecordDictionary : Ld.comp sourceCoordinates.toAddMonoidHom =
      slotCoordinates.comp (sL pivot aSource c))
    (AddedEquationDictionary : (Vd.prod O).comp slotCoordinates =
      equationCoordinates.comp ((VPT pivot base c).comp (laterIn (H:=Chart F n))))
    (AddedSourceTyping : ∀ a, aColumns (aSource a) ∈ typedColumns base)
    (AddedLinearSourceShape : EndLinkPivot.linearSourceShape pivot c aSource)
    (AddedHomogeneousGeometry : EndLinkPivot.homogeneousGeometry pivot c)
    (AddedGeometryBase : geoBase base c) :
    Ed.ker.map Ld ≤ Vd.ker ⊓ O.ker := by
  exact design_containment_of_honest sourceCoordinates earlyCoordinates slotCoordinates
    equationCoordinates (sE pivot aSource c) (sL pivot aSource c) (VPT pivot base c)
    Ed Ld Vd O AddedEarlyDictionary AddedRecordDictionary AddedEquationDictionary
    (EndLinkPivot.typed_homogeneous_complete_direct pivot c base aSource
      AddedSourceTyping AddedLinearSourceShape AddedHomogeneousGeometry AddedGeometryBase)

#print axioms design_containment_of_honest
#print axioms typed_residual_zero
#print axioms typed_design_honest_containment
end PTOP.GuardSufficiencyHonestContainment
