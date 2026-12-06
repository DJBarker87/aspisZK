import AspisDigPreparedAlignment

/-! Strict reader projections used by the relation-input join. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open AspisR1

theorem matching_relation_payloads
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : Relation.ModelData) (h : LiteralMatchingData.read rs = some d) :
    ∃ (v : LiteralOpeningView.View) (p : SelectedOpeningData.Payloads),
      LiteralOpeningView.read rs = some v ∧
      LiteralOpeningStages.readAt rs 25 (CircleRecordCodec.decode 0) = some p.row25 ∧
      LiteralOpeningStages.readAt rs 26 (CircleRecordCodec.decode 1) = some p.row26 ∧
      LiteralOpeningStages.readAt rs 27 (OpeningRecordCodec.decode .gamma) = some p.row27 ∧
      LiteralOpeningStages.readAt rs 28 (OpeningRecordCodec.decode .kappa) = some p.row28 ∧
      LiteralOpeningStages.readAt rs 29 (OpeningRecordCodec.decode .first) = some p.row29 ∧
      LiteralOpeningStages.readAt rs 30 (OpeningRecordCodec.decode .second) = some p.row30 ∧
      LiteralChallengeRead.ordinaryAt rs 27 = some d.gamma ∧
      d.Y = SelectedOpeningClaims.Y p.row25 p.row26 p.row27 ∧
      d.c0 = p.row28 ∧ d.p0 = OpeningPolynomialView.polynomial p.row29 ∧
      d.p1 = OpeningPolynomialView.polynomial p.row30.2 := by
  unfold LiteralMatchingData.read at h
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r31,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨word,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gamma,hg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨kappa,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a0,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a1,_,h⟩ := Option.bind_eq_some_iff.mp h
  have hd := Option.some.inj h
  subst d
  unfold LiteralOpeningStages.readSecond at hs
  obtain ⟨s1,h1,hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨r30,hr30,hs⟩ := Option.bind_eq_some_iff.mp hs
  cases hs
  unfold LiteralOpeningStages.readFirst at h1
  obtain ⟨sk,hk,h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨r29,hr29,h1⟩ := Option.bind_eq_some_iff.mp h1
  cases h1
  unfold LiteralOpeningStages.readKappa at hk
  obtain ⟨sg,hgg,hk⟩ := Option.bind_eq_some_iff.mp hk
  obtain ⟨r28,hr28,hk⟩ := Option.bind_eq_some_iff.mp hk
  cases hk
  unfold LiteralOpeningStages.readGamma at hgg
  obtain ⟨r25,hr25,hgg⟩ := Option.bind_eq_some_iff.mp hgg
  obtain ⟨r26,hr26,hgg⟩ := Option.bind_eq_some_iff.mp hgg
  obtain ⟨r27,hr27,hgg⟩ := Option.bind_eq_some_iff.mp hgg
  cases hgg
  exact ⟨v,⟨r25,r26,r27,r28,r29,r30,r31⟩,hv,hr25,hr26,hr27,hr28,hr29,hr30,hg,rfl,rfl,rfl,rfl⟩

#print axioms matching_relation_payloads
end AspisRefine.Messages
end
