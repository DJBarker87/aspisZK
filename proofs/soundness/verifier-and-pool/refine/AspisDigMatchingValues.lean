import AspisDigOpeningViewValues

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open AspisR1

theorem matching_read_scalars
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : Relation.ModelData) (h : LiteralMatchingData.read rs = some d) :
    LiteralChallengeRead.ordinaryAt rs 28 = some d.kappa ∧
    LiteralChallengeRead.ordinaryAt rs 29 = some d.alpha0 ∧
    LiteralChallengeRead.ordinaryAt rs 30 = some d.alpha1 := by
  unfold LiteralMatchingData.read at h
  cases hv : LiteralOpeningView.read rs with
  | none => simp [hv] at h
  | some v =>
    cases hs : LiteralOpeningStages.readSecond rs with
    | none => simp [hv,hs] at h
    | some staged =>
      cases hf : LiteralOpeningStages.readAt rs 31 (OpeningRecordCodec.decode .final) with
      | none => simp [hv,hs,hf] at h
      | some final =>
        cases hw : LiteralTranscript.vAt rs with
        | none => simp [hv,hs,hf,hw] at h
        | some w =>
          cases hg : LiteralChallengeRead.ordinaryAt rs 27 with
          | none => simp [hv,hs,hf,hw,hg] at h
          | some gamma =>
            cases hk : LiteralChallengeRead.ordinaryAt rs 28 with
            | none => simp [hv,hs,hf,hw,hg,hk] at h
            | some kappa =>
              cases ha0 : LiteralChallengeRead.ordinaryAt rs 29 with
              | none => simp [hv,hs,hf,hw,hg,hk,ha0] at h
              | some alpha0 =>
                cases ha1 : LiteralChallengeRead.ordinaryAt rs 30 with
                | none => simp [hv,hs,hf,hw,hg,hk,ha0,ha1] at h
                | some alpha1 =>
                  simp [hv,hs,hf,hw,hg,hk,ha0,ha1] at h
                  subst d
                  exact ⟨rfl,rfl,rfl⟩

#print axioms matching_read_scalars
end AspisRefine.Messages
end
