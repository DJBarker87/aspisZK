import AspisDigContextQueries
import AspisWeightsHweights

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open AspisR1

theorem semantic_read_challenge
    (offset : Nat) (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (out : List (R0P.Mask.SemMsgZ LiteralOpeningView.E × LiteralOpeningView.E))
    (h : LiteralSemanticPrefix.read LiteralOpeningView.eK offset rs = some out)
    (i : Nat) (c : LiteralOpeningView.E)
    (hc : LiteralChallengeRead.ordinaryAt rs i = some c) :
    (out.map Prod.snd).getD i 0 = c := by
  induction rs generalizing offset out i with
  | nil => simp [LiteralChallengeRead.ordinaryAt] at hc
  | cons mc rest ih =>
    rcases mc with ⟨m,v,s⟩
    unfold LiteralSemanticPrefix.read at h
    split at h
    · rename_i hoff
      cases v with
      | queries q => simp at h
      | ordinary x =>
        cases hm : LiteralSemanticPrefix.parseMessage LiteralOpeningView.eK ⟨offset,hoff⟩ m with
        | none => simp [hm] at h
        | some p =>
          cases ht : LiteralSemanticPrefix.read LiteralOpeningView.eK (offset+1) rest with
          | none => simp [hm,ht] at h
          | some tail =>
            simp [hm,ht] at h
            subst out
            cases i with
            | zero =>
              have he : x = c := by simpa [LiteralChallengeRead.ordinaryAt] using hc
              simpa [he]
            | succ i =>
              have hr : LiteralChallengeRead.ordinaryAt rest i = some c := by
                simpa [LiteralChallengeRead.ordinaryAt] using hc
              simpa using ih (offset+1) tail ht i hr
    · simp at h

/-- Successful strict view reading preserves its semantic challenges and its
row-specific circle construction; this is only a model-reader projection. -/
theorem opening_view_values
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (v : LiteralOpeningView.View) (h : LiteralOpeningView.read rs = some v) :
    LiteralSemanticPrefix.read LiteralOpeningView.eK 0 (rs.take 25) = some v.semantic ∧
    LiteralChallengeRead.ordinaryAt rs 25 = some v.challenge25 ∧
    LiteralChallengeRead.ordinaryAt rs 26 = some v.challenge26 ∧
    (∀ k, v.circlePoints k = if k.val = 0 then
      R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf v.challenge25)
      else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf v.challenge26)) := by
  unfold LiteralOpeningView.read at h
  split at h
  · cases hc1 : LiteralTranscript.c1At rs with
    | none => simp [hc1] at h
    | some c1 =>
      cases hc2 : LiteralTranscript.c2At rs with
      | none => simp [hc1,hc2] at h
      | some c2 =>
        simp only [hc1,hc2,Option.bind_some] at h
        split at h
        · cases h
        · rename_i sem hs
          cases hz0 : LiteralChallengeRead.ordinaryAt rs 25 with
          | none => simp [hz0] at h
          | some z0 =>
            cases hz1 : LiteralChallengeRead.ordinaryAt rs 26 with
            | none => simp [hz0,hz1] at h
            | some z1 =>
              simp [hz0,hz1] at h
              subst v
              refine ⟨hs,rfl,rfl,?_⟩
              intro k
              simp only [Fin.ext_iff,Fin.val_zero]
  · simp at h

#print axioms semantic_read_challenge
#print axioms opening_view_values
end AspisRefine.Messages
end
