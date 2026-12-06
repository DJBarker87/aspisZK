import AspisDigStrictReaderComponents
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open AspisR1

theorem opening_view_exists
    (rs : LiteralAcceptanceTerminal.TranscriptRounds)
    (hlen : (rs.take 25).length = 25)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (hc1 : LiteralTranscript.c1At rs = some c1)
    (hc2 : LiteralTranscript.c2At rs = some c2)
    (semantic : List (R0P.Mask.SemMsgZ LiteralSemanticPrefix.E × LiteralSemanticPrefix.E))
    (hs : LiteralSemanticPrefix.read LiteralOpeningView.eK 0 (rs.take 25) = some semantic)
    (z0 z1 : LiteralChallengeRead.E)
    (hz0 : LiteralChallengeRead.ordinaryAt rs 25 = some z0)
    (hz1 : LiteralChallengeRead.ordinaryAt rs 26 = some z1) :
    ∃ v, LiteralOpeningView.read rs = some v := by
  cases he : LiteralOpeningView.read rs with
  | some v => exact ⟨v,rfl⟩
  | none =>
    simp only [LiteralOpeningView.read,dif_pos hlen,hc1,hc2,hz0,hz1] at he
    split at he
    · rename_i hsem
      rw [hs] at hsem
      contradiction
    · cases he

#print axioms opening_view_exists
end AspisRefine.Messages
end
