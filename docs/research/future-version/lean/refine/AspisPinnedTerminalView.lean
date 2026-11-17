import AspisPinnedTerminalArguments

/-! Transport the common opening reader's semantic challenges, without
assuming any terminal equation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRefine.Pinned

theorem semantic_read_challenges (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (offset : Nat) (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (sem : List (R0P.Mask.SemMsgZ AspisWideTower.WideExact × AspisWideTower.WideExact))
    (h : LiteralSemanticPrefix.read eK offset rs = some sem) (j : Nat) :
    (sem.map Prod.snd)[j]? = LiteralChallengeRead.ordinaryAt rs j := by
  induction rs generalizing offset sem j with
  | nil =>
    simp only [LiteralSemanticPrefix.read,Option.some.injEq] at h
    subst sem
    simp [LiteralChallengeRead.ordinaryAt]
  | cons item rest ih =>
    rcases item with ⟨message,challenge⟩
    by_cases hoff : offset < 25
    · cases hc : challenge.1 with
      | queries q => simp [LiteralSemanticPrefix.read,hoff,hc] at h
      | ordinary c =>
        cases hp : LiteralSemanticPrefix.parseMessage eK ⟨offset,hoff⟩ message with
        | none => simp [LiteralSemanticPrefix.read,hoff,hc,hp] at h
        | some parsed =>
          cases ht : LiteralSemanticPrefix.read eK (offset+1) rest with
          | none => simp [LiteralSemanticPrefix.read,hoff,hc,hp,ht] at h
          | some tail =>
            have he : (parsed,c)::tail = sem := by
              simpa [LiteralSemanticPrefix.read,hoff,hc,hp,ht] using h
            subst sem
            cases j with
            | zero => simp [LiteralChallengeRead.ordinaryAt,hc]
            | succ j => simpa [LiteralChallengeRead.ordinaryAt] using ih (offset+1) tail ht j
    · simp [LiteralSemanticPrefix.read,hoff] at h

theorem opening_read_challenges
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (v : LiteralOpeningView.View) (h : LiteralOpeningView.read rs = some v)
    (j : Nat) (hj : j < 25) :
    (v.semantic.map Prod.snd)[j]? = LiteralChallengeRead.ordinaryAt rs j := by
  unfold LiteralOpeningView.read at h
  split at h <;> try contradiction
  cases hc1 : LiteralTranscript.c1At rs <;> simp only [hc1,Option.bind_none,Option.bind_some] at h
  case none => contradiction
  case some c1 =>
    cases hc2 : LiteralTranscript.c2At rs <;> simp only [hc2,Option.bind_none,Option.bind_some] at h
    case none => contradiction
    case some c2 =>
      split at h
      · contradiction
      · rename_i sem hs
        cases hz0 : LiteralChallengeRead.ordinaryAt rs 25 <;> simp only [hz0,Option.bind_none,Option.bind_some] at h
        case none => contradiction
        case some z0 =>
          cases hz1 : LiteralChallengeRead.ordinaryAt rs 26 <;> simp only [hz1,Option.bind_none,Option.bind_some] at h
          case none => contradiction
          case some z1 =>
            simp only [Option.pure_def,Option.bind_some,Option.some.injEq] at h
            subst v
            have hr := semantic_read_challenges LiteralOpeningView.eK 0 (rs.take 25) sem hs j
            simpa only [LiteralChallengeRead.ordinaryAt,List.getElem?_take,ite_eq_left hj] using hr

#print axioms semantic_read_challenges
#print axioms opening_read_challenges
end AspisRefine.PinnedArithmetic
