import AspisPinnedProductCells
/-! Reader projections used by the final product; no acceptance premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower

theorem product_read_circles (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (v : LiteralOpeningView.View) (h : LiteralOpeningView.read rs = some v) :
    LiteralChallengeRead.ordinaryAt rs 25 = some v.challenge25 ∧
    LiteralChallengeRead.ordinaryAt rs 26 = some v.challenge26 ∧
    v.circlePoints = (fun i => if i.val = 0 then
      R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf v.challenge25)
      else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf v.challenge26)) := by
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
      · cases hz0 : LiteralChallengeRead.ordinaryAt rs 25 <;> simp only [hz0,Option.bind_none,Option.bind_some] at h
        case none => contradiction
        case some z0 =>
          cases hz1 : LiteralChallengeRead.ordinaryAt rs 26 <;> simp only [hz1,Option.bind_none,Option.bind_some] at h
          case none => contradiction
          case some z1 =>
            cases Option.some.inj h
            exact ⟨hz0,hz1,rfl⟩

#print axioms product_read_circles
end AspisRefine.PinnedArithmetic
