import extract6.Joint

noncomputable section
namespace V2Model.B3Replay
open V2.Sound.Geom V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange V2.Campaign
open V2Model.B3 V2Model.B3.Hist V2Model.B3Replay.Joint3Wired
open V2Model.FG V2Model.Redirect3 V2.Redirect2 V2.SimSound3 V2.ZK3 V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- A transfer record cannot fill the missing withdrawal record. -/
theorem missingWithdrawal :
    extractFromAirOpt 2517 ⟨tr,[Transfer.capture]⟩ (offers 1) = none := by
  unfold extractFromAirOpt
  split
  case isFalse => rfl
  unfold extractFromAir
  simp only [replayRows, List.find?_cons, withdrawalMiss, decide_false]
  rfl

/-- Preserve the transcript position and root. Change just one bit of the
constant coefficient of column zero. -/
def altered : Capture 2517 :=
  { Transfer.capture with columns :=
      Transfer.capture.columns.set! 0 ((Transfer.capture.columns[0]?.getD 0) ^^^ 1) }

set_option maxHeartbeats 800000 in
theorem alteredMiss : ¬ altered.matchesRoot tr (offers 0) := by
  intro h
  have hit := h.2.2.2 ⟨0,by decide⟩
  unfold C1.atQuery at hit
  rw [show (offers 0).proof = tProof from tProof_eq.symm, tOpeningsAt_0] at hit
  revert hit
  decide +kernel

theorem alteredRejected :
    extractFromAirOpt 2517 ⟨tr,[altered]⟩ (offers 0) = none := by
  unfold extractFromAirOpt
  split
  case isFalse => rfl
  unfold extractFromAir
  simp only [replayRows, List.find?_cons, alteredMiss, decide_false]
  rfl

theorem onlyHonest (i : Fin 2) (e : SpendEntryB3)
    (got : extractFromAirOpt 2517 chain (offers i) = some e) :
    e = proverEntry i ∧ Spend e.pub e.wit := by
  have eq := Option.some.inj (got.symm.trans (chainExtraction i).1)
  exact ⟨eq, eq.symm ▸ (chainExtraction i).2.1⟩

theorem differentViews {I V : Type} {h n r : ℕ}
    (g : Game d1 I V h n r 2) (send : Submit g)
    (menu : Menu g v2Geometry) (P : ReplayLog (I × Option V) V n r 2)
    (hacc : g.accept = acceptsB3 2517) (unused : SpendEntryB3) (x y : Keys h) (v w : View (I × Option V))
    (hv : Used g send menu P x v) (hw : Used g send menu P y w)
    (different : v.1 ≠ w.1) :
    v ≠ w ∧ (plan (Hist.extended g send) x).submit v = submitted g send x v ∧
      (plan (Hist.extended g send) y).submit w = submitted g send y w :=
  ⟨fun e => different (congrArg Prod.fst e),(atUsed g send hacc menu P unused x v hv).1,
    (atUsed g send hacc menu P unused y w hw).1⟩

#print axioms missingWithdrawal
#print axioms alteredRejected
#print axioms onlyHonest
#print axioms differentViews
end V2Model.B3Replay
