import extract7.Fresh
import extract8.Routing

noncomputable section
namespace V2Model.Extract8
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.B3Replay.Joint3Wired V2Model.Extract7
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V O : Type} {h n r k m Q u : ℕ}
    (g : Game d1 I V h n r k) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k)
    (valid : ∀ z a, g.accept z a → V2.Sound.IOP.Payment.validPublic a.pay)

local notation "G" => Hist.extended g send
local notation "R" => recovery G (batch G P valid)

def used (z : Sample h n r) (i : Fin k) :=
  (R).ok z.1 z.2 ∧ (G).accept (Redirect3.view G R z).1 (offered G R z i) ∧
    Live.fresh (plan G z.1).family (Redirect3.view G R z) (offered G R z i)

/-- A restriction of the event for analysis. No decision procedure for readiness is needed. -/
def accepted (z : Sample h n r) : Answers k := fun i =>
  if used g send P valid z i then onPacket g send P z i else none

def hit (z : Sample h n r) : Prop :=
  ∃ i, used g send P valid z i ∧ ∃ a, answers G R z i = some a ∧ ∃ j, keyPart a = z.1 j

theorem exactEvent (z : Sample h n r) :
    hit g send P valid z ↔ guessed z.1 (accepted g send P valid z) := by
  constructor
  · rintro ⟨i,hi,a,ha,hj⟩
    refine ⟨i,a,?_,hj⟩
    rw [accepted,ite_eq_left hi]
    exact ha
  · rintro ⟨i,a,ha,hj⟩
    unfold accepted at ha
    split at ha
    · exact ⟨i,by assumption,a,ha,hj⟩
    · contradiction

theorem bound [NeZero h] {c : Reader m h O} (path : Plan c)
    (guess : Ideal.Guess (PubView m h) O Tail k) (meter : Budget c (budget Q u n k) k)
    (sep : Local path guess (accepted g send P valid)) :
    mass (Live.simTapeJoint (Extract7.keys h) n r) (hit g send P valid) ≤
    keyCost (h+5*m) h k (budget Q u n k) 6 + loss h k := by
  refine (yes_pure_decide_le _ _ _ ?_).trans (charge _ _ (route path guess _ meter sep))
  exact fun z => (exactEvent g send P valid z).mp

/-- The two-offer ledger selector identifies precisely these keys. -/
theorem ledger (g : Game d1 I V h n r 2) (send : Submit g)
    (acc : g.accept = B3Replay.acceptsB3 2517)
    (menu : Menu g v2Geometry) (P : ReplayLog (I × Option V) V n r 2)
    (unused : SpendEntryB3) :
    freshHit g send acc menu P unused = hit g send P (validateOf g acc) := by
  funext z
  apply propext
  constructor
  · rintro ⟨ok,i,pass,fr,j,e⟩
    exact ⟨i,⟨ok,pass,fr⟩,_,freshInput g send acc menu P unused z i ok pass fr,j,
      (keyPart_joinInput _ _).trans e⟩
  · rintro ⟨i,⟨ok,pass,fr⟩,a,ha,j,e⟩
    have eq := freshInput g send acc menu P unused z i ok pass fr
    dsimp only at eq
    have same := Option.some.inj (ha.symm.trans eq)
    subst a
    exact ⟨ok,i,pass,fr,j,(keyPart_joinInput _ _).symm.trans e⟩

#print axioms exactEvent
#print axioms bound
#print axioms ledger
end V2Model.Extract8
