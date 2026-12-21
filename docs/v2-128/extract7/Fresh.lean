import extract7.Adaptive

noncomputable section
namespace V2Model.Extract7
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.B3Replay.Joint3Wired
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision

variable {I V O : Type} {h n r m Q u : ℕ}
    (g : Game d1 I V h n r 2) (send : Submit g)
    (acc : g.accept = B3Replay.acceptsB3 2517)
    (menu : Menu g v2Geometry) (P : ReplayLog (I × Option V) V n r 2)
    (unused : SpendEntryB3)

local notation "G" => Hist.extended g send
local notation "R" => recovery G (batch G P (validateOf g acc))
local notation "E" => replayEntries g send acc menu P unused

theorem freshInput (z : Sample h n r) (i : Fin 2) (ok : (R).ok z.1 z.2)
    (pass : (G).accept (Redirect3.view G R z).1 (offered G R z i))
    (fr : Live.fresh (plan G z.1).family (Redirect3.view G R z) (offered G R z i)) :
    let e := (E).extractB3 z i
    answers G R z i = some (joinInput e.wit.sk e.wit.salt) := by
  intro e
  obtain ⟨hv,y,hit,air,eq,_⟩ := evaluated g send acc menu P unused z i ok pass
  rw [freshRows g send acc menu P z i fr] at hit
  change ((Pin3.runBatch (P.trace (plan G z.1) z.2) ((plan G z.1).submit (Redirect3.view G R z))).val i).map V2.Redirect.opening =
    some (joinInput (replayEntry g send acc menu P unused z i).wit.sk
      (replayEntry g send acc menu P unused z i).wit.salt)
  rw [hit,Option.map_some,openedWords air,eq]
  rfl

def freshHit (z : Sample h n r) : Prop :=
  (R).ok z.1 z.2 ∧ ∃ i, (G).accept (Redirect3.view G R z).1 (offered G R z i) ∧
    Live.fresh (plan G z.1).family (Redirect3.view G R z) (offered G R z i) ∧
    ∃ j, ((E).extractB3 z i).wit.sk = z.1 j

theorem freshBound [NeZero h] {c : Reader m h O} (path : Plan c)
    (guess : Ideal.Guess (PubView m h) O Tail 2) (meter : Budget c (budget Q u n 2) 2) :
    mass (Live.simTapeJoint (keys h) n r) (freshHit g send acc menu P unused) ≤
    keyCost (h+5*m) h 2 (budget Q u n 2) 6 + gap h 2 (Extract7.width g send P path guess) := by
  refine (yes_pure_decide_le _ _ _ ?_).trans
    (Extract7.owner g send P (validateOf g acc) path guess meter)
  rintro z ⟨ok,i,pass,fr,j,hit⟩
  exact ⟨i,_,freshInput g send acc menu P unused z i ok pass fr,j,
    (keyPart_joinInput _ _).trans hit⟩

private theorem oneBad {A : Type} [Fintype A] (a : A) (f : A → Prop)
    (e : ∀ x, f x ↔ x = a) : (V2.Sound.event f).card = 1 := by
  have h : V2.Sound.event f = {a} := by
    ext x
    simp [V2.Sound.event,e]
  rw [h,Finset.card_singleton]

theorem abort :
    D1Route.sentinelAbortMass (keys 1) GoodKey = 1 / (V2.Sound.p : ℝ)^10 := by
  let bad := fun x : Keys 1 => ¬ GoodKey x
  have e : (V2.Sound.event bad).card = 1 := by
    apply oneBad (A := Keys 1) (fun _ => zeroDigest24)
    intro x
    unfold bad GoodKey
    push Not
    constructor
    · rintro ⟨j,hj⟩
      funext i
      rw [Subsingleton.elim i j,hj]
    · rintro rfl
      exact ⟨0,rfl⟩
  have law := (yes_map_bool_eq_chance bad).trans (prob_eq_chance bad).symm
  rw [V2.Sound.prob,e] at law
  have card : Fintype.card (Keys 1) = V2.Sound.p^10 := by
    change Fintype.card (Fin 1 → Fin 10 → V2.Sound.M) = _
    simp
  rw [card] at law
  push_cast at law
  exact law

#print axioms freshInput
#print axioms freshBound
#print axioms abort
end V2Model.Extract7
