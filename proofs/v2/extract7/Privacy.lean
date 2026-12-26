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

open V2.Cost V2.Cost.CostM V2.Sound.Geom V2.Sound.IOP.Payment
open V2.ZK3.Campaign.Seeded.Online.Wire V2.Sound.RO.Exchange.Strict.Run
open V2.Funds.UtxoConservation24

variable {I V : Type} {h n r : ℕ}
    (g : Game d1 I V h n r 2) (send : Submit g)
    (acc : g.accept = B3Replay.acceptsB3 2517)
    (menu : Menu g v2Geometry) (P : ReplayLog (I × Option V) V n r 2)
    (unused : SpendEntryB3)

local notation "G" => Hist.extended g send
local notation "R" => recovery G (batch G P (validateOf g acc))
local notation "E" => replayEntries g send acc menu P unused

def salts (e : SpendEntryB3) :=
  (e.wit.salt,e.wit.changeSalt,if e.pub.kind = .privateTransfer then some e.wit.recipientSalt else none)

def selectedBy (z : Sample h n r) (i : Fin 2) (j : I × Option V) :=
  let b := plan G z.1
  let v := P.observe b z.2
  (G).accept v.1 (b.submit v i) ∧
    v.2.find? (fun u => (matchesM (b.submit v i) (b.family u)).val) = some j

/-- The first byte match determines the rows. Even an unready tape returns
the saved rows for an accepted repeat. -/
theorem repeatSalts (z : Sample h n r) (i : Fin 2) (j : I × Option V)
    (sel : selectedBy g send P z i j) :
    salts ((E).extractB3 z i) = openings g (walletOfAir g menu) z.1 j.1 := by
  obtain ⟨pass,found⟩ := sel
  let a := offered G R z i
  have eq : a.pay.transfer = (g.wallet z.1 j.1).data.transfer := by
    have yes := List.find?_some found
    by_contra ne
    exact publicBytes_ne_of_transfer_ne ne
      ((equalBytes a (g.wallet z.1 j.1)).mp yes)
  have rowsEq : (allRows G (Hist.rows g send menu) P z).val i = some (menu.rows z.1 j.1) := by
    simp only [allRows,bind_val,tabM_val,selectM,findM_val,pure_val]
    rw [found]
    rfl
  have ha : (G).accept (Redirect3.view G R z).1 (offered G R z i) := pass
  change salts (replayEntry g send acc menu P unused z i) = _
  simp only [replayEntry,dite_eq_left ha,rowsEq,Option.map_some,Option.getD_some]
  change (_,_,if (if a.pay.transfer then _ else _) = _ then _ else _) = _
  cases ht : (g.wallet z.1 j.1).data.transfer <;>
    simp [eq,ht,B3.openings] <;> exact ⟨rfl,by first | rfl | exact ⟨rfl,rfl⟩⟩

abbrev Outcome (h : ℕ) (I V : Type) := Keys h × Live.CampaignOut I V

/-- A link requires the identical labelled view, including the final response.
The index is the one returned by the ledger selector, even with duplicate bytes. -/
def Link (z : Outcome h I V) (u : I) (w : Live.Tape n r × Fin 2 × (I × Option V)) :=
  w.1 ∈ (simWorldLaw v2EquivF_comp n r).support ∧
  P.observe (plan G z.1) w.1 = projectView (label z.2) ∧
  selectedBy g send P (z.1,w.1) w.2.1 w.2.2 ∧ w.2.2.1 = u

/-- A wallet may deliver a request that the attacker never submits.
Project the saved rows with the same B3 decoder as the ledger. -/
def requestedEntry (x : Keys h) (u : I) : SpendEntryB3 :=
  ⟨pubOf (g.wallet x u),B3.readRows (g.wallet x u).data.toStatement (menu.rows x u)⟩

theorem requestedSalts (x : Keys h) (u : I) :
    salts (requestedEntry g menu x u) = openings g (walletOfAir g menu) x u := by
  unfold salts requestedEntry pubOf
  simp only [publicPaymentOfValidated]
  by_cases ht : (g.wallet x u).data.transfer = true <;>
    simp [ht,B3.openings] <;> exact ⟨rfl,by first | rfl | exact ⟨rfl,rfl⟩⟩

def readAt (z : Outcome h I V) (u : I) :=
  if e : ∃ w, Link g send P z u w then
    salts ((E).extractB3 (z.1,e.choose.1) e.choose.2.1)
  else salts (requestedEntry g menu z.1 u)

theorem readEq (z : Outcome h I V) (u : I) :
    readAt g send acc menu P unused z u = openings g (walletOfAir g menu) z.1 u := by
  unfold readAt
  split
  · rename_i e
    obtain ⟨_,_,hit,eq⟩ := e.choose_spec
    rw [repeatSalts _ _ _ _ _ _ _ _ _ hit,eq]
  · exact requestedSalts g menu _ _

theorem everyLink (z : Outcome h I V) (u : I) (w : Live.Tape n r × Fin 2 × (I × Option V))
    (link : Link g send P z u w) :
    readAt g send acc menu P unused z u = salts ((E).extractB3 (z.1,w.1) w.2.1) := by
  rw [readEq,repeatSalts _ _ _ _ _ _ _ _ _ link.2.2.1,link.2.2.2]

def replayTranscript (z : Outcome h I V) :=
  ((z,z.2.2.1.reverse.map fun i => (i,Redirect3.answer g z.1 i,
      readAt g send acc menu P unused z i)), Hist.offers g send z.1 z.2)

theorem aligned :
    replayTranscript g send acc menu P unused =
      Hist.transcript g send (openings g (walletOfAir g menu)) := by
  funext z
  simp only [replayTranscript,readEq]
  rfl

#print axioms repeatSalts
#print axioms requestedSalts
#print axioms everyLink
#print axioms aligned
end V2Model.Extract7
