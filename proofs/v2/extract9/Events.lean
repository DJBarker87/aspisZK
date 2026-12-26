import extract9.Preimage

noncomputable section
namespace V2Model.Extract9
open V2Model.B3 V2Model.B3.Hist V2Model.B3Replay.Joint3Wired
open Redirect3 FG V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2
open V2.Sound.Geom V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h n r k : ℕ}
    (g : Game d1 I V h n r k) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k)
    (valid : ∀ z a, g.accept z a → V2.Sound.IOP.Payment.validPublic a.pay)
local notation "G" => extended g send
local notation "R" => recovery G (batch G P valid)

/-- A match on the submitted public nullifier needs no separate
condition about whether the extractor returned an answer. -/
theorem submitted (z : Sample h n r) :
    freshMatch g send P valid z ↔
      ownerMatch g send P valid z ∨
      ∃ i, Extract8.used g send P valid z i ∧
        ∃ b ∈ targets G z.1 (view G R z),
          (offered G R z i).pay.nullifier = nf (b.input d1 z.1) := by
  have opened (i : Fin k) (used : Extract8.used g send P valid z i) :
      ∃ a, answers G R z i = some a ∧ nf a = (offered G R z i).pay.nullifier :=
    (R).opened z.1 z.2 used.1 i used.2.1 used.2.2
  constructor
  · rintro ⟨i,used,a,ha,own | ⟨b,hb,eq⟩⟩
    · exact .inl ⟨i,used,a,ha,own⟩
    obtain ⟨y,hy,serial⟩ := opened i used
    rw [Option.some.inj (hy.symm.trans ha)] at serial
    exact .inr ⟨i,used,b,hb,serial.symm.trans eq⟩
  · rintro (⟨i,used,a,ha,own⟩ | ⟨i,used,b,hb,eq⟩)
    · exact ⟨i,used,a,ha,.inl own⟩
    obtain ⟨y,hy,serial⟩ := opened i used
    exact ⟨i,used,y,hy,.inr ⟨b,hb,serial.trans eq⟩⟩

/-- For the concrete two-offer selector the owner digest is computed
from precisely the key in the recovered spend witness. -/
theorem selectedOwner (g : Game d1 I V h n r 2) (send : Submit g)
    (acc : g.accept = B3Replay.acceptsB3 2517) (menu : Menu g v2Geometry)
    (P : ReplayLog (I × Option V) V n r 2) (unused : SpendEntryB3) (z : Sample h n r) :
    ownerMatch g send P (validateOf g acc) z ↔
      ∃ i, Extract8.used g send P (validateOf g acc) z i ∧
        ∃ j, owner ((replayEntries g send acc menu P unused).extractB3 z i).wit.sk =
          owner (z.1 j) := by
  constructor
  · rintro ⟨i,u,a,ha,j,eq⟩
    have e := Extract7.freshInput g send acc menu P unused z i u.1 u.2.1 u.2.2
    dsimp only at e
    rw [Option.some.inj (ha.symm.trans e),keyPart_joinInput] at eq
    exact ⟨i,u,j,eq⟩
  · rintro ⟨i,u,j,eq⟩
    refine ⟨i,u,_,Extract7.freshInput g send acc menu P unused z i u.1 u.2.1 u.2.2,j,?_⟩
    rw [keyPart_joinInput]
    exact eq

#print axioms submitted
#print axioms selectedOwner
end V2Model.Extract9
