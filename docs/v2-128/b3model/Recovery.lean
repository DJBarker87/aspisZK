import b3model.Paths

noncomputable section
namespace V2Model.B3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.Redirect
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

theorem equivalent (s : Statement) (geo : Geometry M F G) :
    baseB3 (normStmt s) geo = baseB3 s geo := by
  have pay : paymentB3 (normStmt s) = paymentB3 s := by
    funext r z y x i
    unfold paymentB3
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · exact digests_normStmt s r z _
    · exact scalar_normStmt s r z i
  have e : lanesB3 (normStmt s) = lanesB3 s := by
    funext a i j
    simp only [lanesB3,pay]
  unfold baseB3
  rw [e]
  unfold differenceB3
  rfl

variable {I V : Type} {h n r k : ℕ} (g : Game d1 I V h n r k)
variable {geo : Geometry M F G}

/-- The fresh batch is a function of the public plan and the simulation tape.
It has no separate key argument. -/
structure Batch (geo : Geometry M F G) where
  observe : Live.Plan I V n r k → Live.Tape n r → View I
  extract : Live.Plan I V n r k → Live.Tape n r → Fin k → Option (Witness M)
  ok : Keys h → Live.Tape n r → Prop
  validate : ∀ x t, ok x t → let b := plan g x
    let v := observe b t
    ∀ i, g.accept v.1 (b.submit v i) → validPublic (b.submit v i).pay
  fresh : ∀ x t, ok x t → let b := plan g x
    let v := observe b t
    ∀ i, g.accept v.1 (b.submit v i) → Live.fresh b.family v (b.submit v i) →
      ∃ w, extract b t i = some w ∧ Air geo (b.submit v i).pay.toStatement w

variable (batch : Batch g geo)

def recovery : Recovery g where
  observe := batch.observe
  recover b t i := (batch.extract b t i).map V2.Redirect.opening
  ok := batch.ok
  opened x sw ok := by
    intro b v i acc fr
    obtain ⟨w,hit,val⟩ := batch.fresh x sw ok i acc fr
    exact ⟨V2.Redirect.opening w,congrArg (Option.map V2.Redirect.opening) hit,openedB3 ((exactAir _ _ _).mp val)⟩

theorem recoverAll (m : Menu g geo) : Recovered g (recovery g batch) geo := by
  intro z ok i a acc
  have valid := batch.validate z.1 z.2 ok i acc
  refine ⟨valid,?_⟩
  let v := view g (recovery g batch) z
  by_cases fresh : Live.fresh (plan g z.1).family v a
  · obtain ⟨w,_,hw⟩ := batch.fresh z.1 z.2 ok i acc fresh
    exact ⟨w,(exactAir _ _ _).mp hw⟩
  · unfold Live.fresh at fresh
    push Not at fresh
    obtain ⟨j,_,same⟩ := fresh
    have eq := normStmt_eq_of_publicBytes_eq (v₁ := a.env) (v₂ := (g.wallet z.1 j).envelope)
      valid (g.wallet z.1 j).valid same
    refine ⟨m.rows z.1 j,?_⟩
    change Valid (baseB3 ((plan g z.1).submit (batch.observe (plan g z.1) z.2) i).pay.toStatement geo) _
    have tr := congrArg (fun s => baseB3 s geo) eq
    rw [equivalent,equivalent] at tr
    rw [tr]
    exact m.valid z.1 j

#print axioms equivalent
#print axioms recovery
#print axioms recoverAll
end V2Model.B3
