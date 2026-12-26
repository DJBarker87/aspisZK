import front.Assemble

noncomputable section
namespace V2Model.D1Route.Concrete
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.SimSound3 V2.Cost2 V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {h k n r : ℕ} {I V α : Type}


open Bridge V2.ZK3.Campaign.Seeded.Online.Wire

def fields (w : SpendWitness24) := (w.sk,w.salt,w.changeSalt,w.recipientSalt)

theorem readValid (a : Offer) (y : TraceRows) (valid : validRows a y) :
    fields (readRows a y) = fields (extractEntry a y).wit := by
  obtain ⟨_,sk,s,c,r⟩ := entry_valid (a := a) valid.1 valid.2
  simp only [fields,sk,s,c,r]
  rfl

theorem readEntry (a : Offer) (y : TraceRows) :
    let e := eval (checkEntry a y)
    e.2 = 57 ∧ e.1.pub = (extractEntry a y).pub ∧
      fields e.1.wit = fields (extractEntry a y).wit := by
  have checks := eval_vector (auditBlock y) (blockOK y) 1 (single y)
  simp only [checkEntry,eval_bind,checks]
  by_cases h : validRows a y
  · have pass := blocks_pass (a := a) h.2
    simp only [dite_eq_left (And.intro h pass),eval_pure]
    refine ⟨trivial,?_,readValid a y h⟩
    unfold validRows at h
    simp only [extractEntry,dite_eq_left h]
  · simp only [h,false_and, ↓reduceDIte,eval_pure]
    unfold validRows at h
    simp only [extractEntry,dite_eq_right h]
    exact ⟨trivial,rfl,rfl⟩

private theorem billRow (a : Offer) (y : TraceRows) :
    eval (checkEntry a y) = ((eval (checkEntry a y)).1,57) := by
  have h := (readEntry a y).1
  generalize eval (checkEntry a y) = v at h ⊢
  exact Prod.ext rfl h

theorem everySlot (b : Live.Plan I V n r k) (sim : SimExec I)
    (on : Bool) (saved : I → TraceRows) : (eval (batch b sim on saved)).2 = 57*k := by
  let v := (sim.tr_ask,sim.qs)
  let offers := b.submit v
  let rows := (V2.Campaign.Pin3.runBatch sim.tr_pure_final offers).val
  let f := fun i => checkEntry (offers i) (select b.family v (offers i) (rows i) on saved)
  have each (i : Fin k) : eval (f i) = ((eval (f i)).1,57) :=
    billRow (offers i) (select b.family v (offers i) (rows i) on saved)
  unfold batch
  dsimp only
  erw [eval_bind,eval_vector f _ _ each,eval_pure,Nat.add_zero]

#print axioms readValid
#print axioms readEntry
#print axioms everySlot
end V2Model.D1Route.Concrete
