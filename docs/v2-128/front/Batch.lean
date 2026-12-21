import front.Menu
import front.Sim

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

open Bridge
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Sound.RO.Exchange.Strict.Run
abbrev TraceRows := Witness V2.Sound.M

def endsAt (y : TraceRows) (i : Fin 57) (t : StateM) :=
  decide (∀ j : Fin 24, cellM y (16*i.val+11) j.val = t j.val)

def auditBlock (y : TraceRows) (i : Fin 57) : Program Bool := do
  let t ← block (cellM y (16*i.val)) (cellM y (16*i.val+12))
  return endsAt y i t

def blockOK (y : TraceRows) (i : Fin 57) :=
  let t := blockState (cellM y (16*i.val)) (cellM y (16*i.val+12)) 11
  endsAt y i t

theorem eval_apply (s m : StateM) (f : StateM → Bool) :
    eval (block s m >>= fun t => pure (f t)) = (f (blockState s m 11),1) := by
  rw [eval_bind,eval_block,eval_pure]
  rfl

theorem single (y : TraceRows) (i : Fin 57) : eval (auditBlock y i) = (blockOK y i,1) := by
  exact eval_apply (cellM y (16*i.val)) (cellM y (16*i.val+12)) (endsAt y i)

theorem blocks_pass {a : Offer} {y : TraceRows}
    (ok : D1AirRelation a.pay.toStatement v2Geometry y) (i : Fin 57) :
    blockOK y i = true := by
  apply decide_eq_true
  intro j
  exact readBlock _ _ ok.1 _ i.isLt _ _ (fun _ _ => rfl) (fun _ _ => rfl) _ j.isLt

def readRows (a : Offer) (y : TraceRows) : SpendWitness24 :=
  Bridge.readRows a.pay.toStatement y

def fallback (a : Offer) : SpendEntry :=
  let pub : PublicPayment24 :=
    { kind := if a.pay.transfer then .privateTransfer else .withdrawal
      assetId := a.pay.asset
      anchorRoot := zeroDigest24
      nullifier := a.pay.nullifier
      recipientCommitment := if a.pay.transfer then some a.pay.recipient else none
      changeCommitment := a.pay.change
      withdrawnAmount := if a.pay.transfer then 0 else 1
      feeAmount := 0
      kindShape := by cases h : a.pay.transfer <;> simp; rfl }
  ⟨pub,⟨zeroDigest24,zeroDigest24,0,0,0,zeroDigest24,zeroDigest24,zeroDigest24,
    zeroDigest24,vacant,fun _ => (false,zeroDigest24)⟩⟩

def validRows (a : Offer) (y : TraceRows) :=
  Payment.validate a.pay = some a.pay.toStatement ∧ D1AirRelation a.pay.toStatement v2Geometry y

def checkEntry (a : Offer) (y : TraceRows) : Program SpendEntry := do
  let passed ← vector (auditBlock y)
  if ok : validRows a y ∧ (∀ i, passed i = true) then
    return ⟨publicPaymentOfValidated _ _ ok.1.1,readRows a y⟩
  else return fallback a

def Chosen (a : Offer) (y : TraceRows) :=
  validRows a y → (extractEntry a y).wit = readRows a y

theorem chosen (a : Offer) (y : TraceRows) : Chosen a y := by
  intro ok
  unfold validRows at ok
  rw [extractEntry,dite_eq_left ok]
  rfl

attribute [local irreducible] endsAt vector Bridge.readRows auditBlock blockOK
theorem eval_checkEntry (a : Offer) (y : TraceRows) :
    eval (checkEntry a y) = (extractEntry a y,57) := by
  have checks := eval_vector (auditBlock y) (blockOK y) 1 (single y)
  simp only [checkEntry,eval_bind,checks]
  by_cases h : validRows a y
  · have pass := blocks_pass (a := a) h.2
    simp only [dite_eq_left (And.intro h pass),eval_pure]
    unfold validRows at h
    simp only [extractEntry,dite_eq_left h]
    rfl
  · simp only [h,false_and, ↓reduceDIte,eval_pure]
    unfold validRows at h
    simp only [extractEntry,dite_eq_right h]
    rfl

def select (family : I → PublicPayment) (v : View I) (a : Offer)
    (raw : Option TraceRows) (enabled : Bool) (saved : I → TraceRows) : TraceRows :=
  (if Live.fresh family v a then raw else if enabled then
    (v.2.find? fun j => decide
      (publicBytes a.pay a.env = publicBytes (family j).data (family j).envelope)).map saved
    else none).getD (fun _ _ => 0)

structure Extracted (k : ℕ) where
  raw : Answers k
  entries : Fin k → SpendEntry

def batch (b : Live.Plan I V n r k) (sim : SimExec I)
    (enabled : Bool) (saved : I → TraceRows) : Program (Extracted k) := do
  let v := (sim.tr_ask,sim.qs)
  let offers := b.submit v
  let rows := (V2.Campaign.Pin3.runBatch sim.tr_pure_final offers).val
  let es ← vector fun i => checkEntry (offers i) (select b.family v (offers i) (rows i) enabled saved)
  return ⟨fun i => (rows i).map V2.Redirect.opening,es⟩

variable (g : Game d1 I V h n r k) (W : Wallet g) (saved : Keys h → I → TraceRows)
local notation "R" => recovery g W
local notation "Z" => Redirect3.Sample h n r

def Saved := ∀ x hx i, saved x i = (W.data x hx i).2.1.val

def Compatible :=
  ∀ (z : Z) i, Chosen ((plan g z.1).submit (view g R z) i)
    ((witness g W z.1 z.2 i).getD (fun _ _ => 0))

theorem compatible : Compatible g W := fun _ _ => chosen _ _

theorem select_eq (honest : Saved g W saved) (z : Z) (i : Fin k) :
    let b := plan g z.1
    let v := view g R z
    let rows := (V2.Campaign.Pin3.runBatch (Live.sim b.family b.client z.2).tr_pure_final (b.submit v)).val
    select b.family v (b.submit v i) (rows i) (decide (good g W z.1)) (saved z.1) =
      (witness g W z.1 z.2 i).getD (fun _ _ => 0) := by
  simp only [select,witness,view,recovery,decide_eq_true_eq]
  split
  · rfl
  split
  · rename_i hx
    split <;> rename_i eq <;> erw [eq]
    · exact honest _ hx _
    · rfl
  · rfl

theorem eval_batch (honest : Saved g W saved) (z : Z) :
    let b := plan g z.1
    eval (batch b (Live.sim b.family b.client z.2) (decide (good g W z.1)) (saved z.1)) =
      (⟨answers g R z,(spends g W).extract z⟩,57*k) := by
  intro b
  let v := view g R z
  let rows := (V2.Campaign.Pin3.runBatch (Live.sim b.family b.client z.2).tr_pure_final (b.submit v)).val
  have checked (i : Fin k) :
      eval (checkEntry (b.submit v i) (select b.family v (b.submit v i) (rows i)
        (decide (good g W z.1)) (saved z.1))) = ((spends g W).extract z i,57) := by
    rw [select_eq g W saved honest z i]
    exact eval_checkEntry _ _
  unfold batch
  dsimp only
  erw [eval_bind,eval_vector _ _ _ checked,eval_pure]
  rfl

#print axioms chosen
#print axioms compatible
#print axioms blocks_pass
#print axioms eval_checkEntry
#print axioms select_eq
#print axioms eval_batch
end V2Model.D1Route.Concrete
