import front.Cost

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

open ExternalCert PathModel V2Model.D1Route.Campaign V2.Cost2.Security
open V2Model.D1Inst.Chain (keys)
local notation "G" => extGame
local notation "W" => extRouteWallet
local notation "B" => extPool
local notation "Z" => Redirect3.Sample 1 0 0

def shipment : Source 1 Empty where
  outs _ i := Empty.elim i
  saved _ i := Empty.elim i
  inventory x _ := if x = keys then [(delivered,extSpend.wit.recipientOwner)] else []

theorem agrees : Agree G W shipment := by
  refine ⟨fun _ i => Empty.elim i,fun _ _ i => Empty.elim i,?_⟩
  intro x v
  have eq : delivered = extReceived := by
    unfold delivered
    rw [extRecipientSaltEq]
    rfl
  by_cases hx : x = keys
  · subst x
    simp [shipment,owned,extGame,delivered,extRecipientOwnerEq,← eq]
  · simp [shipment,owned,extGame,hx]

theorem incoming_eq (z : Z) : frame G W B z = incoming z.1 (owner (z.1 0)) :=
  (external_data z).symm

theorem no_paths (z : Z) : prefixWork G W B z = 0 := by
  have no : paths G z.1 = [] := by simp [paths]
  rw [prefixWork,incoming_eq,no]
  simp only [incoming]
  split <;> simp [forest,work,delivered,nodes,weight]

theorem small : Sizes G W B 0 0 1 0 0 := by
  refine ⟨fun _ => le_rfl,by simp,?_,fun z => (no_paths z).le,?_,?_⟩
  · intro z; rw [incoming_eq]; exact le_rfl
  · intro z; rw [incoming_eq]; simp only [incoming]; split <;> simp
  · intro z; rw [incoming_eq]; simp only [incoming]; split <;> simp

theorem price (f : Step 1 0 α) (z : Z) :
    (actual G W B shipment f z).2.total = (finish f (start (externalFront z))).2.total := by
  have hx := (exact_run G W B shipment agrees f z).2.2
  have free : pathWork (frame G W B z) = 0 := by
    rw [incoming_eq]
    simp only [pathWork,incoming]
    split <;> rfl
  have base : setup G W B z = 1 := by rw [setup,no_paths,incoming_eq]; rfl
  have sim : Work.charge (simulated G z) = 0 := rfl
  rw [base,sim,free] at hx
  rw [finish_total,external_data,Work.Receipt.total,(exact_run G W B shipment agrees f z).2.1]
  have one : (start (externalFront z)).total = 1 := rfl
  have zero : Work.charge (reader G W z) = 0 := rfl
  omega

def tablesAsStep (a : Frame 1 0) (bs : List Target) := do
  return some (← tables a bs)

theorem external (sw : Live.Tape 0 0) :
    let z := (keys,sw)
    (actual G W B shipment saltStep z).2.total = 1 ∧
    (actual G W B shipment nullStep z).2.total = 3 ∧
    (actual G W B shipment bindStep z).2.total = 4 ∧
    (actual G W B shipment tablesAsStep z).2.total = 6 := by
  simp only [price]
  obtain ⟨a,b,c,d⟩ := external_counts sw
  refine ⟨a,b,c,?_⟩
  rw [finish_total]
  simpa only [both,eval_execute,tablesAsStep,eval_bind,eval_prepare,eval_pure,Nat.add_zero] using d

theorem rejectZero (law : PMF (Keys 1)) (f : Step 1 0 α)
    (z : Z) (out : Z → Option α) (log : Z → Work.Receipt 0)
    (short : (log z).total < (finish f (start (externalFront z))).2.total) :
    ¬ runs G W B shipment law f (Live.simTapeJoint law 0 0) out log := by
  intro h
  rw [← price, h.2 z] at short
  exact Nat.lt_irrefl _ short

#print axioms agrees
#print axioms small
#print axioms price
#print axioms external
#print axioms rejectZero
end V2Model.D1Route.Concrete
