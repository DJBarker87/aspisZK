import runsmeter.Budget
import d1route.Path

noncomputable section
namespace V2Model.D1Route.RunsMeter
open FG Redirect3 V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open PathModel ExternalCert V2.SimSound3
open V2Model.D1Inst.Chain (keys)

/-- In the external-transfer fixture, the recipient reads the delivered salt
from the historical spend. The owner lookup issues one setup query. -/
def delivered : Note 1 :=
  ⟨.external extSpend.wit.recipientSalt, 0, .transferRecipient 0⟩

def incoming (x : Keys 1) (pk : Key) : Frame 1 0 :=
  ⟨true, x, ⟨[], if x = keys then [extSpend] else []⟩,
   if x = keys ∧ extSpend.wit.recipientOwner = pk then [delivered] else [],
   Fin.elim0, Fin.elim0⟩

def externalFront (z : Redirect3.Sample 1 0 0) : Front 1 0 :=
  let init : StateM := fun i => if i = 14 then 0x41530001 else if i = 15 then 10 else 0
  let msg : StateM := fun i => if hi : i < 10 then z.1 0 ⟨i,hi⟩ else 0
  .permute .setup .outside init msg fun s => .ready (incoming z.1 (firstTen s))

theorem external_start (z : Redirect3.Sample 1 0 0) :
    start (externalFront z) =
      ⟨incoming z.1 (owner (z.1 0)), [], [], [.permute .outside], []⟩ := rfl

private theorem extRows (z : Redirect3.Sample 1 0 0) :
    ledger extGame extRouteWallet extPool z =
      ⟨[], if z.1 = keys then [extSpend] else []⟩ := by
  by_cases hx : z.1 = keys <;> simp [ledger, extPool, hx, entry]

private theorem extWanted (x : Keys 1) (v : View Empty) :
    targets extGame x v =
      if x = keys ∧ extSpend.wit.recipientOwner = owner (x 0) then [delivered] else [] := by
  have nil : v.2 = [] := by
    cases e : v.2 with
    | nil => rfl
    | cons i _ => exact Empty.elim i
  have eq : delivered = extReceived := by
    unfold delivered
    rw [extRecipientSaltEq]
    rfl
  by_cases hx : x = keys
  · subst x
    rw [extTargetsAtKeys, eq, ite_eq_left ⟨rfl,extRecipientOwnerEq⟩]
  · simp [targets, extGame, nil, hx]

theorem external_data (z : Redirect3.Sample 1 0 0) :
    (start (externalFront z)).data = frame extGame extRouteWallet extPool z := by
  have enabled : good extGame extRouteWallet z.1 := fun i => Empty.elim i
  rw [external_start, frame, extRows, extWanted, decide_eq_true enabled]
  dsimp only [incoming]
  congr 1
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i

theorem external_size (z : Redirect3.Sample 1 0 0) :
    Limits 0 0 0 1 (start (externalFront z)) := by
  rw [external_start]
  refine ⟨le_rfl, le_rfl, ?_, le_rfl, ?_⟩
  · unfold pathWork incoming
    dsimp only
    split <;> exact le_rfl
  · unfold incoming
    dsimp only
    split
    · exact le_rfl
    · exact Nat.zero_le _

/-- No assumptions about input construction or component charges remain
in these three Costed judgements. -/
theorem external_costed (law : PMF (Keys 1)) :
    let μ := Live.simTapeJoint law 0 0
    let r := recovery extGame extRouteWallet
    let h := history extGame extRouteWallet extPool extRouteRegistry
    let u := auxCeiling 0 1 0 0 1
    Costed (operational μ externalFront saltStep) μ
      (active extGame extRouteWallet (reduceSalt ∘ h.ledger)) 0 u ∧
    Costed (operational μ externalFront nullStep) μ
      (active extGame extRouteWallet (collision ∘ inputs extGame r)) 0 u ∧
    Costed (operational μ externalFront bindStep) μ
      (active extGame extRouteWallet (findOpening extGame r h (spends extGame extRouteWallet))) 0 u := by
  let recs := aux extGame extRouteWallet extPool externalFront external_data external_size
  have paid := fun z => receipts_bound extGame (recovery extGame extRouteWallet)
    (history extGame extRouteWallet extPool extRouteRegistry) (spends extGame extRouteWallet) (recs z)
  exact ⟨⟨_, runSalt extGame extRouteWallet extPool extRouteRegistry law externalFront
      external_data external_size, fun z => ⟨(recs z).callerLe, (paid z).1⟩⟩,
    ⟨_, runNull extGame extRouteWallet extPool law externalFront external_data external_size,
      fun z => ⟨(recs z).callerLe, (paid z).2.1⟩⟩,
    ⟨_, runBind extGame extRouteWallet extPool extRouteRegistry law externalFront
      external_data external_size, fun z => ⟨(recs z).callerLe, (paid z).2.2⟩⟩⟩

/-- One target, zero submitted spends. Even an empty product requires the
target row in the eager implementation. -/
theorem external_counts (sw : Live.Tape 0 0) :
    let a := start (externalFront (keys, sw))
    (finish saltStep a).2.total = 1 ∧ (finish nullStep a).2.total = 3 ∧
      (finish bindStep a).2.total = 4 ∧ a.total + (eval (both a.data)).2 = 6 := by
  simp only [finish_total, external_start, both, eval_execute, eval_bind, eval_prepare,
    tables_count, saltStep, eval_recoverTags, nullStep, eval_nullSearch, bindStep,
    eval_bindSearch]
  have kind : extSpend.pub.kind = .privateTransfer := rfl
  have matchOwner : keys = keys ∧ extSpend.wit.recipientOwner = owner (keys 0) :=
    ⟨rfl, extRecipientOwnerEq⟩
  have inc : incoming keys (owner (keys 0)) =
      ⟨true, keys, ⟨[], [extSpend]⟩, [delivered], Fin.elim0, Fin.elim0⟩ := by
    unfold incoming
    rw [ite_eq_left matchOwner, ite_eq_left (rfl : keys = keys)]
  simp only [Record.total, inc, pathWork,
    delivered, pathCost, candidatesList, selected, scan, kind, resolved, spentList,
    List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, List.zipIdx_cons,
    List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append,
    List.filterMap_nil, List.filterMap_cons, List.find?_cons, List.finRange_zero,
    Work.charge, Work.price]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A refusal still pays for duplicated inputs and a missing origin adds
no opening row. The two copies of the deposit path cost two calls. -/
theorem refusal (x : Keys 1) :
    let b : Note 1 := ⟨.deposit 0 0, 0, .deposit 0 0 0⟩
    let a : Frame 1 0 := ⟨false,x,⟨[],[]⟩,[b,b],Fin.elim0,Fin.elim0⟩
    eval (execute nullStep a) = (none,6) ∧ eval (execute bindStep a) = (none,2) := by
  simp only [eval_execute, nullStep, eval_nullSearch, bindStep, eval_bindSearch]
  exact ⟨rfl,rfl⟩

#print axioms external_start
#print axioms external_data
#print axioms external_size
#print axioms external_costed
#print axioms external_counts
#print axioms refusal
end V2Model.D1Route.RunsMeter
