import front.Batch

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

open V2.ZK3.Campaign.Seeded.Online.Wire

def checkDeposit (d : DepositNote) : Program Bool := do
  let s ← derive (.pool d.lane d.pairIdx)
  let cm ← commitNote d.owner s d.value.val d.assetId
  return truth (d.salt = s ∧ NonEmptySentinel cm)

def depositOK (d : DepositNote) :=
  let s := v2FaerieSaltSpec.depositSalt d.lane d.pairIdx
  truth (d.salt = s ∧ NonEmptySentinel
    (modelPoseidon24Ops.noteCommitment d.owner d.value.val d.assetId s))

theorem deposits (ds : List DepositNote) (valid : PoolDepositsValid v2FaerieSaltSpec ds) :
    eval (walk checkDeposit ds) = (List.replicate ds.length true,3*ds.length) := by
  rw [eval_table _ depositOK 3 (fun _ => rfl)]
  have eq : ds.map depositOK = ds.map (fun _ => true) := by
    apply List.map_congr_left
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
    have h := (valid.valid i hi).2.2
    simp only [depositOK,truth,decide_eq_true_eq]
    exact ⟨h.1,by rw [← h.1]; exact h.2⟩
  rw [eq,List.map_const']

def fromCache (x : Keys h) (c : Cache h) (b : Note h) : Target :=
  ⟨b.origin,x b.key,c.read b.path⟩

def gather (x : Keys h) (c : Cache h) (bs : List (Note h)) : Program (List Target) := do
  let t ← populate x c (bs.map Note.path)
  return bs.map (fromCache x t)

theorem gather_spec (x : Keys h) (c : Cache h) (ok : Correct x c) (bs : List (Note h)) :
    let a := eval (gather x c bs)
    a.1 = bs.map (resolved x) ∧
    work c.keys + a.2 = work (forest (bs.map Note.path) ∪ c.keys) := by
  obtain ⟨valid,keys,paid⟩ := populate_spec x c ok (bs.map Note.path)
  simp only [gather,eval_bind,eval_pure,Nat.add_zero]
  refine ⟨List.map_congr_left ?_,paid⟩
  intro b hb
  have eq := valid b.path (by
    rw [keys]
    exact Finset.mem_union_left _ (root_mem (List.mem_map.mpr ⟨b,hb,rfl⟩)))
  simp only [fromCache,resolved,eq]

structure Source (h : ℕ) (I : Type) where
  outs : Keys h → I → Outputs
  saved : Keys h → I → TraceRows
  inventory : Keys h → View I → List (Note h × Key)

def owned (owners : Fin h → Key) (rows : List (Note h × Key)) :=
  rows.filterMap fun r => if owners r.1.key = r.2 then some r.1 else none

variable (g : Game d1 I V h n r k) (W : Wallet g) (p : Pin.Pool g)
    (s : Source h I)
local notation "Z" => Redirect3.Sample h n r
local notation "R" => recovery g W

structure Agree : Prop where
  menu : Matches g s.outs
  replay : Saved g W s.saved
  inventory : ∀ x v, owned (owner ∘ x) (s.inventory x v) = g.inventory x v

theorem Agree.chosen (_ : Agree g W s) : Compatible g W := compatible g W

def clientPlan (x : Keys h) (items : I → Item) : Live.Plan I V n r k :=
  let reply := fun i => (items i).reply
  let seed := g.initialView x
  ⟨fun i => (reply i).payment,compile reply (g.strategy seed),
    fun v => g.submit seed v (v.2.map reply)⟩

theorem client_eq (x : Keys h) : clientPlan g x (intended g W x) = plan g x := rfl

def combine (extra : List (Note h)) (x : Keys h) (v : View I) (on : Bool) (e : Extracted k)
    (checked : List Bool) : Frame h k :=
  let entries := (p.slots x v).map (Sum.elim id e.entries)
  ⟨on && checked.all id,x,⟨p.deposits x v,entries⟩,
    v.2.map (g.spend x) ++ extra,e.raw,e.entries⟩

theorem combine_eq (z : Z) :
    let v := view g R z
    combine g p (g.inventory z.1 v) z.1 v (decide (good g W z.1)) ⟨answers g R z,(spends g W).extract z⟩
      (List.replicate (p.deposits z.1 v).length true) = frame g W p z := by
  intro v
  have entries : Sum.elim id ((spends g W).extract z) = entry g W z := by
    funext a
    cases a <;> rfl
  have all (n : ℕ) : (List.replicate n true).all id = true := by
    simp
  simp only [combine,entries,all,Bool.and_true]
  rfl

variable [Fintype I]

structure Prepared (h k : ℕ) where
  receipt : RunsMeter.Record h k
  targets : List Target

/-- One evaluation of the menu, one simulation, one batch and one shared
cache. The interpreter counts every block even on a refused tape. -/
def runFront (z : Z) : Prepared h k :=
  let m := eval (menu g W s.outs z.1)
  let b := clientPlan g z.1 m.1.2.2
  let sim := simulate b z.2
  let v := (sim.1.tr_ask,sim.1.qs)
  let enabled := allowed m.1.2.2
  let e := eval (batch b sim.1 enabled (s.saved z.1))
  let ds := eval (walk checkDeposit (p.deposits z.1 v))
  let a := combine g p (owned m.1.2.1 (s.inventory z.1 v)) z.1 v enabled e.1 ds.1
  let t := eval (gather z.1 m.1.1 a.wanted)
  ⟨⟨a,transcript k v.1,transcript k sim.2,calls k (m.2 + ds.2 + t.2),calls k e.2⟩,t.1⟩

def prefixWork (z : Z) :=
  work (forest ((frame g W p z).wanted.map Note.path) ∪ forest (paths g z.1))

def setup (z : Z) :=
  h + 10 * Fintype.card I + 3 * (frame g W p z).ledger.deposits.length + prefixWork g W p z

def reader (z : Z) := transcript k (view g R z).1
def simulated (z : Z) := transcript k (simulate (plan g z.1) z.2).2

def expected (z : Z) : Prepared h k :=
  let a := frame g W p z
  ⟨⟨a,reader g W z,simulated g z,calls k (setup g W p z),calls k (57*k)⟩,
   a.wanted.map (resolved z.1)⟩

theorem front_eq (ok : Agree g W s) (z : Z) : runFront g W p s z = expected g W p z := by
  have d := deposits _ (p.positions z.1 (view g R z))
  have m := eval_menu g W s.outs z.1 ok.menu
  have b := eval_batch g W s.saved ok.replay z
  have sim := simulate_eq (plan g z.1) z.2
  have v : ((Live.sim (plan g z.1).family (plan g z.1).client z.2).tr_ask,
      (Live.sim (plan g z.1).family (plan g z.1).client z.2).qs) = view g R z := rfl
  obtain ⟨correct,keys,_⟩ := build z.1 (paths g z.1)
  have gatherEq := gather_spec z.1 (initial g z.1) correct (frame g W p z).wanted
  have st : h + work (forest (paths g z.1)) + 10*Fintype.card I +
      3*(p.deposits z.1 (view g R z)).length +
      (eval (gather z.1 (initial g z.1) (frame g W p z).wanted)).2 = setup g W p z := by
    have pay := gatherEq.2
    change (initial g z.1).keys = _ at keys
    rw [keys] at pay
    unfold setup prefixWork
    rw [← pay]
    change _ = h + 10*Fintype.card I + 3*(p.deposits z.1 (view g R z)).length + _
    omega
  simp only [runFront,m,client_eq,allowed_eq,sim,v,b,d,ok.inventory,combine_eq,st,gatherEq.1]
  rfl

#print axioms Agree.chosen
#print axioms deposits
#print axioms gather_spec
#print axioms client_eq
#print axioms combine_eq
#print axioms front_eq
end V2Model.D1Route.Concrete
