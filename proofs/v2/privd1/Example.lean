import privd1.Adaptive

noncomputable section
namespace V2Model.PrivD1.Example
open D1Route Redirect3 FG V2.Redirect2 V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire V2.Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

inductive Request where
  | first
  | second (recipient : Bool)
  | third (recipient : Bool)

open Request
abbrev Output := List (Disclosure × Result)

def query : Result → Bytes
  | .proof _ bytes => bytes
  | .failedSeed => [0]
  | .failedScan => [1]
  | .exhausted => [2]

/-- Ask about the first proof. Follow one of the two transfer outputs,
then follow change again. Retain the disclosures and all three results. -/
def choose : Dialogue Request Output 3 1 :=
  .pay first fun d a => .ask (query a) fun y =>
    let b := decide (y.val % 2 = 1)
    .pay (second b) fun e v => .pay (third b) fun f w =>
      .done (PMF.pure [(d,a),(e,v),(f,w)])

variable {h k : ℕ} (g : Game d1 Request Output h 3 1 k) (x : Keys h)

theorem branches
    (on : (g.wallet x first).data.transfer = true)
    (split : ∀ b, (g.spend x (second b)).path =
      .output (g.spend x first).path (g.spend x first).key b)
    (again : ∀ b, (g.spend x (third b)).path =
      .output (g.spend x (second b)).path (g.spend x (second b)).key false) :
    every (fun l => l.IsChain (followsOutput g x)) (answer g x) choose [] := by
  simp only [choose,every]
  intro a y v w
  let b := decide (y.val % 2 = 1)
  exact .cons_cons ⟨false,again b,by simp⟩ (.cons_cons ⟨b,split b,fun _ => on⟩ (.singleton _))

theorem supported (W : D1Route.Wallet g) (hx : good g W x)
    (play : g.strategy (g.initialView x) = choose)
    (on : (g.wallet x first).data.transfer = true)
    (split : ∀ b, (g.spend x (second b)).path =
      .output (g.spend x first).path (g.spend x first).key b)
    (again : ∀ b, (g.spend x (third b)).path =
      .output (g.spend x (second b)).path (g.spend x (second b)).key false)
    (out : Live.CampaignOut Request Output)
    (mem : out ∈ (dist g W x hx).support ∨ out ∈ (Pin.simulated g x).support) :
    out.2.1.IsChain (feeds (cells g W x hx)) :=
  adaptiveChain out g W x hx id (by rw [play]; exact branches g x on split again) mem

open D1Inst.Chain

/-- The same two routing rows accept key-dependent salts at every key
vector. Only the public root salt is fixed. -/
theorem reuse (y : Keys 1) :
    route.ownerAt 0 = route.ownerAt 1 ∧
    (path route 0).salt d1 y = deposit.salt ∧
    (path route 1).salt d1 y = d1 false (y 0) deposit.salt := by
  have root := publicRoot y route 0 deposit.salt routed.1
  refine ⟨rfl,root,?_⟩
  rw [(changeHop y route 1 0 routed.2.1).2.2,root]
  rfl

theorem ledgerExample :
    (path route 0).salt d1 keys = transfer.wit.salt ∧
    (path route 1).salt d1 keys = transfer.wit.changeSalt ∧
    (path route 1).salt d1 keys = withdrawal.wit.salt ∧
    (derive keys original true).recipient = some transfer.wit.recipientSalt ∧
    (derive keys returned false).change = withdrawal.wit.changeSalt := by
  obtain ⟨_,root,hop⟩ := reuse keys
  refine ⟨root,hop.trans changeAEq,hop.trans changeAEq,?_,?_⟩
  · change some (d1 true (keys 0) (original.path.salt d1 keys)) = _
    rw [originalSalt]
    exact congrArg some deliveryEq
  · exact remainingSalt

#print axioms branches
#print axioms supported
#print axioms reuse
#print axioms ledgerExample
#print axioms D1Inst.Chain.menu
#print axioms D1Inst.Chain.ledgerAndRegistry
end V2Model.PrivD1.Example
