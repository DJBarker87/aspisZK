import d1route.LinkedBytes
import d1route.Snapshot

noncomputable section
namespace V2Model.D1Route.Linked
open FG Redirect3 V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3.Campaign.Seeded.Online.Wire (Result)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def route := twoRows (v2FaerieSaltSpec.depositSalt 0 0) 250 76 (by decide)

theorem different :
    route.outVal 1 ≠ D1Inst.Chain.route.outVal 1 ∧
    route.chgVal 1 ≠ D1Inst.Chain.route.chgVal 1 := by
  change (250 : Fin (2^30)) ≠ 300 ∧ (76 : Fin (2^30)) ≠ 26
  decide

def input : Note 1 := ⟨.deposit 0 0,0,.deposit 0 0 0⟩
def change : Note 1 := ⟨.output input.path 0 false,0,.spendChange 0⟩

/-- The two ordered verifier replays must refer to the same recorded trace.
Each replay selects its own schedule of reads. -/
structure AcceptedPair (r : ℕ) (tr : Trace) (offers : Fin 2 → Offer) : Prop where
  firstStatement : publicBytes (offers 0).pay (offers 0).env = transferStatement.data
  firstProof : (offers 0).proof = transferProof.data
  secondStatement : publicBytes (offers 1).pay (offers 1).env = withdrawalStatement.data
  secondProof : (offers 1).proof = withdrawalProof.data
  firstKind : (offers 0).pay.transfer = true
  secondKind : (offers 1).pay.transfer = false
  amount : (offers 1).pay.amount = 250
  serials : (offers 0).pay.nullifier ≠ (offers 1).pay.nullifier
  replay : ∀ i, V2.Campaign.Pin3.accepts r tr (offers i)

abbrev Output := Result × Result
/-- Permit oracle reads before, between and after the two requests. The
observer must return the actual two results, including any prover error. -/
inductive Records : {n r : ℕ} → List Result → Dialogue (Fin 2) Output n r → Prop
  | ask {n r xs b} {next : _ → Dialogue (Fin 2) Output n r}
      (all : ∀ y, Records xs (next y)) : Records xs (.ask b next)
  | transfer {r} {next : Disclosure → Result → Dialogue (Fin 2) Output 1 r}
      (all : ∀ d y, Records [y] (next d y)) : Records [] (.pay 0 next)
  | withdrawal {r a} {next : Disclosure → Result → Dialogue (Fin 2) Output 0 r}
      (all : ∀ d y, Records [a,y] (next d y)) : Records [a] (.pay 1 next)
  | finish (a b : Result) : Records [a,b] (.done (PMF.pure (a,b)))

abbrev Scenario (r : ℕ) := Game d1 (Fin 2) Output 1 2 r 2
variable {r : ℕ} (g : Scenario r) (W : Wallet g)

/-- Bind both proofs to the wallet requests, the spend paths and a
supported outcome. The observer records both prover results. -/
structure Witness (law : PMF (Keys 1)) (x : Keys 1) (v : View (Fin 2)) : Prop where
  uniform : WalletKeysIndependentUniform law
  records : Records [] (g.strategy (g.initialView x))
  requests : v.2 = [1,0]
  outcomes : (x, Outcome.run (v.1,v.2,Result.proof 0 transferProof.data,
    Result.proof 0 withdrawalProof.data)) ∈ (run g W law).support
  first : g.spend x 0 = input
  second : g.spend x 1 = change
  values : W.value x = route.inVal
  requested : ∀ i, sameBytes ((plan g x).submit v i) (g.wallet x i)
  accepted : AcceptedPair r v.1 ((plan g x).submit v)

variable {law : PMF (Keys 1)} {x : Keys 1} {v : View (Fin 2)}

/-- At checkpoint zero the main deposit comes first. The seven lane
initialisation deposits have already been recorded. -/
structure Initial (base : Pin.Pool g) (x : Keys 1) (v : View (Fin 2)) : Prop where
  empty : base.slots x v = []
  deposit : ∃ d rest, base.deposits x v = d :: rest ∧ d.lane = 0 ∧ d.pairIdx = 0 ∧
    d.owner = owner (x 0) ∧ d.assetId = 77 ∧ d.value = 1000 ∧ rest.length = 7

/-- Extend the fresh history at the specified view and retain every
prior settlement elsewhere. -/
def settle (w : Witness g W law x v) (base : Pin.Pool g) : Pin.Pool g where
  deposits := base.deposits
  positions := base.positions
  slots y u := if y = x ∧ u = v ∧ base.slots y u = [] then [.inr 0,.inr 1] else base.slots y u
  prior y u e he := by
    split at he
    · simp at he
    · exact base.prior _ _ _ he
  accepted y u i hi := by
    split at hi
    · rename_i eq
      obtain ⟨rfl,rfl,_⟩ := eq
      rw [W.verifier]
      exact w.accepted.replay i
    · exact base.accepted _ _ _ hi
  markers y u := by
    split
    · rename_i eq
      obtain ⟨rfl,rfl,_⟩ := eq
      exact List.nodup_cons.mpr ⟨fun h => w.accepted.serials (List.mem_singleton.mp h),
        List.nodup_singleton _⟩
    · exact base.markers _ _

theorem ordered (w : Witness g W law x v) (base : Pin.Pool g) (start : Initial g base x v) :
    (settle g W w base).slots x v = [.inr 0,.inr 1] ∧
    ∀ i, g.accept v.1 ((plan g x).submit v i) := by
  refine ⟨ite_eq_left ⟨rfl,rfl,start.empty⟩,?_⟩
  rw [W.verifier]
  exact w.accepted.replay

theorem twoEntries (w : Witness g W law x v) (base : Pin.Pool g)
    (start : Initial g base x v) (sw : Live.Tape 2 r) (seen : view g (recovery g W) (x,sw) = v)
    (ok : (recovery g W).ok x sw) :
    let L := ledger g W (settle g W w base) (x,sw)
    LedgerValid (profile d1) L ∧
    L.spends = [entry g W (x,sw) (.inr 0),entry g W (x,sw) (.inr 1)] := by
  refine ⟨ledgerValid g W _ _ ok,?_⟩
  change ((settle g W w base).slots x (view g (recovery g W) (x,sw))).map _ = _
  rw [seen,(ordered g W w base start).1]
  rfl

#print axioms different
#print axioms settle
#print axioms ordered
#print axioms twoEntries
end V2Model.D1Route.Linked
