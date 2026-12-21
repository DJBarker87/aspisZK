import d1route.Adaptive
import d1inst.Registry

noncomputable section
namespace V2Model.D1Route
open FG FG.Routed V2.Redirect2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The second spend consumes the first change under the same account.
The deposit salt and the final split depend on the fixture. -/
def twoRows (salt : Key) (paid left : Fin (2^30)) (balance : 363 = paid.val + left.val + 37) :
    Routing 2 1 where
  ownerAt _ := 0
  changeOwner _ := 0
  source i := if i = 0 then .inl (Chain.pair salt) else .inr 0
  inVal i := if i = 0 then 1000 else 363
  outVal i := if i = 0 then 600 else paid
  chgVal i := if i = 0 then 363 else left
  feeVal _ := 37
  posInput := by intro i; fin_cases i <;> decide
  balanceEq := by
    intro i
    fin_cases i
    · rfl
    · exact balance
  past := by
    intro i j e
    split at e
    · contradiction
    · have := Sum.inr.inj e
      omega
  valueHop := by
    intro i j e
    split at e
    · contradiction
    · obtain rfl := Sum.inr.inj e
      rw [ite_eq_right (by assumption)]
      rfl
  ownerHop := by intros; rfl
  noDoubleChange := by
    intro i j k hi hj
    split at hi <;> split at hj <;> first | contradiction | omega
  distinctPublicSalt := by
    intro i j s t _ hi hj _
    split at hi <;> split at hj <;> first | contradiction | omega

#print axioms twoRows
end V2Model.D1Route

namespace V2Model.D1Inst.Chain
open V2.Redirect2 V2.Campaign FG FG.Routed D1Route
open Redirect3 (Note Game targets)
open V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def route : Routing 2 1 := twoRows deposit.salt 300 26 (by decide)

def request (i : Fin 2) := if i = 0 then original else returned
def payment (i : Fin 2) := if i = 0 then transfer else withdrawal

theorem routed :
    route.source 0 = .inl (FG.Chain.pair deposit.salt) ∧ route.source 1 = .inr 0 ∧
    ∀ i, let e := payment i
         let b := request i
         route.ownerAt i = b.key ∧ keys b.key = e.wit.sk ∧
         b.path.salt d1 keys = e.wit.salt ∧
         e.wit.changeOwner = owner (keys (route.changeOwner i)) ∧
         route.inVal i = e.wit.inputValue ∧ route.outVal i = e.wit.outputValue ∧
         route.chgVal i = e.wit.changeValue ∧ route.feeVal i = e.pub.feeAmount := by
  refine ⟨rfl,rfl,?_⟩
  intro i
  fin_cases i
  · exact ⟨rfl,rfl,originalSalt,pkEq.symm,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,returnedSalt,pkEq.symm,rfl,rfl,rfl,rfl⟩

def inputOpening (i : Fin 2) : Redirect3.Opening :=
  ⟨keys (request i).key, (request i).path.salt d1 keys, route.inVal i, 77⟩

theorem positions : PoolDepositsValid v2FaerieSaltSpec history.deposits :=
  ⟨fun i hi => by
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    refine ⟨(by decide : 0 < deposit.value.val), deposit.validPos, depEq.symm, ?_⟩
    exact (show modelPoseidon24Ops.noteCommitment (dig pk) ((1000 : ℕ) : V2.Sound.M) 77 (dig dep) ⟨9, by decide⟩ ≠ 0 by
      have h := congrFun inputCMEq ⟨9, by decide⟩
      rw [h]; decide),
   valid.depositsDistinctPos⟩

theorem distinct : transfer.pub.nullifier ≠ withdrawal.pub.nullifier :=
  valid.spendsDistinctNullifiers 0 1 (by decide) (by decide) (by decide)

/-- Distinguish all four salts by their first words, including the recipient. -/
theorem fresh : ¬ repeated history := by
  have separate : ∀ i j : Fin 4, (created i).salt 0 = (created j).salt 0 → i = j := by decide
  have index : ∀ c ∈ notes history, ∃ i, created i = c := by
    rw [listed]
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  rintro ⟨a,ha,b,hb,ne,eq⟩
  obtain ⟨i,rfl⟩ := index a ha
  obtain ⟨j,rfl⟩ := index b hb
  exact ne (congrArg (fun k => (created k).origin) (separate i j (congrFun eq 0)))

theorem ledgerAndRegistry :
    PoolDepositsValid v2FaerieSaltSpec history.deposits ∧
    LedgerValid (profile d1) history ∧
    (history.spends.map fun e => e.pub.nullifier).Nodup ∧
    ¬ repeated history ∧
    Registered keys history ([0,1].map request ++ [remaining]) := by
  refine ⟨positions,valid,?_,fresh,⟨present,complete⟩⟩
  change [transfer.pub.nullifier,withdrawal.pub.nullifier].Nodup
  exact List.nodup_cons.mpr ⟨fun h => distinct (List.mem_singleton.mp h),List.nodup_singleton _⟩

#print axioms routed
#print axioms funded
#print axioms fresh
#print axioms ledgerAndRegistry
end V2Model.D1Inst.Chain
