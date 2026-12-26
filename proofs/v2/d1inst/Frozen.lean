import d1inst.Opening
import d1inst.Markers
import d1inst.Routing
import d1inst.Registry
import d1inst.WRecorded
import d1inst.TRecorded

noncomputable section
namespace V2Model.D1Inst
open V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP
open Redirect3 Redirect3.Pin FG
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

attribute [local irreducible] W.proofBytes T.proofBytes W.frozenLog T.frozenLog
  W.wTraceLog T.wTraceLog modelPoseidon24Ops

theorem commonSerial : T.offer.pay.nullifier = W.offer.pay.nullifier := rfl

def entry (b : Bool) :=
  Bridge.extractEntry (if b then T.offer else W.offer) (trace b)

theorem good (b : Bool) : ProfileSpendRelation (profile d1) (entry b).pub (entry b).wit ∧
    (entry b).wit.sk = x 0 ∧ (entry b).wit.salt = inputSalt := by
  let a := if b then T.offer else W.offer
  have hv : Payment.validate a.pay = some a.pay.toStatement := by
    cases b
    · exact W.structural.2.2.2.1
    · exact T.structural.2.2.2.1
  have ha : D1AirRelation a.pay.toStatement Geom.v2Geometry (trace b) := by
    cases b
    · exact air false
    · exact air true
  obtain ⟨valid,key,salt,_⟩ := Bridge.entry_valid hv ha
  exact ⟨valid,key.trans (traceData b).1,salt.trans (traceData b).2⟩

/-- The witnesses satisfy both spend relations individually. -/
theorem alternatives (b : Bool) :
    LedgerValid (profile d1) ⟨[],[entry b]⟩ where
  depositsValid _ hi := by change _ < 0 at hi; omega
  depositsDistinctPos _ _ hi _ := by change _ < 0 at hi; omega
  spendsValid i hi := by
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact (good b).1
  spendsDistinctNullifiers i j hi hj := by
    change i < 1 at hi
    change j < 1 at hj
    omega

theorem noLedger (deps : List DepositNote) :
    ¬ LedgerValid (profile d1) ⟨deps,[entry true,entry false]⟩ := by
  intro h
  apply h.spendsDistinctNullifiers 0 1 (by change 0 < 2; decide) (by change 1 < 2; decide) (by decide)
  exact (Bridge.entry_nullifier T.offer (trace true)).trans
    (commonSerial.trans (Bridge.entry_nullifier W.offer (trace false)).symm)

private theorem firstSalt (a : Witness M) (r : ℕ) :
    Bridge.noteSalt a r 0 = Bridge.cellM a r 10 := rfl

theorem changedCell : Bridge.noteSalt (trace true) 492 0 ≠ inputSalt 0 := by
  rw [firstSalt,absorb true (by decide) (by decide) (by decide)]
  exact (by decide : (1850774615 : M) ≠ 1611721312)

private theorem newSalt (b : Bool) :
    Bridge.noteSalt (trace b) 492 = d1 false (x 0) inputSalt := by
  have eq := (Bridge.derivedSalts (air b)).1
  rw [(traceData b).1,(traceData b).2] at eq
  exact eq

theorem changeDiff : FG.d1 false (x 0) inputSalt ≠ inputSalt := by
  intro h
  apply changedCell
  exact congrFun ((newSalt true).trans h) 0

theorem notChange : (entry false).wit.salt ≠ (entry true).wit.changeSalt := by
  intro h
  have salt : (entry true).wit.changeSalt =
      d1 false (entry true).wit.sk (entry true).wit.salt := (good true).1.2.1
  rw [(good true).2.1,(good true).2.2] at salt
  exact changeDiff (salt.symm.trans (h.symm.trans (good false).2.2))

variable {I V : Type} {n r k : ℕ} {g : Game d1 I V 1 n r k}

/-- The D1 equivalent of acceptedSpends consists of the right-hand slots. -/
theorem noPool (p : Pool g) (y : Keys 1) (v : View I) :
    ¬ ∃ i j : Fin k, .inr i ∈ p.slots y v ∧ .inr j ∈ p.slots y v ∧
      (plan g y).submit v i = T.offer ∧ (plan g y).submit v j = W.offer := by
  rintro ⟨i,j,hi,hj,ht,hw⟩
  exact incompatible p y v hi hj (by rw [ht]; rfl) (by rw [hw]; rfl)
    (by rw [ht,hw]; exact commonSerial)

theorem noPrior (p : Pool g) (y : Keys 1) (v : View I) (i : Fin k)
    (ht : .inl (entry true) ∈ p.slots y v) (hw : .inr i ∈ p.slots y v) :
    (plan g y).submit v i ≠ W.offer := by
  intro e
  apply priorConflict p y v ht hw
  rw [e]
  exact (Bridge.entry_nullifier T.offer (trace true)).trans commonSerial

/-- The public serial already rules out either fixture at the test key
for the actual lane-3 deposit or the change path in the corrected example. -/
theorem noRequest (g : Game d1 I V 1 n r k) (i : I) (b : Bool)
    (path : (g.spend x i).path = Chain.original.path ∨
            (g.spend x i).path = Chain.returned.path) :
    (g.wallet x i).data ≠ (family b).data := by
  intro he
  have eq := g.serial x i
  rw [he, Note.input, Subsingleton.elim (g.spend x i).key 0] at eq
  have same : (family b).data.nullifier = W.offer.pay.nullifier := by cases b <;> rfl
  rw [same] at eq
  rcases path with ha|hb
  · rw [ha] at eq
    change nf (joinInput (Chain.dig Chain.sk) (Chain.original.path.salt d1 Chain.keys)) = _ at eq
    rw [Chain.originalSalt] at eq
    have bad := Chain.nfAEq.symm.trans ((modelPoseidon24Ops_nullifier_eq _ _).trans eq)
    exact (by decide : (1762833205 : M) ≠ 2068612944) (congrFun bad 0)
  · rw [hb] at eq
    change nf (joinInput (Chain.dig Chain.sk) (Chain.returned.path.salt d1 Chain.keys)) = _ at eq
    rw [Chain.returnedSalt] at eq
    have bad := Chain.nfBEq.symm.trans ((modelPoseidon24Ops_nullifier_eq _ _).trans eq)
    exact (by decide : (1530311991 : M) ≠ 2068612944) (congrFun bad 0)

#print axioms notChange
#print axioms commonSerial
#print axioms good
#print axioms alternatives
#print axioms noLedger
#print axioms noPool
#print axioms noPrior
#print axioms noRequest
#print axioms secureD1Adaptive
#print axioms oneRequest
#print axioms W.recordedPrivacy
#print axioms T.recordedPrivacy
#print axioms Chain.twoSpends
end V2Model.D1Inst
