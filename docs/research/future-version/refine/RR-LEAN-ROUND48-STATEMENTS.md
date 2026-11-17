# Round 48 complete diagnostic statements

Model interpreter diagnostics only. Full definitions and statements follow; no accepted-run theorem is claimed.

```lean
import AspisRR47StructuredReuse

/-! Diagnostic for the historical side of authentication. A structured receipt
is not a historical Merkle path, or even a leaf-hash equation. No accepted-run
counterexample or Rust conformance claim is made by this module. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round48
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance

/-- The full legal structured prefix consists of a leaf query followed by its save. -/
def singleton (t : Tree) (l : Leaf) (v : State) : List Occurrence :=
  [.call ⟨[],[.commit t l v false false (v,[])],none⟩]

/-- Even with a real receipt at an exact instance/tree/position and a first
owned definer, the saved label need not equal the memoized leaf answer.
There is only one read, so no pair of distinct read addresses is present.
This refutes deriving historical leaf validity from Receipt.at alone. -/
theorem unchecked_historical_receipt (x : Public) (t : Tree) (l : Leaf) (v : State)
    (different : l.label ≠ v) :
    let r : Receipt := ⟨0,0,t,l⟩
    r.at (singleton t l v) ∧
    (runPrefix x (singleton t l v)).history.log = [(l.address,v)] ∧
    (runPrefix x (singleton t l v)).history.table l.address = some v ∧
    (runPrefix x (singleton t l v)).history.table l.address ≠ some l.label ∧
    report (runPrefix x (singleton t l v)) l.address = some r.owner ∧
    (∀ a b, a ∈ (runPrefix x (singleton t l v)).history.log →
      b ∈ (runPrefix x (singleton t l v)).history.log → a.1 = b.1) := by
  dsimp only
  have logeq : (runPrefix x (singleton t l v)).history.log = [(l.address,v)] := by
    simp [singleton,runPrefix,replayFrom,Provenance.advance,empty,execute,SRun.erase,
      SEvent.erase,PVSim.Round23.step,eventReads,readOne,frameAddress,Leaf.address]
  have tableeq : (runPrefix x (singleton t l v)).history.table l.address = some v := by
    simp [singleton,runPrefix,replayFrom,Provenance.advance,empty,execute,SRun.erase,
      SEvent.erase,PVSim.Round23.step,eventReads,readOne,Repaired.completeEntry,frameAddress,Leaf.address]
  refine ⟨?_,logeq,tableeq,?_,?_,?_⟩
  · exact ⟨[],[],⟨[],[.commit t l v false false (v,[])],none⟩,[],[],v,
      false,false,(v,[]),rfl,rfl,rfl,rfl⟩
  · rw [tableeq]
    exact fun eq => different (Option.some.inj eq).symm
  · simp [singleton,report,origins,runPrefix,replayFrom,Provenance.advance,empty,
      occurrenceLedger,callLedger,eventLedger,SEvent.erase,eventReads,eventOrigin,
      SEvent.tag,first,frameAddress,Leaf.address,Receipt.owner]
  · intro a b ha hb
    rw [logeq] at ha hb
    have ea := List.mem_singleton.mp ha
    have eb := List.mem_singleton.mp hb
    rw [ea,eb]

/-- Root and label changes leave the entire first-origin ledger unchanged.
The tag still records the same instance, tree and position. -/
theorem historical_annotations_unchecked (x : Public) (t : Tree) (l : Leaf)
    (v root label : State) :
    (runPrefix x (singleton t { l with root := root, label := label } v)).ledger =
      (runPrefix x (singleton t l v)).ledger := rfl

#print axioms unchecked_historical_receipt
#print axioms historical_annotations_unchecked
#check @unchecked_historical_receipt
#check @historical_annotations_unchecked
end AspisRR.Round48
end
```
