# Round 45 receipt provenance statements

These are interpreter lemmas and a diagnostic. The requested accepted-reuse partition is not established.

Source SHA256: `15aad4f897385bbd09ba7a9dc8dabbe9ad119630c0cf83cf813c30e247410441`.

## Complete source (including every definition and premise)

```lean
import AspisRR44CoverageKernel

/-! Exact query provenance of the Round44 receipt. This does not identify a
query result with a saved commitment instance, or prove the reuse partition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round45
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Repaired PVSim.Round23

/-- A receipt has a concrete query event and the exact preceding replay state.
Cached answers, refused prefixes, and every intervening event are retained. -/
theorem received_query (x : AspisRR.Public) (s : Acc) (es : List Event)
    (root : State) (member : root ∈ receivedRoots x s es) :
    ∃ pre frame answer pole commit origin post,
      es = pre ++ .query frame answer pole commit origin :: post ∧
      root = ((pre.foldl (step x) s).table (frameAddress x frame)).getD answer := by
  induction es generalizing s with
  | nil => cases member
  | cons e es ih =>
    have tail (h : root ∈ receivedRoots x (step x s e) es) :
        ∃ pre frame answer pole commit origin post,
          e :: es = pre ++ .query frame answer pole commit origin :: post ∧
          root = ((pre.foldl (step x) s).table (frameAddress x frame)).getD answer := by
      obtain ⟨pre,f,a,p,c,o,post,eq,value⟩ := ih (step x s e) h
      exact ⟨e::pre,f,a,p,c,o,post,congrArg (List.cons e) eq,value⟩
    cases e with
    | query f a p c o =>
      rcases List.mem_cons.mp member with eq | rest
      · exact ⟨[],f,a,p,c,o,es,rfl,eq⟩
      · exact tail rest
    | «prefix» a d b => exact tail member
    | save l => exact tail member
    | opening l => exact tail member

/-- The accepted-reuse root is the actual cached-or-received answer of an
actual query in an actual invocation, with no save-association hypothesis. -/
theorem accepted_reuse_query
    (T : AspisRR.VisitTrace.Trace PVSim.Round23.Run (AspisRR.Outcome × Bool))
    (H : Bytes → State) (coins : AspisRR.HonestIdeal.Coins)
    (accepted : AspisRR.RootSplit.ReusedAccept (AspisRR.Round40.own T)
      (eval H (AspisRR.VisitTrace.erase T)) coins) :
    ∃ p, AspisOneTx.parseSummed
        (eval H (AspisRR.VisitTrace.erase T)).2.1.forgery.stored = some p ∧
      ∃ tree < 3, ∃ v ∈ (AspisRR.VisitTrace.run H T).2.2.2,
        ∃ pre frame answer pole commit origin post,
          v.call.privateRun.events = pre ++ .query frame answer pole commit origin :: post ∧
          AspisR1.OraclePortBatchDraft.committedRoot p tree =
            ((pre.foldl (step v.publicInput) ⟨v.history.table,[],[],[],false⟩).table
              (frameAddress v.publicInput frame)).getD answer := by
  obtain ⟨p,parsed,tree,bound,v,invoked,receipt⟩ :=
    AspisRR.Round44.accepted_reuse_receipt T H coins accepted
  exact ⟨p,parsed,tree,bound,v,invoked,received_query _ _ _ _ receipt⟩

/-- One ordinary derivation query, no saved commitment and no publication. -/
def queryOnly (frame : OwnFrame) (answer : State) : PVSim.Round23.Run :=
  ⟨[],[.query frame answer false false (answer,[])],none⟩

/-- Even a cached receipt need not have any save. This is a diagnostic about
the authored interpreter's domain, not a counterexample to the pinned client. -/
theorem cached_receipt_without_save (x : AspisRR.Public) (h : AspisRR.History)
    (frame : OwnFrame) (answer cached : State)
    (hit : h.table (frameAddress x frame) = some cached) :
    (drawn x h (replay x h (queryOnly frame answer))).roots = [cached] ∧
    trace x h (replay x h (queryOnly frame answer)) =
      [.read (frameAddress x frame) cached] := by
  simp [drawn,drawData,queryOnly,receivedRoots,replay,trace,execute,PVSim.Round23.step,
    eventReads,readOne,hit]

/-- Both repaired immutability laws hold for that trace. They do not turn a
received answer into a save, irrespective of the answer's value. -/
theorem cached_receipt_immutable (x : AspisRR.Public) (h : AspisRR.History)
    (frame : OwnFrame) (answer cached : State)
    (hit : h.table (frameAddress x frame) = some cached) :
    SavedRootUnique (trace x h (replay x h (queryOnly frame answer))) ∧
    SavedLabelUnique (trace x h (replay x h (queryOnly frame answer))) := by
  rw [(cached_receipt_without_save x h frame answer cached hit).2]
  constructor
  · intro id r s i j v w first
    simp at first
  · intro id r s i v w first
    simp at first

#print axioms received_query
#check @received_query
#print axioms accepted_reuse_query
#check @accepted_reuse_query
#print axioms cached_receipt_without_save
#check @cached_receipt_without_save
#print axioms cached_receipt_immutable
#check @cached_receipt_immutable
end AspisRR.Round45
end
```

## Clean compiler-expanded statements and axiom audits

```text
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/rr/objs-x20:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round8/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round7/bound/out:/home/dombarker/project-offloads/future-version-20261111/p0/rebuild-x20/round6/bound/out:/home/dombarker/project-offloads/future-version-20261111/x20/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
source_revision=c0e2947c1dae706d870152a6ce65230523563de4
15aad4f897385bbd09ba7a9dc8dabbe9ad119630c0cf83cf813c30e247410441  /home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR45ReceiptProvenance.lean
'AspisRR.Round45.received_query' depends on axioms: [propext, Quot.sound]
received_query : ∀ (x : Public) (s : PVSim.Round23.Acc) (es : List Event),
  ∀ root ∈ receivedRoots x s es,
    ∃ pre frame answer pole commit origin post,
      es = pre ++ Event.query frame answer pole commit origin :: post ∧
        root = ((List.foldl (PVSim.Round23.step x) s pre).table (frameAddress x frame)).getD answer
'AspisRR.Round45.accepted_reuse_query' depends on axioms: [propext, Classical.choice, Quot.sound]
accepted_reuse_query : ∀ (T : VisitTrace.Trace PVSim.Round23.Run (Outcome × Bool)) (H : Bytes → State)
  (coins : HonestIdeal.Coins),
  RootSplit.ReusedAccept (Round40.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ p,
      AspisOneTx.parseSummed (eval H (VisitTrace.erase T)).2.1.forgery.stored = some p ∧
        ∃ tree < 3,
          ∃ v ∈ (VisitTrace.run H T).2.2.2,
            ∃ pre frame answer pole commit origin post,
              v.call.privateRun.events = pre ++ Event.query frame answer pole commit origin :: post ∧
                AspisR1.OraclePortBatchDraft.committedRoot p tree =
                  ((List.foldl (PVSim.Round23.step v.publicInput)
                            { table := v.history.table, log := [], tr := [], programmed := [], conflict := false }
                            pre).table
                        (frameAddress v.publicInput frame)).getD
                    answer
'AspisRR.Round45.cached_receipt_without_save' depends on axioms: [propext, Classical.choice, Quot.sound]
cached_receipt_without_save : ∀ (x : Public) (h : History) (frame : OwnFrame) (answer cached : State),
  h.table (frameAddress x frame) = some cached →
    (drawn x h (replay x h (queryOnly frame answer))).roots = [cached] ∧
      trace x h (replay x h (queryOnly frame answer)) = [Repaired.CompletionEvent.read (frameAddress x frame) cached]
'AspisRR.Round45.cached_receipt_immutable' depends on axioms: [propext, Classical.choice, Quot.sound]
cached_receipt_immutable : ∀ (x : Public) (h : History) (frame : OwnFrame) (answer cached : State),
  h.table (frameAddress x frame) = some cached →
    SavedRootUnique (trace x h (replay x h (queryOnly frame answer))) ∧
      SavedLabelUnique (trace x h (replay x h (queryOnly frame answer)))
```
