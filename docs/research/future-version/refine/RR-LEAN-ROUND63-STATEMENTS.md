# Round 63 full source statements

All are model theorems, not Rust refinement or a security endpoint.
The surrounding namespace, opens and implicit variables are retained below.

## AspisRR63MissingLabelBoundary.lean (complete source with line numbers)

```lean
   1 import AspisRR62RecoveryResidual
   2
   3 /-! Audit of the requested residual inclusion against the unchanged Round56
   4  event. These are model boundary lemmas, not the requested accepted inclusion.
   5  A residual label cannot itself witness the supplied-label conjunct. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round63
   9 open FS AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisRR.Repaired AspisRR.Operational
  12 open PVSim.Round23 PVSim.Round23.Provenance
  13 open AspisRR.VisitTrace Round57 Round58 Round59
  14 open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
  15 open OraclePortAllSelectedRecoveryC6
  16
  17 /-- The exact Round62 third arm excludes every MissingAt witness carrying
  18 this label, including a different owning read with the same label. -/
  19 theorem residual_excludes_matching_witness
  20     (H : Bytes → State) (T : Trace SRun (Outcome × Bool)) (l : Leaf)
  21     (residual :
  22       (∀ root, l.label ∉ labels (scan H T) (scan H T).length l.instanceId root) ∧
  23       ¬ Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label) :
  24     ¬ ∃ (event : Nat) (m : Leaf) (v : Invocation SRun) (t : Tree),
  25       Round56.LeafRead (VisitTrace.run H T) v event t m ∧
  26       m.label = l.label ∧
  27       Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored m.label := by
  28   rintro ⟨event,m,v,t,_,same,supplied⟩
  29   exact residual.2 (same ▸ supplied)
  30
  31 /-- Any original MissingLabelSHA event alongside the residual needs a
  32 DIFFERENT supplied label. The full candidate, instance and owning-read
  33 requirements remain present; this does not derive their existence. -/
  34 theorem missing_requires_distinct_witness
  35     (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
  36     (T : Trace SRun (Outcome × Bool)) (l : Leaf)
  37     (residual :
  38       (∀ root, l.label ∉ labels (scan H T) (scan H T).length l.instanceId root) ∧
  39       ¬ Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label) :
  40     Round56.MissingLabelSHA D (VisitTrace.run H T) →
  41     ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat)
  42       (v : Invocation SRun) (id : CommitmentId) (t : Tree) (event : Nat) (m : Leaf),
  43       Round56.Candidate D (VisitTrace.run H T) p q kind k v ∧
  44       Round56.Instance v id t (committedRoot p kind) ∧
  45       Round56.LeafRead (VisitTrace.run H T) v event t m ∧
  46       m.instanceId = id ∧ m.root = committedRoot p kind ∧
  47       m.label ≠ l.label ∧
  48       Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored m.label ∧
  49       (∀ root, m.label ∉ labels (scan H T) (scan H T).length id root) := by
  50   rintro ⟨p,q,kind,k,v,id,t,candidate,built,missing⟩
  51   obtain ⟨event,m,read,hi,hr,supplied,absent⟩ :=
  52     (missing_on_actual H T v id t (committedRoot p kind)).mp missing
  53   refine ⟨p,q,kind,k,v,id,t,event,m,candidate,built,read,hi,hr,?_,supplied,absent⟩
  54   intro same
  55   exact residual.2 (same ▸ supplied)
  56
  57 #print axioms residual_excludes_matching_witness
  58 #print axioms missing_requires_distinct_witness
  59 end AspisRR.Round63
  60 end
```
