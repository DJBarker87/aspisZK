import AspisRR62RecoveryResidual

/-! Audit of the requested residual inclusion against the unchanged Round56
 event. These are model boundary lemmas, not the requested accepted inclusion.
 A residual label cannot itself witness the supplied-label conjunct. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round63
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortAllSelectedRecoveryC6

/-- The exact Round62 third arm excludes every MissingAt witness carrying
this label, including a different owning read with the same label. -/
theorem residual_excludes_matching_witness
    (H : Bytes → State) (T : Trace SRun (Outcome × Bool)) (l : Leaf)
    (residual :
      (∀ root, l.label ∉ labels (scan H T) (scan H T).length l.instanceId root) ∧
      ¬ Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label) :
    ¬ ∃ (event : Nat) (m : Leaf) (v : Invocation SRun) (t : Tree),
      Round56.LeafRead (VisitTrace.run H T) v event t m ∧
      m.label = l.label ∧
      Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored m.label := by
  rintro ⟨event,m,v,t,_,same,supplied⟩
  exact residual.2 (same ▸ supplied)

/-- Any original MissingLabelSHA event alongside the residual needs a
DIFFERENT supplied label. The full candidate, instance and owning-read
requirements remain present; this does not derive their existence. -/
theorem missing_requires_distinct_witness
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (l : Leaf)
    (residual :
      (∀ root, l.label ∉ labels (scan H T) (scan H T).length l.instanceId root) ∧
      ¬ Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored l.label) :
    Round56.MissingLabelSHA D (VisitTrace.run H T) →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat)
      (v : Invocation SRun) (id : CommitmentId) (t : Tree) (event : Nat) (m : Leaf),
      Round56.Candidate D (VisitTrace.run H T) p q kind k v ∧
      Round56.Instance v id t (committedRoot p kind) ∧
      Round56.LeafRead (VisitTrace.run H T) v event t m ∧
      m.instanceId = id ∧ m.root = committedRoot p kind ∧
      m.label ≠ l.label ∧
      Round56.SuppliedLabel (VisitTrace.run H T).2.1.1.forgery.stored m.label ∧
      (∀ root, m.label ∉ labels (scan H T) (scan H T).length id root) := by
  rintro ⟨p,q,kind,k,v,id,t,candidate,built,missing⟩
  obtain ⟨event,m,read,hi,hr,supplied,absent⟩ :=
    (missing_on_actual H T v id t (committedRoot p kind)).mp missing
  refine ⟨p,q,kind,k,v,id,t,event,m,candidate,built,read,hi,hr,?_,supplied,absent⟩
  intro same
  exact residual.2 (same ▸ supplied)

#print axioms residual_excludes_matching_witness
#print axioms missing_requires_distinct_witness
end AspisRR.Round63
end
