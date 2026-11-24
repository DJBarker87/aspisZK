import AspisRRSalt113Window
import AspisRRSalt95Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt115
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46

/-- A stored missing-label witness whose bytes are absent from all actual
nodeC terminal verifier inputs. -/
def Unrouted (dec : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Prop :=
  ∃ id label, label ∈ Round133.honestFor z id ∧
    label ∉ Round132.shownFor z.2.2.2 id ∧
    Round56.SuppliedLabel z.2.1.1.forgery.stored label ∧
    ¬ ∃ (k : Nat) (input : Bytes), (RoundSalt95.terminalReads dec z)[k]? =
      some (VisitTrace.Origin.verifier,input) ∧ Round56.SuppliedLabel input label

/-- Both missing-label arms on the actual nodeC terminal replay are covered
by a hidden-label query or by the explicit unrouted stored event. -/
theorem missing_split (dec : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (missing : RoundSalt94.missingLabel nodeC dec z) :
    (∃ id, Round133.HiddenLabelQuery (RoundSalt95.terminalReads dec z)
      (fun _ => Round133.honestFor z id)
      (fun _ => Round132.shownFor z.2.2.2 id)) ∨ Unrouted dec z := by
  rcases missing with stored | terminal
  · obtain ⟨p,q,kind,k,v,id,t,_,_,event,leaf,read,hi,_,window,unseen⟩ := stored
    have owned : leaf.label ∈ Round133.honestFor z id := by
      simp only [Round133.honestFor,List.mem_filter,Finset.mem_toList,Finset.mem_univ,
        true_and,decide_eq_true_eq]
      exact ⟨v,event,t,leaf,read,hi,rfl⟩
    have hidden : leaf.label ∉ Round132.shownFor z.2.2.2 id := by
      rw [Round132.mem_shownFor]
      exact unseen
    by_cases routed : ∃ (j : Nat) (input : Bytes), (RoundSalt95.terminalReads dec z)[j]? =
        some (VisitTrace.Origin.verifier,input) ∧ Round56.SuppliedLabel input leaf.label
    · obtain ⟨j,input,hit,supplied⟩ := routed
      exact Or.inl ⟨id,j,.verifier,input,leaf.label,hit,Or.inr rfl,owned,hidden,supplied⟩
    · exact Or.inr ⟨id,leaf.label,owned,hidden,window,routed⟩
  · exact Or.inl (RoundSalt95.semantic_preimage_included dec z terminal)

#print axioms missing_split
end AspisRR.RoundSalt115
end
