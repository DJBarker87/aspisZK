import AspisRR23SelectedCap
import AspisRowStarts

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
open FS AspisR1
namespace Round37
attribute [local instance] Classical.propDecidable
/-- The guarded path Props suffice at classifier-selected successful starts.
Scope and draw freshness are not substituted for these path attachments. -/
theorem selected_root_drawn {O : Type} (iv : State) (Q : Nat)
    (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
    (source : SourcePathsFixed S drawn path)
    (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (complete : (h.log ++ ow.1.log).Sublist r.1)
    (final : (FinalObserver Tape))
    (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) final)
    (i : Nat) (av : Bytes × State) (selected : i ∈ (final ow.1).selected)
    (position : ow.1.log[i]? = some av) :
    (decoded : AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) ≠ none) :
    ∃ root suffixes, path x h ow.1 i = some (root,suffixes) ∧
      root ∈ (final ow.1).roots ∧ root ∈ (drawn x h ow.1).roots ∧
      AspisRR.OriginPath.Recorded H r.1 (final ow.1).target root suffixes := by
  obtain ⟨sourceRoot, targetRoot, suffixes, annotation, targetMem, targetPath, targetState⟩ :=
    decoder i av selected position decoded
  obtain ⟨sourceMem, sourcePath, sourceState⟩ := source x h ow supported positive H
    (fun q hq => consistent q (complete.subset hq)) i av sourceRoot suffixes position annotation
  have recordedPrefix : (h.log ++ ow.1.log.take i).Sublist r.1 :=
    ((List.Sublist.refl h.log).append (List.take_sublist i ow.1.log)).trans complete
  have equal : AspisRR.OriginPath.state H (x.pubBytes) sourceRoot suffixes =
      AspisRR.OriginPath.state H (final ow.1).target targetRoot suffixes :=
    AspisRR.ReadScope.bytes_injective (sourceState.symm.trans targetState)
  have rootsEqual := AspisRR.OriginPath.root_eq_of_state_eq iv Q H r consistent budget
    outside (x.pubBytes) (final ow.1).target sourceRoot targetRoot suffixes
    (sourcePath.trans recordedPrefix) targetPath equal
  subst targetRoot
  exact ⟨sourceRoot,suffixes,annotation,targetMem,sourceMem,targetPath⟩


#print axioms selected_root_drawn
#check @selected_root_drawn
end Round37
end AspisRR.Repaired
end
