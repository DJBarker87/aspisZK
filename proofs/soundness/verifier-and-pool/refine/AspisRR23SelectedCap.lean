import AspisRR23Targets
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
namespace SelectedCap
attribute [local instance] Classical.propDecidable
/-- The guarded path Props suffice at classifier-selected successful starts.
Scope and draw freshness are not substituted for these path attachments. -/
theorem no_selected_decode {O : Type} (iv : State) (Q : Nat)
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
    (fresh : ∀ root ∈ (final ow.1).roots, root ∉ (drawn x h ow.1).roots)
    (i : Nat) (av : Bytes × State) (selected : i ∈ (final ow.1).selected)
    (position : ow.1.log[i]? = some av) :
    AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) = none := by
  by_contra decoded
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
  exact fresh targetRoot targetMem (rootsEqual ▸ sourceMem)


/-- A cap ledger for one selected query, retaining its chronological table.
This is an upper cap, not the library's decoderFirstWeight. -/
def queryCap (T : Table Bytes State) (address : Bytes) : ℚ := by
  classical
  exact if AspisRows40.FinalStarts.decFinal address T = none then 0
    else AspisPerStep.RowStarts.capMax

theorem adversary_query_cap (T : Table Bytes State) (address : Bytes) :
    queryCap T address ≤ AspisPerStep.RowStarts.capMax := by
  classical
  unfold queryCap
  split
  · exact AspisPerStep.RowStarts.capMax_nonneg
  · exact le_refl _

/-- S's selected query costs zero off the ONE full-log collision event.
The adversary cap above has no such gate. All path and log premises are
visible; final selection and roots may be taken after execution. -/
theorem simulator_query_cap {O : Type} (iv : State) (Q : Nat)
    (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
    (source : SourcePathsFixed S drawn path)
    (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (complete : (h.log ++ ow.1.log).Sublist r.1)
    (final : (FinalObserver Tape))
    (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) final)
    (fresh : ∀ root ∈ (final ow.1).roots, root ∉ (drawn x h ow.1).roots)
    (i : Nat) (av : Bytes × State) (selected : i ∈ (final ow.1).selected)
    (position : ow.1.log[i]? = some av) :
    queryCap (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) av.1 ≤
      if BinCombinedMerkleCollision.Coll iv Q r then AspisPerStep.RowStarts.capMax else 0 := by
  classical
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q r
  · rw [if_pos collision]
    exact adversary_query_cap _ _
  · rw [if_neg collision]
    have absent := no_selected_decode iv Q S drawn path source x h ow supported
      positive H r consistent budget collision complete final decoder fresh i av selected position
    simp only [queryCap, absent, if_true, le_refl]

#check @no_selected_decode
#print axioms no_selected_decode
#check @adversary_query_cap
#print axioms adversary_query_cap
#check @simulator_query_cap
#print axioms simulator_query_cap
end SelectedCap
end AspisRR.Repaired
end
