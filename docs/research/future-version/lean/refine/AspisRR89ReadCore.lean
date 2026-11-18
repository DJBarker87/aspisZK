import AspisRR89NodeCore

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round89
open FS FS2 AspisV8PairedCommitment AspisR1 BinMerkle32Path
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.UniformStateFirstHit
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round51 Round55 Round84
open AspisRefine.HonestMerkleTree (appendPath fold_append)
attribute [local instance] Classical.propDecidable

theorem path_top (H : Bytes → State) (log : List (Bytes × State))
    (tag : Fin 256) (packed salt : Bytes) (ss : List (Fin 2)) (length : ss.length = 18)
    (path : Path ss)
    (recorded : RecordedInputs H log
      (BinMerkle32Leaf.fullTrace H path (BinMerkle32Leaf.leafInput tag packed salt))) :
    ∃ left right, (Fixed.nodeAddress left right,H (Fixed.nodeAddress left right)) ∈ log ∧
      H (Fixed.nodeAddress left right) =
        foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) := by
  rcases slots_cases ss with eq | ⟨ts,s,eq⟩
  · subst ss; simp at length
  subst ss
  obtain ⟨stem,siblings,eq⟩ := path_unsnoc path
  subst path
  let children := fillChild s siblings (foldPath H stem (H (BinMerkle32Leaf.leafInput tag packed salt)))
  have eta : children = ![children 0,children 1] := by
    funext k; fin_cases k <;> rfl
  have addr : nodeInput children = Fixed.nodeAddress (children 0) (children 1) := by
    conv_lhs => rw [eta]
    exact node_address _ _
  refine ⟨children 0,children 1,?_,?_⟩
  · have mem := recorded (nodeInput children) (by
      simp only [BinMerkle32Leaf.fullTrace,trace_append,inputTrace,List.append_nil]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [children])))
    simpa only [addr] using mem
  · simpa only [fold_append,foldPath,children,addr]

/-- Core for ANY classified received answer, not just a completion-filtered
observer. Equality with the accepted path's top answer first forces NODE
classification off Coll, then node_answer_completed forces the completion.
The fixed-height source rules eliminate the taller-tree case for every kind. -/
theorem read_answer_completed {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (view : View Bytes State O)
    (consistent : ∀ av ∈ view.1, av.2 = H av.1)
    (budget : firstReads emptyTable view.1 ≤ Q)
    (x : Public) (h : History) (call : JointCall SRun)
    (included : (Round49.sharedLog x h call.privateRun).Sublist view.1)
    (good : WellFormedTree x h call.privateRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind)
    (classified : ReadOfKind x h call log i a v k)
    (actual : (a,v) ∈ view.1)
    (tag : Fin 256) (packed salt : Bytes) (ss : List (Fin 2)) (length : ss.length = 18)
    (path : Path ss)
    (recorded : RecordedInputs H view.1
      (BinMerkle32Leaf.fullTrace H path (BinMerkle32Leaf.leafInput tag packed salt)))
    (same : foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) = v) :
    Round54.BuiltRoot call.privateRun v ∨ BinCombinedMerkleCollision.Coll iv Q view := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q view
  · exact Or.inr coll
  obtain ⟨left,right,read,answer⟩ := path_top H view.1 tag packed salt ss length path recorded
  have value : v = H a := consistent _ actual
  have addresses := recorded_equal_or_collision iv Q H view consistent budget
    a (Fixed.nodeAddress left right) (by simpa only [value] using actual) read
    (value.symm.trans (same.symm.trans answer.symm))
  have eq : a = Fixed.nodeAddress left right := addresses.resolve_right coll
  subst a
  have kindEq := signatures_separate k .node _ (frame_signature classified.1.1)
    (frame_signature (Frame.node (x := x) left right))
  subst k
  obtain ⟨j,id,t,level,index,le,re,l,r,f,p,c,o,hit,addr,recv⟩ := classified.1.2
  have sameRecv : foldPath H path (H (BinMerkle32Leaf.leafInput tag packed salt)) =
      receivedAt x h call.privateRun j (Fixed.nodeAddress l r) f := by
    rw [← addr] at recv
    exact same.trans recv.symm
  have result := node_answer_completed iv Q H view consistent budget x h call.privateRun
    included good classified.2 j id t level index le re l r f p c o hit
    tag packed salt ss length path recorded sameRecv
  simpa only [same] using result

#print axioms path_top
#print axioms read_answer_completed
end AspisRR.Round89
end
