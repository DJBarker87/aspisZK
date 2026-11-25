import AspisRR323Join
import AspisRR55BuildAlignment

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round323
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321 AspisRR.Round322
attribute [local instance] Classical.propDecidable


open Round50 (TreeBuild RecordedInputs)
open Round51 (position)
open AspisRefine.HonestMerkleTree (appendPath)

/-- Root-down authentication also fixes the historical height and leaf position. -/
theorem build_leaf_alignment (node : NodeAddress)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {O : Type} (iv : State) (Q : Nat) (H : Bytes → State) (view : View Bytes State O)
    (consistent : ∀ q ∈ view.1, q.2 = H q.1)
    (budget : firstReads emptyTable view.1 ≤ Q)
    (x : Public) (h : History) (r : SRun)
    (included : ∀ q ∈ Round321.sharedLog node x h r, q ∈ view.1)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i : Nat) (valid : b.validAt node x h r id t root i)
    (tag : Fin 256) (packed salt : Bytes) {ss : List (Fin 2)} (p : Path ss)
    (recorded : RecordedInputs H view.1 (fullTrace node H p (BinMerkle32Leaf.leafInput tag packed salt)))
    (same : RoundKS28.fold (childrenNode node) p (H (BinMerkle32Leaf.leafInput tag packed salt)) H = b.root) :
    (n = ss.length ∧ ∃ j l, (j,l) ∈ b.leaves ∧
      l.position = position ss i ∧ l.address = BinMerkle32Leaf.leafInput tag packed salt) ∨
      BinCombinedMerkleCollision.Coll iv Q view := by
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q view
  · exact Or.inr collision
  left
  have inject (a c : Bytes) (ha : (a,H a) ∈ view.1) (hc : (c,H c) ∈ view.1)
      (eq : H a = H c) : a = c := by
    rcases Round50.recorded_equal_or_collision iv Q H view consistent budget a c ha hc eq with eq | bad
    · exact eq
    · exact False.elim (collision bad)
  induction b generalizing ss i with
  | leaf j l =>
    obtain ⟨_,_,pos,fallback,pole,commit,origin,event,received⟩ := valid
    have logged := included _ (Round321.commit_logged node x h r j t l fallback pole commit origin event)
    rw [received] at logged
    have label : l.label = H l.address := consistent _ logged
    have leafRead : (l.address,H l.address) ∈ view.1 := by simpa only [label] using logged
    rcases Round55.slots_cases ss with eq | ⟨ts,s,eq⟩
    · subst ss
      cases p
      have addressEq := inject _ _ (recorded _ List.mem_cons_self) leafRead (same.trans label)
      exact ⟨rfl,j,l,List.mem_cons_self,pos,addressEq.symm⟩
    · subst ss
      obtain ⟨stem,siblings,eq⟩ := Round55.path_unsnoc p
      subst p
      have reads := recorded
      simp only [fullTrace,Round322.trace_append,RoundKS28.trace,List.append_nil] at reads
      let a := childrenNode node (fillChild s siblings
        (RoundKS28.fold (childrenNode node) stem (H (BinMerkle32Leaf.leafInput tag packed salt)) H))
      have topRead : (a,H a) ∈ view.1 :=
        reads _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [a])))
      have topEq := inject _ _ topRead leafRead (by
        simpa only [Round322.fold_append,RoundKS28.fold,a] using same.trans label)
      have htop : Round84.octet a 0 = 18 := head _ _
      rw [topEq] at htop
      have hleaf : Round84.octet l.address 0 = 16 := by
        rw [PVSim.Round23.leaf_exact]
        rfl
      omega
  | @node n j a b value ia ib =>
    obtain ⟨fallback,pole,commit,origin,event,received⟩ := valid.2.2.1
    have logged := included _ (Round321.node_logged node x h r j id t n i a.event b.event
      a.root b.root fallback pole commit origin event)
    rw [received] at logged
    have valueEq : value = H (node a.root b.root) := consistent _ logged
    have nodeRead : (node a.root b.root,H (node a.root b.root)) ∈ view.1 := by
      simpa only [valueEq] using logged
    rcases Round55.slots_cases ss with eq | ⟨ts,s,eq⟩
    · subst ss
      cases p
      have addressEq := inject _ _ (recorded _ List.mem_cons_self) nodeRead (same.trans valueEq)
      have htop := head a.root b.root
      rw [← addressEq] at htop
      have hleaf : Round84.octet (BinMerkle32Leaf.leafInput tag packed salt) 0 = 16 := by
        simp [Round84.octet,BinMerkle32Leaf.leafInput]
      omega
    · subst ss
      obtain ⟨stem,siblings,eq⟩ := Round55.path_unsnoc p
      subst p
      have reads := recorded
      simp only [fullTrace,Round322.trace_append,RoundKS28.trace,List.append_nil] at reads
      let top := childrenNode node (fillChild s siblings
        (RoundKS28.fold (childrenNode node) stem (H (BinMerkle32Leaf.leafInput tag packed salt)) H))
      have topRead : (top,H top) ∈ view.1 :=
        reads _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [top])))
      have topEq := inject _ _ topRead nodeRead (by
        simpa only [Round322.fold_append,RoundKS28.fold,top] using same.trans valueEq)
      have topEq' : childrenNode node (fillChild s siblings
          (RoundKS28.fold (childrenNode node) stem (H (BinMerkle32Leaf.leafInput tag packed salt)) H)) =
          childrenNode node (fun i => if i = 0 then a.root else b.root) := by
        simpa [top,childrenNode] using topEq
      have childEq := congrFun (injective topEq') s
      have stemReads : RecordedInputs H view.1
          (fullTrace node H stem (BinMerkle32Leaf.leafInput tag packed salt)) := by
        intro q hq
        rcases List.mem_cons.mp hq with eq | mem
        · subst q; exact recorded _ List.mem_cons_self
        · exact reads _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
      have split : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      rcases split with eq | eq
      · subst s
        have childRoot : RoundKS28.fold (childrenNode node) stem
            (H (BinMerkle32Leaf.leafInput tag packed salt)) H = a.root := by
          simpa [fillChild,top] using childEq
        obtain ⟨height,e,l,mem,pos,addr⟩ := ia (2*i) valid.2.2.2.1 stem stemReads childRoot
        exact ⟨by simp [height],e,l,List.mem_append_left _ mem,
          by simpa [Round51.position,List.foldr_append] using pos,addr⟩
      · subst s
        have childRoot : RoundKS28.fold (childrenNode node) stem
            (H (BinMerkle32Leaf.leafInput tag packed salt)) H = b.root := by
          simpa [fillChild,top] using childEq
        obtain ⟨height,e,l,mem,pos,addr⟩ := ib (2*i+1) valid.2.2.2.2 stem stemReads childRoot
        exact ⟨by simp [height],e,l,List.mem_append_right _ mem,
          by simpa [Round51.position,List.foldr_append] using pos,addr⟩

#print axioms build_leaf_alignment
end AspisRR.Round323
end
