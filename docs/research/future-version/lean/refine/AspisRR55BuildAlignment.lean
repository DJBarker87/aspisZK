import AspisRR54RootsBuilt

/-! Accepted-path/build alignment, for arbitrary completed heights. Model only.
Routes are derived conclusions, never an honest-code precondition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round55
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.UniformStateFirstHit
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path
open Round50 Round51
open AspisRefine.HonestMerkleTree (appendPath fold_append)
attribute [local instance] Classical.propDecidable

/-- A route through the actual owned build. Slots and inputs are low-to-high.
The constructors retain the actual event pointers and both child values. -/
inductive BuildRoute : {n : Nat} → TreeBuild n → List (Fin 2) → Bytes → List Bytes → Prop
  | leaf (j : Nat) (l : Leaf) : BuildRoute (.leaf j l) [] l.address []
  | left {n : Nat} {j : Nat} {a b : TreeBuild n} {v : State}
      {ss : List (Fin 2)} {address : Bytes} {inputs : List Bytes}
      (child : BuildRoute a ss address inputs) :
      BuildRoute (.node j a b v) (ss++[0]) address
        (inputs++[Fixed.nodeAddress a.root b.root])
  | right {n : Nat} {j : Nat} {a b : TreeBuild n} {v : State}
      {ss : List (Fin 2)} {address : Bytes} {inputs : List Bytes}
      (child : BuildRoute b ss address inputs) :
      BuildRoute (.node j a b v) (ss++[1]) address
        (inputs++[Fixed.nodeAddress a.root b.root])

/-- Split a checked path at its root-side node, retaining the exact inputs. -/
theorem path_unsnoc {ss : List (Fin 2)} {s : Fin 2} (p : Path (ss++[s])) :
    ∃ stem : Path ss, ∃ siblings : Children,
      p = appendPath stem (.cons siblings .nil) := by
  induction ss with
  | nil =>
    cases p with
    | cons siblings tail =>
      cases tail
      exact ⟨.nil,siblings,rfl⟩
  | cons t ts ih =>
    cases p with
    | cons siblings tail =>
      obtain ⟨stem,last,eq⟩ := ih tail
      exact ⟨.cons siblings stem,last,by rw [eq]; rfl⟩

/-- Every nonempty slot list has a root-side last slot. -/
theorem slots_cases (ss : List (Fin 2)) :
    ss = [] ∨ ∃ ts s, ss = ts++[s] := by
  induction ss with
  | nil => exact Or.inl rfl
  | cons s ss ih =>
    right
    rcases ih with eq | ⟨ts,t,eq⟩
    · subst ss; exact ⟨[],s,rfl⟩
    · exact ⟨s::ts,t,by rw [eq]; rfl⟩

/-- Root-down authentication simultaneously selects the historical route and
forces its height. Leaf/node domain separation handles unequal heights; no
production-height or position-equality premise is supplied. -/
theorem build_alignment {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (view : View Bytes State O)
    (consistent : ∀ q ∈ view.1, q.2 = H q.1)
    (budget : firstReads emptyTable view.1 ≤ Q)
    (x : Public) (h : History) (r : SRun)
    (included : (Round49.sharedLog x h r).Sublist view.1)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : TreeBuild n) (i : Nat) (valid : b.valid x h r id t root i)
    (tag : Fin 256) (packed salt : Bytes) {ss : List (Fin 2)} (p : Path ss)
    (recorded : RecordedInputs H view.1
      (BinMerkle32Leaf.fullTrace H p (BinMerkle32Leaf.leafInput tag packed salt)))
    (same : foldPath H p (H (BinMerkle32Leaf.leafInput tag packed salt)) = b.root) :
    BuildRoute b ss (BinMerkle32Leaf.leafInput tag packed salt)
      (inputTrace H p (H (BinMerkle32Leaf.leafInput tag packed salt))) ∨
      BinCombinedMerkleCollision.Coll iv Q view := by
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q view
  · exact Or.inr collision
  left
  have inject (a c : Bytes) (ha : (a,H a) ∈ view.1) (hc : (c,H c) ∈ view.1)
      (eq : H a = H c) : a = c := by
    rcases recorded_equal_or_collision iv Q H view consistent budget a c ha hc eq with eq | bad
    · exact eq
    · exact False.elim (collision bad)
  induction b generalizing ss i with
  | leaf j l =>
    obtain ⟨_,_,_,fallback,pole,commit,origin,event,received⟩ := valid
    have logged := included.subset (commit_logged x h r j t l fallback pole commit origin event)
    rw [received] at logged
    have label : l.label = H l.address := consistent _ logged
    have leafRead : (l.address,H l.address) ∈ view.1 := by simpa only [label] using logged
    rcases slots_cases ss with eq | ⟨ts,s,eq⟩
    · subst ss
      cases p
      have addressEq := inject _ _ (recorded _ List.mem_cons_self) leafRead (same.trans label)
      simpa only [inputTrace,addressEq] using BuildRoute.leaf j l
    · subst ss
      obtain ⟨stem,siblings,eq⟩ := path_unsnoc p
      subst p
      have reads := recorded
      simp only [BinMerkle32Leaf.fullTrace,trace_append,inputTrace,List.append_nil] at reads
      have topRead : (nodeInput (fillChild s siblings (foldPath H stem
          (H (BinMerkle32Leaf.leafInput tag packed salt)))),
          H (nodeInput (fillChild s siblings (foldPath H stem
          (H (BinMerkle32Leaf.leafInput tag packed salt)))))) ∈ view.1 :=
        reads _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp)))
      have topEq := inject _ _ topRead leafRead (by
        simpa only [fold_append,foldPath] using same.trans label)
      have heads := congrArg List.head? topEq
      rw [PVSim.Round23.leaf_exact] at heads
      norm_num [nodeInput] at heads
  | @node n j a b value ia ib =>
    obtain ⟨fallback,pole,commit,origin,event,received⟩ := valid.2.2.1
    have logged := included.subset (node_logged x h r j id t n i a.event b.event
      a.root b.root fallback pole commit origin event)
    rw [received] at logged
    have valueEq : value = H (Fixed.nodeAddress a.root b.root) := consistent _ logged
    have nodeRead : (Fixed.nodeAddress a.root b.root,H (Fixed.nodeAddress a.root b.root)) ∈ view.1 := by
      simpa only [valueEq] using logged
    rcases slots_cases ss with eq | ⟨ts,s,eq⟩
    · subst ss
      cases p
      have addressEq := inject _ _ (recorded _ List.mem_cons_self) nodeRead (same.trans valueEq)
      have heads := congrArg List.head? addressEq
      norm_num [BinMerkle32Leaf.leafInput,Fixed.nodeAddress] at heads
    · subst ss
      obtain ⟨stem,siblings,eq⟩ := path_unsnoc p
      subst p
      have reads := recorded
      simp only [BinMerkle32Leaf.fullTrace,trace_append,inputTrace,List.append_nil] at reads
      have topRead : (nodeInput (fillChild s siblings (foldPath H stem
          (H (BinMerkle32Leaf.leafInput tag packed salt)))),
          H (nodeInput (fillChild s siblings (foldPath H stem
          (H (BinMerkle32Leaf.leafInput tag packed salt)))))) ∈ view.1 :=
        reads _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp)))
      have topEq := inject _ _ topRead nodeRead (by
        simpa only [fold_append,foldPath] using same.trans valueEq)
      have childEq := congrFun (nodeInput_injective (topEq.trans (node_address a.root b.root).symm)) s
      have stemReads : RecordedInputs H view.1 (BinMerkle32Leaf.fullTrace H stem
          (BinMerkle32Leaf.leafInput tag packed salt)) := by
        intro q hq
        rcases List.mem_cons.mp hq with eq | mem
        · subst q; exact recorded _ List.mem_cons_self
        · exact reads _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
      have traceEq : inputTrace H (appendPath stem (.cons (slot := s) siblings .nil))
          (H (BinMerkle32Leaf.leafInput tag packed salt)) =
          inputTrace H stem (H (BinMerkle32Leaf.leafInput tag packed salt)) ++
            [Fixed.nodeAddress a.root b.root] := by
        simp only [trace_append,inputTrace,topEq]
      have split : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      rcases split with eq | eq
      · subst s
        have childRoot : foldPath H stem (H (BinMerkle32Leaf.leafInput tag packed salt)) = a.root := by
          simpa [fillChild] using childEq
        rw [traceEq]
        exact BuildRoute.left (ia (2*i) valid.2.2.2.1 stem stemReads childRoot)
      · subst s
        have childRoot : foldPath H stem (H (BinMerkle32Leaf.leafInput tag packed salt)) = b.root := by
          simpa [fillChild] using childEq
        rw [traceEq]
        exact BuildRoute.right (ib (2*i+1) valid.2.2.2.2 stem stemReads childRoot)

#print axioms path_unsnoc
#print axioms slots_cases
#print axioms build_alignment
end AspisRR.Round55
end
