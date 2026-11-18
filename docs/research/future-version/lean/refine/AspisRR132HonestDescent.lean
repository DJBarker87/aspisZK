import AspisRR130RoutingAudit
import AspisRR67DuplicateHonestLeaf

/-! Symbolic descent between two actual structured honest subbuilds. No
origin inheritance, leaf independence, or address freshness is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round132
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

/-- Equal root answers in distinct build coordinates force a duplicate
honest leaf input, unless the containing log has the EXISTING Coll. A left
route suffices; both complete valid subbuilds and full logs are retained. -/
theorem honest_build_descent {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (view : View Bytes State O)
    (consistent : ∀ q ∈ view.1, q.2 = H q.1)
    (budget : firstReads emptyTable view.1 ≤ Q)
    (v w : Invocation SRun)
    (lv : (Round49.sharedLog v.publicInput v.history v.call.privateRun).Sublist view.1)
    (lw : (Round49.sharedLog w.publicInput w.history w.call.privateRun).Sublist view.1)
    (id jd : CommitmentId) (t u : Tree) (root other : State) {n : Nat}
    (a b : TreeBuild n) (i j : Nat)
    (va : a.valid v.publicInput v.history v.call.privateRun id t root i)
    (vb : b.valid w.publicInput w.history w.call.privateRun jd u other j)
    (different : id ≠ jd ∨ t ≠ u ∨ i ≠ j) (same : a.root = b.root) :
    (∃ k l h m, (k,l) ∈ a.leaves ∧ (h,m) ∈ b.leaves ∧
      Round49.Saved v.call.privateRun t l ∧ Round49.Saved w.call.privateRun u m ∧
      Round67.coordinate t l ≠ Round67.coordinate u m ∧ l.address = m.address) ∨
    BinCombinedMerkleCollision.Coll iv Q view := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q view
  · exact Or.inr coll
  left
  have inject {n : Nat} (a b : TreeBuild n) (i j : Nat)
      (va : a.valid v.publicInput v.history v.call.privateRun id t root i)
      (vb : b.valid w.publicInput w.history w.call.privateRun jd u other j)
      (same : a.root = b.root) : Round80.buildAddress a = Round80.buildAddress b := by
    obtain ⟨ha,ea⟩ := Round80.build_recorded H _ _ _ view.1 consistent lv id t root a i va
    obtain ⟨hb,eb⟩ := Round80.build_recorded H _ _ _ view.1 consistent lw jd u other b j vb
    have ha' : (Round80.buildAddress a,H (Round80.buildAddress a)) ∈ view.1 := by
      rw [ea]; exact ha
    have hb' : (Round80.buildAddress b,H (Round80.buildAddress b)) ∈ view.1 := by
      rw [eb]; exact hb
    exact (recorded_equal_or_collision iv Q H view consistent budget _ _ ha' hb'
      (ea.trans (same.trans eb.symm))).resolve_right coll
  induction a generalizing b i j with
  | leaf k l =>
    cases b with
    | leaf h m =>
      have addr := inject (.leaf k l) (.leaf h m) i j va vb same
      have sa : Round49.Saved v.call.privateRun t l := by
        obtain ⟨value,p,c,o,event,_⟩ := va.2.2.2
        exact ⟨value,p,c,o,List.mem_of_getElem? event⟩
      have sb : Round49.Saved w.call.privateRun u m := by
        obtain ⟨value,p,c,o,event,_⟩ := vb.2.2.2
        exact ⟨value,p,c,o,List.mem_of_getElem? event⟩
      refine ⟨k,l,h,m,by simp [TreeBuild.leaves],by simp [TreeBuild.leaves],sa,sb,?_,addr⟩
      intro eq
      have coords : l.instanceId = m.instanceId ∧ t = u ∧ l.position = m.position := by
        simpa only [Round67.coordinate,Prod.mk.injEq] using eq
      rcases different with diff | diff | diff
      · exact diff (va.1.symm.trans (coords.1.trans vb.1))
      · exact diff coords.2.1
      · exact diff (va.2.2.1.symm.trans (coords.2.2.trans vb.2.2.1))
  | @node n k a c value ia ic =>
    cases b with
    | node h b d answer =>
      have addr := inject (.node k a c value) (.node h b d answer) i j va vb same
      have children : (![a.root,c.root] : BinMerkle32Path.Children) = ![b.root,d.root] := by
        apply BinMerkle32Path.nodeInput_injective
        simpa only [Round80.buildAddress,Round51.node_address] using addr
      have leftEq : a.root = b.root := congrFun children 0
      have childDiff : id ≠ jd ∨ t ≠ u ∨ 2*i ≠ 2*j := by
        rcases different with diff | diff | diff
        · exact Or.inl diff
        · exact Or.inr (Or.inl diff)
        · exact Or.inr (Or.inr (by omega))
      obtain ⟨k,l,h,m,ma,mb,sa,sb,diff,eq⟩ :=
        ia b (2*i) (2*j) va.2.2.2.1 vb.2.2.2.1 childDiff leftEq
      exact ⟨k,l,h,m,List.mem_append_left _ ma,List.mem_append_left _ mb,sa,sb,diff,eq⟩

/-- Two completed honest invocations are attached to the SAME observation.
The second build may read a cached root/parent; no fresh-read premise occurs.
Different build coordinates, not merely different invocations, are required:
repeating the same coordinate is not DuplicateHonestLeaf. -/
theorem honest_cached_parent_routing (iv : State) (Q : Nat)
    (H : Bytes → State) (z : Round56.Observation)
    (consistent : ∀ q ∈ z.1, q.2 = H q.1)
    (budget : firstReads emptyTable z.1 ≤ Q)
    (v w : Invocation SRun) (mv : v ∈ z.2.2.2) (mw : w ∈ z.2.2.2)
    (lv : (Round49.sharedLog v.publicInput v.history v.call.privateRun).Sublist z.1)
    (lw : (Round49.sharedLog w.publicInput w.history w.call.privateRun).Sublist z.1)
    (id jd : CommitmentId) (t u : Tree) (root other : State) {n : Nat}
    (a b : TreeBuild (n+1)) (i j : Nat)
    (va : a.valid v.publicInput v.history v.call.privateRun id t root i)
    (vb : b.valid w.publicInput w.history w.call.privateRun jd u other j)
    (different : id ≠ jd ∨ t ≠ u ∨ i ≠ j)
    (cached : Round80.buildAddress a = Round80.buildAddress b) :
    Round67.DuplicateHonestLeaf z ∨ Round56.Collision iv Q z := by
  obtain ⟨_,ea⟩ := Round80.build_recorded H _ _ _ z.1 consistent lv id t root a i va
  obtain ⟨_,eb⟩ := Round80.build_recorded H _ _ _ z.1 consistent lw jd u other b j vb
  have same : a.root = b.root := ea.symm.trans ((congrArg H cached).trans eb)
  rcases honest_build_descent iv Q H (z.1,()) consistent budget v w lv lw
    id jd t u root other a b i j va vb different same with hit | coll
  · obtain ⟨k,l,h,m,_,_,sa,sb,diff,eq⟩ := hit
    exact Or.inl ⟨t,u,l,m,⟨v,mv,sa⟩,⟨w,mw,sb⟩,diff,eq⟩
  · exact Or.inr coll

#print axioms honest_build_descent
#print axioms honest_cached_parent_routing
end AspisRR.Round132
