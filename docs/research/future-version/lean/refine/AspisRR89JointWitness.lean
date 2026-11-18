import AspisRR89JointSatisfier
import AspisRR87JointWitness

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round89
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
attribute [local instance] Classical.propDecidable

theorem cell_count_closed (n : Nat) : cellCount n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cellCount,pow_succ]; omega

theorem production_length (base : Leaf) (K : Bytes → State) (x : Public) (h : History) :
    (eval K (jointProgram base 18 x h)).1.length = 524362 := by
  rw [joint_eval]
  simp only [jointLog,List.length_append,uniform_log_length,Round77.build_length,
    List.length_cons,List.length_nil]
  have count := cell_count_closed 18
  norm_num only [Nat.reduceAdd,Nat.reducePow] at count
  omega

theorem production_budget (base : Leaf) (x : Public) (h : History) (K : Bytes → State) :
    firstReads emptyTable (eval K (jointProgram base 18 x h)).1 ≤ 524362 :=
  (VerifierCallBudget.firstReads_le_length _ _).trans (le_of_eq (production_length base K x h))

theorem program_off_coll {O : Type} (P : Program Bytes State O) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H P).1 ≤ Q)
    (small : BinCombinedMerkleCollision.kappa Q < 1) :
    ∃ H : Bytes → State, ¬ BinCombinedMerkleCollision.Coll iv Q (eval H P) := by
  by_contra! all
  have mass := BinCombinedMerkleCollision.mass iv Q P budget
  have one : lazyMean P emptyTable (fun v => indicator (BinCombinedMerkleCollision.Coll iv Q v)) = 1 := by
    calc
      _ = lazyMean P emptyTable (fun _ => (1 : ℚ)) :=
        OracleProgramLawExt.lazyMean_eq_of_eval P P _ _ (fun H => by simp only [indicator,if_pos (all H)])
      _ = 1 := FS.lazyMean_const P emptyTable 1
  rw [one] at mass
  exact (not_le_of_gt small) mass

theorem production_off_coll (base : Leaf) (x : Public) (h : History) (iv : State) :
    ∃ H : Bytes → State, ¬ BinCombinedMerkleCollision.Coll iv 524362 (eval H (jointProgram base 18 x h)) :=
  program_off_coll (jointProgram base 18 x h) iv 524362 (production_budget base x h)
    (by norm_num [BinCombinedMerkleCollision.kappa])

theorem joint_saved (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (h : History)
    (agree : TableAgrees K h.table) (j : Nat) (l : Leaf)
    (member : (j,l) ∈ (uniformBuild base K (uniformValue base K n) n 0 0).leaves) :
    Round49.Saved (jointRun base n K x) .C1 l := by
  have valid := uniform_valid base K (uniformValue base K n) x h (uniformRun base K n) agree
    (by rw [uniform_run_reads]; exact uniform_log_consistent base K n) n 0 0 [] _ rfl rfl
  obtain ⟨_,_,v,p,c,o,hit,_⟩ := covered_leaf_receipt x h _ base.instanceId .C1 _ _ 0 j l valid member
  apply (Round87.extended_saved _ _ _ _).mpr
  exact ⟨v,p,c,o,List.mem_of_getElem? hit⟩

theorem joint_unequal (base : Leaf) (n Q : Nat) (x : Public) (h : History) (iv : State) (H : Bytes → State)
    (budget : firstReads emptyTable (eval H (jointProgram base (n+1) x h)).1 ≤ Q)
    (off : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (jointProgram base (n+1) x h))) :
    H (uniformAddress base) ≠ uniformValue base H (n+1) := by
  intro same
  let view := eval H (jointProgram base (n+1) x h)
  have leafRead : (uniformAddress base,H (uniformAddress base)) ∈ view.1 := by
    rw [show view.1 = jointLog base (n+1) H x from congrArg Prod.fst (joint_eval base (n+1) H x h)]
    exact List.mem_append_left _ (List.mem_append_left _ (uniform_leaf_mem base H (n+1)))
  have rootRead : (Fixed.nodeAddress (uniformValue base H n) (uniformValue base H n),uniformValue base H (n+1)) ∈ view.1 := by
    rw [show view.1 = jointLog base (n+1) H x from congrArg Prod.fst (joint_eval base (n+1) H x h)]
    apply List.mem_append_left
    apply List.mem_append_left
    change _ ∈ uniformLog base H n ++ uniformLog base H n ++ [_]
    exact List.mem_append_right _ List.mem_cons_self
  rcases recorded_equal_or_collision iv Q H view (FS.eval_consistent H _)
      budget _ _ leafRead rootRead same with eq | coll
  · exact Round86.leaf_parent_inputs_differ (uniformLeaf base 0 base.label base.root) _ _ eq
  · exact off coll

/-- ONE source-height positive call, and the WHOLE universal strengthened
classification, with exact replay, two saves/openings, transcript and off-Coll.
The uniform leaves deliberately reuse their byte input: this does NOT assert
off-DuplicateHonestLeaf, salt freshness, or actual-client conformance. -/
def JointWitness (base : Leaf) (n : Nat) (x : Public) (iv : State) : Prop :=
    HonestRunsClassified (jointCode base n) ∧
    ∃ H : Bytes → State,
      let out := eval H (jointCode base n () x Provenance.empty.history)
      let l := uniformLeaf base 0 (H (uniformAddress base)) (uniformValue base H n)
      let m := uniformLeaf base 1 (H (uniformAddress base)) (uniformValue base H n)
      out.2.log = out.1 ∧ out.1.length = cellCount n+75 ∧
      SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧ l.label ≠ l.root ∧
      Round49.Saved out.2.privateRun .C1 l ∧ Round49.Saved out.2.privateRun .C1 m ∧
      out.2.privateRun.eventAt (cellCount n) = some (.treeBuilt base.instanceId .C1 n
        (uniformBuild base H (uniformValue base H n) n 0 0).event l.root) ∧
      .ordinary (.opening l) ∈ out.2.privateRun.events ∧
      .ordinary (.opening m) ∈ out.2.privateRun.events ∧
      ¬ BinCombinedMerkleCollision.Coll iv (cellCount n+75) out

theorem positive_joint (base : Leaf) (n : Nat) (x : Public) (pub : SourcePublic x) (iv : State)
    (height : n+1 = 18) : JointWitness base (n+1) x iv := by
  have count : cellCount (n+1)+75 = 524362 := by
    have cc := cell_count_closed (n+1)
    rw [height] at cc ⊢
    norm_num only [Nat.reduceAdd,Nat.reducePow] at cc
    omega
  have length (K : Bytes → State) : (eval K (jointProgram base (n+1) x Provenance.empty.history)).1.length =
      cellCount (n+1)+75 := by
    rw [joint_eval]
    simp only [jointLog,List.length_append,uniform_log_length,Round77.build_length,List.length_cons,List.length_nil]
  have budget (K : Bytes → State) : firstReads emptyTable
      (eval K (jointProgram base (n+1) x Provenance.empty.history)).1 ≤ cellCount (n+1)+75 :=
    (VerifierCallBudget.firstReads_le_length _ _).trans (le_of_eq (length K))
  refine ⟨joint_satisfier base (n+1) height,?_⟩
  obtain ⟨H,off⟩ := program_off_coll (jointProgram base (n+1) x Provenance.empty.history) iv
    (cellCount (n+1)+75) budget (by rw [count]; norm_num [BinCombinedMerkleCollision.kappa])
  refine ⟨H,?_⟩
  simp only [jointCode,if_pos pub,joint_eval,Round47.replay]
  refine ⟨?_,(by simpa only [joint_eval] using length H),uniform_leaf_source ..,uniform_leaf_source ..,
    joint_unequal base n (cellCount (n+1)+75) x Provenance.empty.history iv H (budget H) off,
    joint_saved base H (n+1) x Provenance.empty.history (by intro a v hit; cases hit) 0 _ (uniform_first ..),
    joint_saved base H (n+1) x Provenance.empty.history (by intro a v hit; cases hit) 1 _ (uniform_second base H _ n),
    joint_marker base (n+1) H x,?_,?_,?_⟩
  · have replay := joint_replay_log base (n+1) x pub Provenance.empty.history H
    have empty : complete Provenance.empty.history.table H = H := by funext a; rfl
    rw [empty] at replay
    simpa only [jointCode,if_pos pub,joint_eval,Round47.replay] using replay
  · simp only [jointRun,Round87.extend,List.map_append,List.map_cons,List.map_nil]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · simp only [jointRun,Round87.extend,List.map_append,List.map_cons,List.map_nil]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · simpa only [joint_eval,Round47.replay] using off

theorem source_height_joint (base : Leaf) (x : Public) (pub : SourcePublic x) (iv : State) :
    JointWitness base 18 x iv := positive_joint base 17 x pub iv rfl

#print axioms cell_count_closed
#print axioms production_length
#print axioms production_budget
#print axioms production_off_coll
#print axioms joint_saved
#print axioms program_off_coll
#print axioms joint_unequal
#print axioms positive_joint
#print axioms source_height_joint
end AspisRR.Round89
end
