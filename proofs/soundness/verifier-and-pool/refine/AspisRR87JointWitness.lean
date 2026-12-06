import AspisRR87ReplayGuard
import OracleProgramLawExt
import R1VerifierCallBudget

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round87
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round85 Round86
attribute [local instance] Classical.propDecidable


theorem real_length (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    (eval H (realProgram base x h)).1.length = 78 := by
  rw [real_eval]
  simp only [fullLog,List.length_append,prefixLog,suffixLog,chainLog,
    Round77.build_length,List.length_cons,List.length_nil]

theorem real_budget (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    FS.firstReads FS.emptyTable (eval H (realProgram base x h)).1 ≤ 78 := by
  exact (VerifierCallBudget.firstReads_le_length _ _).trans (le_of_eq (real_length base x h H))

/-- Existence uses the already proved collision mass bound, strictly below
one for 78 reads. No oracle is assumed injective and no cryptographic law is
added: the finite lazy-sampling law proves a clean symbolic execution exists. -/
theorem exists_off_coll (base : Leaf) (x : Public) (h : History) (iv : State) :
    ∃ H : Bytes → State, ¬ BinCombinedMerkleCollision.Coll iv 78 (eval H (realProgram base x h)) := by
  by_contra! all
  let P := realProgram base x h
  have mass := BinCombinedMerkleCollision.mass iv 78 P (real_budget base x h)
  have one : lazyMean P FS.emptyTable
      (fun v => indicator (BinCombinedMerkleCollision.Coll iv 78 v)) = 1 := by
    calc
      _ = lazyMean P FS.emptyTable (fun _ => (1 : ℚ)) :=
        OracleProgramLawExt.lazyMean_eq_of_eval P P _ _ (fun H => by
          simp only [P,indicator,if_pos (all H)])
      _ = 1 := FS.lazyMean_const P FS.emptyTable 1
  rw [one] at mass
  have small : BinCombinedMerkleCollision.kappa 78 < 1 := by
    norm_num [BinCombinedMerkleCollision.kappa]
  exact (not_le_of_gt small) mass

theorem off_coll_leaf_root_unequal (base : Leaf) (x : Public) (h : History)
    (iv : State) (H : Bytes → State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv 78 (eval H (realProgram base x h))) :
    H (leafA base) ≠ rootValue base H := by
  intro same
  let view := eval H (realProgram base x h)
  have leftread : (leafA base,H (leafA base)) ∈ view.1 := by
    rw [show view.1 = fullLog base H x from congrArg Prod.fst (real_eval base H x h)]
    exact List.mem_append_left _ (List.mem_append_left _ (by exact List.mem_cons_self))
  have rootread : (Fixed.nodeAddress (H (leafA base)) (H (leafB base)),rootValue base H) ∈ view.1 := by
    rw [show view.1 = fullLog base H x from congrArg Prod.fst (real_eval base H x h)]
    exact List.mem_append_left _ (List.mem_append_left _ (by simp only [prefixLog,List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl))))
  rcases Round50.recorded_equal_or_collision iv 78 H view (FS.eval_consistent H _)
      (real_budget base x h H) (leafA base) (Fixed.nodeAddress (H (leafA base)) (H (leafB base)))
      leftread rootread same with eq | collision
  · exact leaf_parent_inputs_differ (left base base.label base.root) _ _ eq
  · exact clean collision

/-- The one positive witness and the WHOLE universal corrected predicate are
packaged together. History/oracle quantifiers of the predicate are unchanged.
The displayed positive witness uses empty history; the universal code theorem
also covers arbitrary planted tables and cache hits. -/
theorem joint_real_build (base : Leaf) (x : Public) (pub : SourcePublic x) (iv : State) :
    HonestRunsClassified' (code base) ∧
    ∃ H : Bytes → State,
      let v := eval H (code base () x Provenance.empty.history)
      let l := left base (H (leafA base)) (rootValue base H)
      let m := right base (H (leafB base)) (rootValue base H)
      v.2.log = v.1 ∧ v.1.length = 78 ∧
      SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧
      l.label ≠ l.root ∧
      Round49.Saved v.2.privateRun .C1 l ∧ Round49.Saved v.2.privateRun .C1 m ∧
      v.2.privateRun.eventAt 3 = some (.treeBuilt base.instanceId .C1 1 2 l.root) ∧
      .ordinary (.opening l) ∈ v.2.privateRun.events ∧
      .ordinary (.opening m) ∈ v.2.privateRun.events ∧
      ¬ BinCombinedMerkleCollision.Coll iv 78 v := by
  refine ⟨joint_satisfier base,?_⟩
  obtain ⟨H,clean⟩ := exists_off_coll base x Provenance.empty.history iv
  refine ⟨H,?_⟩
  simp only [code,if_pos pub,real_eval,Round47.replay]
  refine ⟨?_,?_,left_source base _ _,right_source base _ _,?_,run_saved_left base H x,
    run_saved_right base H x,run_marker base H x,?_,?_,?_⟩
  · have good := real_replay_log base x pub Provenance.empty.history H
    have emptyH : complete Provenance.empty.history.table H = H := by funext a; rfl
    dsimp only at good
    rw [emptyH] at good
    simpa only [code,if_pos pub,real_eval,Round47.replay] using good
  · simpa only [real_eval] using real_length base x Provenance.empty.history H
  · exact off_coll_leaf_root_unequal base x Provenance.empty.history iv H clean
  · simp only [callRun,extend,List.map_append,List.map_cons,List.map_nil]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  · simp only [callRun,extend,List.map_append,List.map_cons,List.map_nil]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  · simpa only [real_eval,Round47.replay] using clean

#print axioms real_length
#print axioms real_budget
#print axioms exists_off_coll
#print axioms off_coll_leaf_root_unequal
#print axioms joint_real_build
end AspisRR.Round87
end
