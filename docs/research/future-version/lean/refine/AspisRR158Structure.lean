import AspisRR158Budgets

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round158
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Changed terminal suffixes preserve every actual honest save. -/
theorem saves_same (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (t : Tree) (l : Leaf) :
    Round67.HonestSave (run H (campaign input D)).2.2.2 t l ↔
      Round67.HonestSave (run H (Round157.campaign D)).2.2.2 t l := by
  rw [(actual input D H).2.2,(Round157.actual D H).2.2]
  simp only [Round67.HonestSave,List.mem_cons,List.mem_singleton,exists_eq_or_imp]

theorem no_duplicate (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ¬ Round67.DuplicateHonestLeaf (run H (campaign input D)) := by
  rintro ⟨t,u,l,m,sl,sm,different,address⟩
  exact Round157.no_duplicate D H ⟨t,u,l,m,(saves_same input D H t l).mp sl,
    (saves_same input D H u m).mp sm,different,address⟩

theorem zero_mass (P : Trace SRun (Outcome × Bool)) (E : Round56.Observation → Prop)
    (never : ∀ H, ¬ E (run H P)) : Round154.mass P E = 0 := by
  unfold Round154.mass
  calc
    _ = lazyMean (Round104.materialize P) emptyTable (fun _ => (0:ℚ)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      rw [Round104.materialize_eval]
      simp only [if_neg (never H)]
    _ = 0 := FS.lazyMean_const _ _ _

theorem duplicate_mass (input : Input) (D : LiteralByteProtocol.Decoder) :
    Round154.mass (campaign input D) Round67.DuplicateHonestLeaf = 0 :=
  zero_mass _ _ (no_duplicate input D)

theorem off_gate_cuts (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (off : H probe ≠ 0) :
    Round72.cuts H (campaign input D) [] [] = Round72.cuts H (Round157.campaign D) [] [] := by
  rw [shape,Round157.shape]
  simp only [Round157.cuts_lift_seq,Round72.cuts,Round97.run_seq,Round155.run_lift,
    run,outcome,if_neg off,Round157.outcome]

/-- The same selected saving-owner cut remains an actual cut of the extension. -/
theorem selected_cut (input : Input) (D : LiteralByteProtocol.Decoder) :
    ∃ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign input D) [] [])[j]? = some cut ∧
      cut.origin = .verifier ∧ Round110.selector (Round105.prefixOfCut cut) = some s ∧
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 = 1 := by
  have small : BinCombinedMerkleCollision.kappa (2*Round89.cellCount 18+1264) < 1 := by
    rw [Round155.count18]
    norm_num [BinCombinedMerkleCollision.kappa]
  obtain ⟨H,clean⟩ := Round89.program_off_coll (erase (Round157.campaign D)) (0:State)
    (2*Round89.cellCount 18+1264) (Round157.budget D) small
  have read : Read (eval H (erase (Round157.campaign D))).1 probe := by
    rw [← run_projection,(Round157.actual D H).1]
    apply List.mem_map.mpr
    exact ⟨(probe,H probe),List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))),rfl⟩
  have off := (AllAddressCollisionTrace.outside_at_read (0:State) BinRawByteCollisionTargets.pred H
    (eval H (erase (Round157.campaign D))).1 (2*Round89.cellCount 18+1264)
    (FS.eval_consistent H _) (Round157.budget D H) clean probe read).1
  obtain ⟨cut,mem,addr,fresh⟩ := Round157.fresh_cut H (Round157.outcome (secondTrack H).2.1)
    (Round157.terminal D H) (Round157.prefixLog H) (run H (Round157.campaign D)).2.2.2
    (Round157.queryAddress H) (Round157.query_read D H) (Round157.prefix_fresh D H 0 clean)
  have facts := Round157.terminal_cut D H cut mem
  obtain ⟨s,chosen⟩ := Round157.eligible_cut D H 0 clean cut mem addr fresh
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp facts.1
  refine ⟨H,j,cut,s,?_,facts.2.1,chosen,
    Round157.selected_k_one D H cut s facts.1 facts.2.2.1 chosen⟩
  rw [off_gate_cuts input D H off]
  exact hit

#print axioms saves_same
#print axioms no_duplicate
#print axioms zero_mass
#print axioms duplicate_mass
#print axioms off_gate_cuts
#print axioms selected_cut
end AspisRR.Round158
end
