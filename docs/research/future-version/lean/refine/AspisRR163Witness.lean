import AspisRR163Views

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.jointLog readAll inputs sample callCode campaign indexedValue jointRun jointLog

def T (D : LiteralByteProtocol.Decoder) := campaign (Round158.acceptedInput D) D

theorem run_decision (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).2.1.2 = (eval H (terminal f D H)).2 := by
  rw [shape]
  simp only [run,Round97.run_seq,Round155.run_lift,sampled_eval,Round158.finish_decision]
  rfl

theorem terminal_at_gate (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) :
    terminal f D H = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 f := by
  simp only [terminal,outcome,if_pos gate]

theorem accepts_witness (D : LiteralByteProtocol.Decoder) :
    (run HonestCausalSchedule.H (T D)).2.1.2 = true := by
  rw [T,run_decision,terminal_at_gate _ _ _ (Round158.indexed_leaf_zero (base 0) 0)]
  exact Round158.acceptedInput_accepts D

/-- The old accepting oracle accepts every zero-payload leaf for arbitrary salts. -/
theorem core_zero (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat) :
    Round163Core.indexedValue σ b HonestCausalSchedule.H n i = 0 := by
  induction n generalizing i with
  | zero => exact Round158.zero_leaf (Round84.treeTag .C1) (σ b i) 480 (by omega)
  | succ n ih => rw [Round163Core.indexedValue,ih,ih]; exact Round158.node_zero

theorem indexed_zero (b : Leaf) (n i : Nat) : indexedValue b HonestCausalSchedule.H n i = 0 :=
  core_zero (saltAt HonestCausalSchedule.H b) b n i

theorem produced_zero (D : LiteralByteProtocol.Decoder) :
    0 ∈ Round37.produced (T D) Round47.drawn (eval HonestCausalSchedule.H (erase (T D))) := by
  rw [Round37.produced_at,T,(actual (Round158.acceptedInput D) D HonestCausalSchedule.H).2.2]
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_cons_self,?_⟩
  rw [(tracked_source HonestCausalSchedule.H).2.2.1]
  rw [← indexed_zero (base 0) 18 0]
  exact joint_root_drawn (base 0) HonestCausalSchedule.H 17 _ _ (histories_agree _).1 _

theorem reused_witness (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    Round154.reused (T D) coins (run HonestCausalSchedule.H (T D)) := by
  have gate : HonestCausalSchedule.H probe = 0 := Round158.indexed_leaf_zero (base 0) 0
  have forgery : (run HonestCausalSchedule.H (T D)).2.1.1.forgery = Round158.acceptedInput D := by
    rw [T,(actual _ D _).2.1]
    simp only [outcome,if_pos gate]
  obtain ⟨p,parsed,root⟩ := Round158.acceptedInput_parse D
  unfold Round154.reused
  refine ⟨accepts_witness D,?_,p,?_,1,by omega,?_⟩
  · rw [NewStatement,forgery,T,(actual _ D _).2.1]
    simp only [outcome,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨Round158.acceptedInput_new D,Round158.acceptedInput_new D⟩
  · rw [forgery]; exact parsed
  · rw [root,run_projection]
    exact produced_zero D

#print axioms run_decision
#print axioms terminal_at_gate
#print axioms accepts_witness
#print axioms core_zero
#print axioms indexed_zero
#print axioms produced_zero
#print axioms reused_witness
end AspisRR.Round163
end
