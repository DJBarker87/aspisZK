import AspisRR163Join
import AspisRR163WitnessDecisionS7Core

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
  simpa only [campaign,VisitTrace.experiment,adv,
    Round163CampaignS7Core.twoCallTrace,Round163CampaignS7Core.adv,
    Round154.Toy.finish_eq,firstHistory,firstTrack,afterFirst,nextHistory,secondTrack,
    terminal,outcome] using
    Round163WitnessDecisionS7Core.decision sample callCode
      (fun input => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
      initial probe (Round155.fallback Round155.fixedPublic) f H Round155.fixedPublic
      (sampleLog H) (sampled H) (sampled_eval H)

#check run_decision

theorem terminal_at_gate (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) :
    terminal f D H = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 f := by
  simp only [terminal,outcome,if_pos gate]

#check terminal_at_gate

theorem accepts_witness (D : LiteralByteProtocol.Decoder) :
    (run HonestCausalSchedule.H (T D)).2.1.2 = true := by
  rw [T,run_decision,terminal_at_gate _ _ _ (Round158.indexed_leaf_zero (base 0) 0)]
  exact Round158.acceptedInput_accepts D

#check accepts_witness

/-- The old accepting oracle accepts every zero-payload leaf for arbitrary salts. -/
theorem core_zero (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat) :
    Round163Core.indexedValue σ b HonestCausalSchedule.H n i = 0 := by
  induction n generalizing i with
  | zero =>
    rw [Round163Core.indexedValue]
    exact Round158.zero_leaf (Round84.treeTag .C1) (σ b i) 480 (by omega)
  | succ n ih => rw [Round163Core.indexedValue,ih,ih]; exact Round158.node_zero

#check core_zero

theorem indexed_zero (b : Leaf) (n i : Nat) : indexedValue b HonestCausalSchedule.H n i = 0 := by
  unfold indexedValue
  exact core_zero (saltAt HonestCausalSchedule.H b) b n i

#check indexed_zero

theorem produced_zero (D : LiteralByteProtocol.Decoder) :
    0 ∈ Round37.produced (T D) Round47.drawn (eval HonestCausalSchedule.H (erase (T D))) := by
  rw [Round37.produced_at,T,(actual (Round158.acceptedInput D) D HonestCausalSchedule.H).2.2]
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_cons_self,?_⟩
  rw [(tracked_source HonestCausalSchedule.H).2.2.1]
  rw [← indexed_zero (base 0) 18 0]
  exact joint_root_drawn (base 0) HonestCausalSchedule.H 17 _ _ (histories_agree _).1 _

#check produced_zero

theorem reused_witness (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    Round154.reused (T D) coins (run HonestCausalSchedule.H (T D)) := by
  obtain ⟨p,parsed,root⟩ := Round158.acceptedInput_parse D
  apply reuse_join (T D) HonestCausalSchedule.H coins (Round158.acceptedInput D)
    (secondTrack HonestCausalSchedule.H).2.1 (HonestCausalSchedule.H probe)
    (Round158.indexed_leaf_zero (base 0) 0) (actual _ D _).2.1
    (accepts_witness D) (Round158.acceptedInput_new D) p parsed
  rw [root]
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
