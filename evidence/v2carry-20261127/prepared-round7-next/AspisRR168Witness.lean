import AspisRR168Join
import AspisRR163WitnessDecisionS7Core

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168.Fixed
open Round163 (counter trace_owner_bound)
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.jointLog readAll inputs sample callCode campaign indexedValue jointRun jointLog

def T (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) := (campaign seedTape) (Round158.acceptedInput D) D

theorem run_decision (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H ((campaign seedTape) f D)).2.1.2 = (eval H ((terminal seedTape) f D H)).2 := by
  simpa only [campaign,VisitTrace.experiment,adv,
    Round163CampaignS7Core.twoCallTrace,Round163CampaignS7Core.adv,
    Round154.Toy.finish_eq,firstHistory,firstTrack,afterFirst,nextHistory,secondTrack,terminal,outcome] using
    Round163WitnessDecisionS7Core.decision (sample seedTape) (callCode seedTape)
      (fun input => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
      initial probe (Round155.fallback Round155.fixedPublic) f H Round155.fixedPublic
      (sampleLog seedTape H) (sampled seedTape H) (sampled_eval seedTape H)

theorem terminal_at_gate (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) :
    (terminal seedTape) f D H = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 f := by
  simp only [terminal,outcome,if_pos gate]

theorem accepts_witness (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    (run HonestCausalSchedule.H ((T seedTape) D)).2.1.2 = true := by
  rw [T,(run_decision seedTape),(terminal_at_gate seedTape) _ _ _ (Round158.indexed_leaf_zero (base 0) 0)]
  exact Round158.acceptedInput_accepts D

/-- The old accepting oracle accepts every zero-payload leaf for arbitrary (salts seedTape). -/
theorem core_zero (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat) :
    Round163Core.indexedValue σ b HonestCausalSchedule.H n i = 0 := by
  induction n generalizing i with
  | zero =>
    rw [Round163Core.indexedValue]
    exact Round158.zero_leaf (Round84.treeTag .C1) (σ b i) 480 (by omega)
  | succ n ih => rw [Round163Core.indexedValue,ih,ih]; exact Round158.node_zero

theorem indexed_zero (seedTape : Nat → State) (b : Leaf) (n i : Nat) : (indexedValue seedTape) b HonestCausalSchedule.H n i = 0 := by
  unfold indexedValue
  exact core_zero ((saltAt seedTape) HonestCausalSchedule.H b) b n i

theorem produced_zero (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    0 ∈ Round37.produced ((T seedTape) D) Round47.drawn (eval HonestCausalSchedule.H (erase ((T seedTape) D))) := by
  rw [Round37.produced_at,T,((actual seedTape) (Round158.acceptedInput D) D HonestCausalSchedule.H).2.2]
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_cons_self,?_⟩
  rw [((tracked_source seedTape) HonestCausalSchedule.H).2.2.1]
  rw [← (indexed_zero seedTape) (base 0) 18 0]
  exact (joint_root_drawn seedTape) (base 0) HonestCausalSchedule.H 17 _ _ ((histories_agree seedTape) _).1 _

theorem reused_witness (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    Round154.reused ((T seedTape) D) coins (run HonestCausalSchedule.H ((T seedTape) D)) := by
  obtain ⟨p,parsed,root⟩ := Round158.acceptedInput_parse D
  apply reuse_join ((T seedTape) D) HonestCausalSchedule.H coins (Round158.acceptedInput D)
    ((secondTrack seedTape) HonestCausalSchedule.H).2.1 (HonestCausalSchedule.H probe)
    (Round158.indexed_leaf_zero (base 0) 0) ((actual seedTape) _ D _).2.1
    ((accepts_witness seedTape) D) (Round158.acceptedInput_new D) p parsed
  rw [root]
  exact (produced_zero seedTape) D

#print axioms run_decision
#print axioms terminal_at_gate
#print axioms accepts_witness
#print axioms core_zero
#print axioms indexed_zero
#print axioms produced_zero
#print axioms reused_witness
end AspisRR.Round168.Fixed
end
