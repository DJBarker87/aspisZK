import AspisRRSalt20Replay
import AspisRRSalt18Average
import AspisRR195Family

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt20
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt6 AspisRR.RoundSalt9
open AspisRR.RoundSalt11 AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt16
open AspisRR.RoundSalt17 AspisRR.RoundSalt18
attribute [local instance] Classical.propDecidable

def observedCharge {n : Nat} (D : R3Data) (C : CampN n) (t : Fin (8 * n) → NZ)
    (z : Round56.Observation) : ℚ := charge D C t (Round56.oracle z)

theorem observedCharge_run {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ) (H : Bytes → State) :
    observedCharge D C t (run H (genR3 D (tapeOf t) C dec)) = charge D C t H := by
  apply charge_agrees_on_end_log
  intro av mem
  have consistent : ∀ q ∈ (run H (genR3 D (tapeOf t) C dec)).1, q.2 = H q.1 := by
    rw [congrArg Prod.fst (run_projection H _)]
    exact FS.eval_consistent H _
  exact (OracleProgramReplay.oracleOf_eq H _ consistent av.1
    (List.mem_map.mpr ⟨av, mem, rfl⟩)).trans (consistent av mem).symm

#print axioms observedCharge_run
end AspisRR.RoundSalt20
end
