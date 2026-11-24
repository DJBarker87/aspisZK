import AspisRRSalt18Charge
import AspisRRSalt17Lazy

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
open AspisRR.RoundSalt11 AspisRR.RoundSalt15 AspisRR.RoundSalt18
attribute [local instance] Classical.propDecidable

/-- The charge depends only on oracle answers read by the END run. -/
theorem charge_agrees_on_end_log {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ) (H J : Bytes → State)
    (ag : ∀ e ∈ (run H (genR3 D (tapeOf t) C dec)).1, J e.1 = e.2) :
    charge D C t J = charge D C t H := by
  by_cases ht : Function.Injective t
  · simp only [charge, if_pos ht]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨post, V, split⟩ := genR3_log_split D (tapeOf t) C dec H m.val m.isLt
    have av : ∀ e ∈ (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) H C m.val).1, J e.1 = e.2 := by
      intro e he
      apply ag e
      rw [split]
      simp only [List.mem_append]
      aesop
    have asamp : ∀ e ∈ (eval H (sampleR D.P D.acc (tapeOf t) m.val 0)).1, J e.1 = e.2 := by
      intro e he
      apply ag e
      rw [split]
      simp only [List.mem_append]
      aesop
    have hv := viewS_oracle (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) H J C m.val av
    have hh := histBC_oracle (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) H J m.val C 0 Round168.Fixed.initial rfl (Nat.zero_le _) (by simpa [viewS] using av)
    have hs := eval_congr_log H J (sampleR D.P D.acc (tapeOf t) m.val 0) asamp
    have hx : hxR3 D (tapeOf t) C J m.val = hxR3 D (tapeOf t) C H m.val := by
      simp only [hxR3, hxS, hh, hs]
    have hc : cacheLogR3 D (tapeOf t) C J m.val = cacheLogR3 D (tapeOf t) C H m.val := by
      simp only [cacheLogR3, ← hv, hs]
    have hn : NodeHitCall D (tapeOf t) C J m.val = NodeHitCall D (tapeOf t) C H m.val := by
      simp only [NodeHitCall, hx, hc]
    rw [← hv, hn]
  · simp only [charge, if_neg ht]

#print axioms charge_agrees_on_end_log
end AspisRR.RoundSalt20
end
