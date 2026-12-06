import AspisRR317Mismatch
import AspisRRKSC5Final
import AspisRR224Routes

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round317
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisRR.RoundKSC3 AspisRR.RoundKSW4 AspisRR.RoundKS14
open AspisRR.Round216 AspisRR.Round223
attribute [local instance] Classical.propDecidable

/-- Inertness transfers to the final decoder by its proved success-domain equality. -/
theorem NodeInert_NodeDec (L : List (Bytes × State)) (hI : NodeInert L)
    (a : Bytes) (ha : NodeAddr L a) (T : Table Bytes State)
    (hT : ∀ b w, T b = some w → (b,w) ∈ L) : NodeDec a T = none := by
  change NodeDecOf AspisRR.RoundKS23.node a T = none
  rw [NodeDecOf_eq]
  exact (decoder_domain (AspisRR.RoundKS95.choose AspisRR.RoundKS23.node) a T).mpr
    (hI a ha T hT)

/-- The generic Ev mass bound applies to the actual separated recorded campaign. -/
theorem mu_ev_campaign (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q : Nat)
    (readBudget : ∀ H : Bytes → State,
      RoundKS4.advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q) :
    lazyMean (campOrigins D A k [] []) emptyTable (fun v => indicator (Ev v.1)) ≤
      shiftEps (Q + k*1111) := by
  have hb := budget_of_adv_nodeC D (eraseAdv A) k Q readBudget
  have hq : ∀ H : Bytes → State,
      firstReads emptyTable (eval H (campOrigins D A k [] [])).1 ≤ Q + k*1111 := by
    intro H
    have hp := congrArg Prod.fst (campOrigins_projection D A H k [] [])
    rw [hp]
    exact (AspisRec40.CallBudget.firstReads_le_length _ _).trans (hb H)
  have he := Ev_mass (Q+k*1111) (campOrigins D A k [] []) hq
  rwa [shiftEps_state] at he

/-- Exact expression of the Ev envelope in units of 2^-100. -/
theorem shiftEps_units (B : Nat) :
    shiftEps B = ((257 * (B:ℚ)^2) / (2:ℚ)^156) / (2:ℚ)^100 := by
  unfold shiftEps
  norm_num only [show (256:ℚ)^32 = (2:ℚ)^256 by norm_num]
  ring

#print axioms NodeInert_NodeDec
#print axioms mu_ev_campaign
#print axioms shiftEps_units
end AspisRR.Round317
end
