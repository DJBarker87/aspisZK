import AspisCampaignRound7Bound
import AspisCampaignTerminalRowLaw
import AspisCampaignNonRowCaps

/-! Round 7. Explicit composed statement and actual lazy-follow row law.
These are model theorems. No emitted entrypoint refinement is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Round7
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1 AspisCampaign AspisCampaign.Terminal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable

/-- A real shared lazy trace may supply arbitrary future answers and stop on
rejection. Following the actual completion to a bad output at row i still
costs at most c, c, 21c, or zero, respectively. No conditioning on success. -/
theorem terminal_first_read_row_mass {A : Type} (q : Program Bytes State A)
    (row : Nat) (a : Bytes) (T : Table Bytes State) own pend g
    (ha : TerminalAddress a)
    (hd : AspisRows40.FinalStarts.decFinal a T = some (own,pend,g)) :
    lazyMean q T (fun v => indicator (∃ out,
      bfollow g v.1 own pend T = some out ∧ out.1.round = row ∧
        AspisCharge40.classifier40 AspisOneTx.decodePairS out.1 out.2.1 T out.2.2)) ≤
      rowAtomCap row :=
  (chainB g (fun out => out.1.round = row ∧
    AspisCharge40.classifier40 AspisOneTx.decodePairS out.1 out.2.1 T out.2.2)
      q T own pend).trans (decFinal_terminal_row_le row a T own pend g ha hd)

theorem rhs_explicit (Q k : Nat) : candidateRhs Q k =
    BinCombinedMerkleCollision.kappa (Q+1111*k) +
      (Q:ℚ)*AspisPerStep.RowStarts.capMax +
      (k:ℚ)*(AspisRowStarts40.verifierCharge40 + 975*(21*circleCeiling) +
        1/(2:ℚ)^126 + 1/(2:ℚ)^454) := by
  unfold candidateRhs Numeric.rhs terminalEnvelope
  ring

/-- Complete quantified model campaign statement. For work above 2^100 the
probability cap, rather than the quadratic RHS alone, proves the metric. -/
theorem campaign (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q_tot k : Nat) (budget : Budget D s Q_tot k) :
    failureProbability D s k ≤ min 1
      (BinCombinedMerkleCollision.kappa (Q_tot+1111*k) +
        (Q_tot:ℚ)*AspisPerStep.RowStarts.capMax +
        (k:ℚ)*(AspisRowStarts40.verifierCharge40 + 975*(21*circleCeiling) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454)) ∧
    min 1 (BinCombinedMerkleCollision.kappa (Q_tot+1111*k) +
        (Q_tot:ℚ)*AspisPerStep.RowStarts.capMax +
        (k:ℚ)*(AspisRowStarts40.verifierCharge40 + 975*(21*circleCeiling) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454)) ≤ ((Q_tot:ℚ)+(k:ℚ))/(2:ℚ)^100 ∧
    failureProbability D s k ≤ 1 := by
  rw [← rhs_explicit]
  exact failureProbability_100bit D s Q_tot k budget

/-- The uncapped RHS has the advertised work bound on the exact small-work
range used in the proof. Above it, use the probability cap in campaign. -/
theorem rhs_range (Q_tot k : Nat) (h : Q_tot+k ≤ 2^100) :
    BinCombinedMerkleCollision.kappa (Q_tot+1111*k) +
      (Q_tot:ℚ)*AspisPerStep.RowStarts.capMax +
      (k:ℚ)*(AspisRowStarts40.verifierCharge40 + 975*(21*circleCeiling) +
        1/(2:ℚ)^126 + 1/(2:ℚ)^454) ≤ ((Q_tot:ℚ)+(k:ℚ))/(2:ℚ)^100 := by
  rw [← rhs_explicit]
  exact candidate_le_work_small Q_tot k h

#check @terminal_first_read_row_mass
#check @campaign
#check @rhs_range
#print axioms terminal_first_read_row_mass
#print axioms rhs_explicit
#print axioms campaign
#print axioms rhs_range
end AspisCampaign.Round7
end
