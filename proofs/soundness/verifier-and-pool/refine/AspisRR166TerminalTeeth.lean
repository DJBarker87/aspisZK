import AspisRR165TerminalEnd
import AspisRR164Teeth

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round166
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163.sample Round163.inputs Round163.readAll Round163.callCode

/-- Terminal-arm target on the exact accepting fresh-salt satisfier. The
existing probe gate gives this instance-specific proof, without transport. -/
theorem satisfier_terminal_target (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass (Round163.T D) (Round164.TerminalArm D) ∧
    mass (Round163.T D) (Round164.TerminalArm D) ≤
      6 * 1574126^2 / (256^32 : ℚ) ∧
    Round165.TerminalOnly.TerminalMissingTarget (Round163.T D) D
      (Round164.missingEps 524288 0 1) := by
  have included : mass (Round163.T D) (Round164.TerminalArm D) ≤
      mass (Round163.T D) (Round64.MissingLabelSHA2 D) :=
    Round163.mass_inclusion _ _ _ (fun _ arm => Or.inr arm)
  have prior := Round164.satisfier_missing D
  exact ⟨Round158.mass_nonnegative _ _,included.trans prior.2.1,
    (included.trans prior.2.1).trans prior.2.2.1.le⟩

theorem satisfier_terminal_eps_lt_one : Round164.missingEps 524288 0 1 < 1 := by
  norm_num [Round164.missingEps,Round133.C_V_value]

/-- One epsilon remains on the round163 instance. This is not a general
campaign terminal bound: its terminal target is discharged by the probe gate. -/
theorem satisfier_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins)
    (eps_outside : ℚ) (outside : OutsideTarget (Round163.T D) D eps_outside) :
    weakMass (erase (Round163.T D)) ≤
      lazyMean (erase (Round163.T D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round163.T D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round164.missingEps 524288 0 1 + 6*1574126^2/(256^32 : ℚ) +
      (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + eps_outside := by
  have result := Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse
    Round155.fixedPublic 0 1 (Round89.cellCount 18+75) Round163.Q 1 Round163.Q_S
    Round163.N Round163.sample Round163.callRuns Round163.callCode
    Round163.call_provider Round163.call_law Round163.call_sourceBudget
    Round155.tape Round155.tape (Round163.adv (Round158.acceptedInput D)) D coins
    Round163.address Round163.coord (Round164.missingEps 524288 0 1) eps_outside
    (Round163.honest (Round158.acceptedInput D) D)
    (Round163.budget (Round158.acceptedInput D) D)
    (fun H => (Round163.hashBudget (Round158.acceptedInput D) D H).2)
    (Round163.samplerTotal (Round158.acceptedInput D) D)
    (satisfier_terminal_target D).2.2
    (Round163.fresh_inventory (Round158.acceptedInput D) D) outside
  simpa only [Round163.T,Round163.campaign,Round163.initial,
    Round159.collisionEps_formula,Round160.duplicateEps_formula,Round163.numerical_Q,
    show 1+Round163.Q_S+1111=525402 from rfl,Nat.cast_ofNat] using result

#print axioms satisfier_terminal_target
#print axioms satisfier_terminal_eps_lt_one
#print axioms satisfier_END
end AspisRR.Round166
end
