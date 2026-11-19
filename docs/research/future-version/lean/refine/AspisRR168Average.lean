import AspisRR168Terminal
import AspisRR165TerminalAverage

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] T campaign Fixed.campaign Fixed.callCode Fixed.sample
  Fixed.inputs Fixed.readAll Round154.mass Round104.materialize

/-- END after the honest private tape draw; the outside target is also averaged
on exactly that experiment, rather than assumed separately for each tape. -/
theorem average_END (D : LiteralByteProtocol.Decoder) (extractorCoins : HonestIdeal.Coins)
    (eps_outside : ℚ)
    (outside : AverageOutsideTarget (fun coins => T coins D) D eps_outside) :
    mean (fun coins : Fin coinCount => weakMass (erase (T coins D))) ≤
      mean (fun coins : Fin coinCount => lazyMean (erase (T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T coins D))))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Fixed.N 0 1 Fixed.Q + 6*1574126^2/(256^32:ℚ) +
      (Nat.choose 524288 2:ℚ)/(256^32:ℚ) + eps_outside := by
  have hh := fun coins => honest coins (Round158.acceptedInput D) D
  have hb := fun coins => budget coins (Round158.acceptedInput D) D
  have hq := fun coins => hashBudget coins (Round158.acceptedInput D) D
  have hs := fun coins => samplerTotal coins (Round158.acceptedInput D) D
  have hm := average_terminal_target D
  have hi := fun coins => fresh_inventory coins (Round158.acceptedInput D) D
  simp only [T,campaign,Fixed.initial] at hh hb hq hs hm hi outside
  have result := Round165.TerminalOnly.RR_end_average_collision_duplicate_reuse
    Round155.fixedPublic 0 coinCount (Round89.cellCount 18+75) Fixed.Q 1 Fixed.Q_S Fixed.N
    sample runs code provider conditionalLaw sourceBudget
    (fun coins _ => coins) (fun coins _ => coins) (Fixed.adv (Round158.acceptedInput D)) D extractorCoins
    address (fun _ => Fixed.coord) (terminalEps Fixed.N 0 1 Fixed.Q) eps_outside
    hh hb hq hs hm outside hi
  simpa only [T,campaign,Fixed.initial,Round159.collisionEps_formula,
    Round160.duplicateEps_formula,Fixed.numerical_Q,
    show 1+Fixed.Q_S+1111=525402 from rfl,Nat.cast_ofNat] using result

#print axioms average_END
end AspisRR.Round168
end
