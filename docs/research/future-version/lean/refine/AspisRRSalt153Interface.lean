import AspisRRSalt145End
import AspisRR325Residuals

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt153
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt46 AspisRR.RoundSalt145
attribute [local instance] Classical.propDecidable

/-- INTERFACE TARGET ONLY, not a theorem and not an assumption of a result.
For fixed honest-code data and a proposed instrumented trace, the other lane
must supply the exact ordered-END replay, the scalar terminal-only residual
estimate, and the terminal consumer. All three are conclusions of this Prop.
In particular replay and the residual estimate are not structure fields or
premises passed to the consumer. Instance obligations remain to be proved for
the honest data before this target can be inhabited. -/
def OrderedTerminalConsumer {Private : Type} {n : Nat} (D : OrderedData Private)
    (seeds : Fin (8*n) → NZ) (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (T : Trace SRun (Outcome × Bool)) (iv : State) (Q Q_H Q_S : Nat)
    (coins : HonestIdeal.Coins) : Prop :=
  (∀ H, eval H (erase T) = eval H (orderedEnd D seeds C dec)) ∧
  (Round154.mass T (Round325.acceptedResidual nodeC dec (RoundSalt68.terminal nodeC)
      iv Q T coins) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22)) ∧
  (∀ eps_terminal eps_collision eps_duplicate eps_outside : ℚ,
    Round325.TerminalMissingTarget nodeC T dec (RoundSalt68.terminal nodeC) eps_terminal →
    Round154.mass T (Round325.Semantics.Collision iv Q) ≤ eps_collision →
    Round154.mass T Round67.DuplicateHonestLeaf ≤ eps_duplicate →
    Round154.mass T (Round325.Semantics.Outside2 nodeC dec) ≤ eps_outside →
    Round325.weakMass nodeC (orderedEnd D seeds C dec) ≤
      lazyMean (orderedEnd D seeds C dec) emptyTable
        (fun r => mean (fun c : HonestIdeal.Coins =>
          if Round325.FreshKS nodeC (Round321.own nodeC T) r c then (1:ℚ) else 0)) +
      ((Q_H + Q_S + 1111 : Nat) : ℚ) *
        ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + eps_collision + eps_duplicate + eps_outside)

#print axioms OrderedTerminalConsumer
end AspisRR.RoundSalt153
end
