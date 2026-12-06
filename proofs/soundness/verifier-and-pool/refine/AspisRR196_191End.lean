import AspisRR196_191Run
import AspisRR191Terminal


/-! Round 191, item 3: round 170's collision-partition consumer applied, unchanged,
to the `N`-call experiment `genN` of any interleaved campaign. The structural
premises of the consumer that are about the honest code (provider, conditional
law, source opening budget) and the sampler-read total are PROVED for every
`N` and every interleaving (`callN_provider`, `callN_law`, `callN_sourceBudget`,
`sampler_total_N`). What remains as hypotheses is exactly the list of N-call
obligations not proved this round: the honest-run classification of the visited
calls, the first-read budget, the budget on the adversary's reads in the campaign, the fresh-salt inventory, the
terminal arm and the Outside term. This theorem is CONDITIONAL on them. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open AspisRR.Round191
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round154
attribute [local instance] Classical.propDecidable

theorem RR_end_collision_partition_N {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (address : Fin (n * 262144) → Bytes)
    (coord : Fin (n * 262144) → CommitmentId × PVSim.Round23.Provenance.Tree × Nat)
    (eps_terminal eps_outside : ℚ)
    (honest : ∀ H, Round95.HonestRunsClassified (callCodeN tape) (run H (genN tape C D)).2.2.2)
    (budget : ∀ H, firstReads emptyTable (eval H (erase (genN tape C D))).1 ≤ Q)
    (advBudget : ∀ H : Bytes → State,
      ((run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.adversary)).length ≤ Q_H)
    (inventory : Round160.FreshSaltInventory (genN tape C D) (n * 262144) address coord)
    (terminal : mass (genN tape C D) (Round170.chargedTerminal D iv Q) ≤ eps_terminal)
    (outside : OutsideTarget (genN tape C D) D eps_outside) :
    weakMass (erase (genN tape C D)) ≤
      lazyMean (erase (genN tape C D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN tape C D)))) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps Q + eps_outside :=
  Round170.RR_end_collision_partition Round155.fixedPublic iv 1 (Round89.cellCount 18 + 75)
    Q Q_H (QSc n) (n * 262144) (sampleN tape) (callRunsN tape) (callCodeN tape)
    (callN_provider tape) (callN_law tape) (callN_sourceBudget tape)
    Round155.tape Round155.tape (C.toAdv 0) D coins address coord eps_terminal eps_outside
    honest budget (hash_calls_le_N tape C D Q_H advBudget) (sampler_total_N tape C D) inventory terminal outside

#print axioms RR_end_collision_partition_N
end AspisRR.Round196
end
