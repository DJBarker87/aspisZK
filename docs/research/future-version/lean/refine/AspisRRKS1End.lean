import AspisRRKS1Prover

/-! RR-KS round 1, item 3: round 207's `RR_end_N_of_fresh` with the FreshKS term replaced by
the knowledge-soundness endpoint at the `N`-call trace length.  Every other premise
(`viewBudget`, `advBudget`, the fresh-salt inventory, `FreshChainBound`) is kept. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS1
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round186 AspisRR.Round190 AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round204 AspisRR.Round205 AspisRR.Round206 AspisRR.Round207
open Round154
attribute [local instance] Classical.propDecidable

theorem RR_end_N_ks {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (address : (Fin n → State) → Fin (n * 262144) → Bytes)
    (coord : (Fin n → State) → Fin (n * 262144) →
      CommitmentId × PVSim.Round23.Provenance.Tree × Nat)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (inventory : ∀ t : Fin n → State, Function.Injective t →
      Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (address t) (coord t))
    (eps : ℚ) (fresh : FreshChainBound C D eps) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      ksEps (traceLenN n + Q_H) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (eps + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 := by
  have h := RR_end_N_of_fresh C D iv Q_H coins address coord Qv viewBudget advBudget inventory
    eps fresh
  have ks := mean_freshKS_N C D Q_H advBudget
  linarith

#print axioms RR_end_N_ks
end AspisRR.RoundKS1
end
