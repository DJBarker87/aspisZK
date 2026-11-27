import AspisRR211Fresh
import AspisRRKS1End
import AspisRRSaltInventory

/-! Round 212, item 2: the composed N-call END bound.

`RR_end_N_composed` combines
* `AspisRR.Round211.RR_end_N_ref` (round 211): the chain term `threeTermN n W Q` for `FreshChainBound`,
  under the query-count premise `RefBudget C D Q W`;
* `AspisRR.RoundKS1.mean_freshKS_N` (RR-KS round 1): the mean `FreshKS` score is at most
  `ksEps (traceLenN n + Q_H)`, under `AdvBudgetN C Q_H`;
* `AspisRR.RoundSalt.fresh_salt_inventoryN` (RR-SALT round 1): the fresh-salt inventory for every
  injective tape, so the `address`, `coord` and `inventory` premises of round 207 are gone.
Premises left: `viewBudget` (query counts of the views), `advBudget` (`AdvBudgetN C Q_H`, the adversary's
query count), `RefBudget C D Q W` (query counts of the reference run) and the parameter `coins`
carried by round 207's statement (it occurs in no term of the conclusion).
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round212
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
open AspisRR.Round211
attribute [local instance] Classical.propDecidable

theorem RR_end_N_composed {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (W Q : Nat) (hb : RefBudget C D Q W) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      AspisRR.Round190.ksEps (traceLenN n + Q_H) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (threeTermN n W Q + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + AspisRR.Round206.Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 := by
  have h := AspisRR.RoundSalt.RR_end_N_of_fresh_inventory C D iv Q_H coins Qv viewBudget advBudget
    (threeTermN n W Q) (freshChainBound_of_budget C D W Q hb)
  have ks := AspisRR.RoundKS1.mean_freshKS_N C D Q_H advBudget
  linarith

#print axioms RR_end_N_composed
end AspisRR.Round212
end
