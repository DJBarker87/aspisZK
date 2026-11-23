import AspisRR215Ks
import AspisRR214Comp

/-! Round 215, item 2 (restatement): the composed `N`-call END bound of rounds 212 and 214 with the
FreshKS term `ksEps (traceLenN n + Q_H)` replaced by
`ksEpsZ (traceLenN n + Q_H) (Q_H + n * liveCall)`, `liveCall = 262,218`.

`RR_end_N_composed_Z` has the premises of `AspisRR.Round212.RR_end_N_composed` (query counts of the
views, `AdvBudgetN`, `RefBudget`), `RR_end_N_comp_Z` those of `AspisRR.Round214.RR_end_N_comp`
(`AdvBudgetN` and the compression budget `hcomp`). No premise is added, none is removed and no
earlier theorem is changed; the conclusion's first term is the only change.

`ksEpsZ_le_units` writes the FreshKS term with explicit constants, `2^-100` as the unit. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round215End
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
open AspisRR.Round211 AspisRR.Round214
attribute [local instance] Classical.propDecidable

theorem RR_end_N_composed_Z {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (W Q : Nat) (hb : RefBudget C D Q W) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      AspisRR.Round215.ksEpsZ (traceLenN n + Q_H) (Q_H + n * AspisRR.Round215.liveCall) +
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
  have ks := AspisRR.Round215.mean_freshKS_N_Z C D Q_H advBudget
  refine h.trans ?_
  gcongr

theorem RR_end_N_comp_Z {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (c : Nat) (hcomp : ∀ J : Bytes → State, CampComp J C 0 c) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      AspisRR.Round215.ksEpsZ (traceLenN n + Q_H) (Q_H + n * AspisRR.Round215.liveCall) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (threeTermN n (64 * QRef n c) (QRef n c) + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + AspisRR.Round206.Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 :=
  RR_end_N_composed_Z C D iv Q_H coins Qv viewBudget advBudget
    (64 * QRef n c) (QRef n c) (refBudget_of_comp C D c hcomp)

/-- The FreshKS term with explicit constants; `2^-100` is the unit. -/
theorem ksEpsZ_le_units (Q Z : Nat) :
    AspisRR.Round215.ksEpsZ Q Z ≤ BinCombinedMerkleCollision.kappa (Q+1111) +
      (((Z : ℚ) * (9063 / 320000) + 15068 / 100000 + 1 / (2:ℚ)^26 + 1 / (2:ℚ)^354) / (2:ℚ)^100) := by
  unfold AspisRR.Round215.ksEpsZ
  have h1 := AspisNumeric.capMax_le_tight
  have h2 := AspisNumeric.verifierCharge40_le_tight
  have hz : (0:ℚ) ≤ Z := Nat.cast_nonneg Z
  have h3 : (Z:ℚ) * AspisPerStep.RowStarts.capMax ≤ (Z:ℚ) * (9063 / (10000 * 2^105)) :=
    mul_le_mul_of_nonneg_left h1 hz
  have e1 : (Z:ℚ) * (9063 / (10000 * 2^105)) = (Z:ℚ) * (9063 / 320000) / (2:ℚ)^100 := by
    field_simp; ring
  have e2 : (15068 : ℚ) / (100000 * 2^100) = (15068 / 100000) / (2:ℚ)^100 := by
    field_simp
  have e3 : 1 / (2:ℚ)^126 = (1 / (2:ℚ)^26) / (2:ℚ)^100 := by
    field_simp
  have e4 : 1 / (2:ℚ)^454 = (1 / (2:ℚ)^354) / (2:ℚ)^100 := by
    field_simp
  have e5 : (((Z : ℚ) * (9063 / 320000) + 15068 / 100000 + 1 / (2:ℚ)^26 + 1 / (2:ℚ)^354) /
      (2:ℚ)^100) = (Z:ℚ) * (9063 / 320000) / (2:ℚ)^100 + (15068 / 100000) / (2:ℚ)^100 +
      (1 / (2:ℚ)^26) / (2:ℚ)^100 + (1 / (2:ℚ)^354) / (2:ℚ)^100 := by
    ring
  rw [e5, ← e3, ← e4]
  rw [e1] at h3
  rw [e2] at h2
  linarith

#print axioms RR_end_N_composed_Z
#print axioms RR_end_N_comp_Z
#print axioms ksEpsZ_le_units
end AspisRR.Round215End
end
