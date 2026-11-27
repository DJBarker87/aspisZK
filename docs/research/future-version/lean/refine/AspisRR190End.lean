import AspisRR190Match
import AspisRR188Instance

/-! Round 190, step 5: the averaged END bound with the FreshKS term replaced by the
model knowledge-soundness endpoint's explicit expression. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round190
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4

theorem pairBudget_value : Round168.Fixed.Q - 1112 = 1573014 := by
  rw [Round168.Fixed.numerical_Q]

/-- Round 189's closed averaged END bound with the FreshKS mass replaced by
`ksEps (1573014 + Q_H)`: every term explicit. -/
theorem average_END_explicit (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) (C_H Q_H Q : Nat)
    (hash : ∀ l r H, Round187.compSum (eval H (post l r)).1 ≤ C_H)
    (count : ∀ l r H, (eval H (post l r)).1.length ≤ Q_H)
    (budget : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix post D))).1 ≤ Q)
    (extractorCoins : HonestIdeal.Coins) :
    mean (fun coins => weakMass (erase (Round188.gen coins post D))) ≤
      ksEps (1573014 + Q_H) +
      ((Q_H + 524290 + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm (64 * (C_H + Round133.C_V)) Q +
      6*(Q:ℚ)^2/(256^32:ℚ) := by
  have closed := Round189.average_END_arbitrary_closed post D iv C_H Q_H Q hash count budget
    extractorCoins
  have hpt : ∀ coins : Fin Round168.coinCount,
      lazyMean (erase (Round188.gen coins post D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round188.gen coins post D)))) ≤
      ksEps (1573014 + Q_H) := by
    intro coins
    have h := freshKS_mass_ks_noscan coins post D Q_H count
    rw [pairBudget_value] at h
    exact h
  have ks : mean (fun coins => lazyMean (erase (Round188.gen coins post D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round188.gen coins post D))))) ≤
      ksEps (1573014 + Q_H) :=
    (mean_mono hpt).trans (le_of_eq (mean_const _))
  linarith

theorem average_END_explicit_compression
    (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) (C_H Q : Nat)
    (hash : ∀ l r H, Round187.compSum (eval H (post l r)).1 ≤ C_H)
    (budget : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix post D))).1 ≤ Q)
    (extractorCoins : HonestIdeal.Coins) :
    mean (fun coins => weakMass (erase (Round188.gen coins post D))) ≤
      ksEps (1573014 + C_H) +
      ((C_H + 524290 + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm (64 * (C_H + Round133.C_V)) Q +
      6*(Q:ℚ)^2/(256^32:ℚ) :=
  average_END_explicit post D iv C_H C_H Q hash (Round188.count_le_of_hash post C_H hash)
    budget extractorCoins

#print axioms pairBudget_value
#print axioms average_END_explicit
#print axioms average_END_explicit_compression
end AspisRR.Round190
end
