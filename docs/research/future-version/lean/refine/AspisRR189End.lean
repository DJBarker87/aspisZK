import AspisRR189Outside

/-! Round 189, item 2: `OutsideTarget` is discharged with `eps_outside = 0` for
every coin value and every continuation, and the averaged END theorem of round
188 loses its last epsilon. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round189
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.indexedLog Round163Core.indexedBuild
  Round168.Fixed.readAll Round168.Fixed.inputs Round168.Fixed.sample Round168.Fixed.callCode
  Round168.Fixed.campaign Round168.campaign Round188.genFixed Round188.gen

/-- Generic in the trace: an event that never occurs has mass zero. -/
theorem mass_zero_of_never (T : Trace SRun (Outcome × Bool))
    (E : Round56.Observation → Prop) (never : ∀ H, ¬ E (run H T)) :
    Round154.mass T E ≤ 0 := by
  unfold Round154.mass
  calc _ ≤ lazyMean (Round104.materialize T) emptyTable (fun _ => (0:ℚ)) := by
        apply OracleProgramLawExt.lazyMean_le_of_eval
        intro H
        rw [Round104.materialize_eval]
        simp only [never H,ite_false,le_refl]
    _ = 0 := lazyMean_const _ _ _

/-- OutsideTarget with `eps_outside = 0`, for every coin value and continuation. -/
theorem outside_target_zero (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder) :
    Round154.OutsideTarget (Round188.gen coins post D) D 0 := by
  unfold Round154.OutsideTarget
  rw [Round188.gen_eq]
  exact mass_zero_of_never _ _ (not_outside2 _ post D)

/-- Round 188's averaged END theorem with `OutsideTarget` discharged: no epsilon
remains. -/
theorem average_END_arbitrary_closed (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) (C_H Q_H Q : Nat)
    (hash : ∀ l r H, Round187.compSum (eval H (post l r)).1 ≤ C_H)
    (count : ∀ l r H, (eval H (post l r)).1.length ≤ Q_H)
    (budget : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix post D))).1 ≤ Q)
    (extractorCoins : HonestIdeal.Coins) :
    mean (fun coins => weakMass (erase (Round188.gen coins post D))) ≤
      mean (fun coins => lazyMean (erase (Round188.gen coins post D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round188.gen coins post D))))) +
      ((Q_H + 524290 + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm (64 * (C_H + Round133.C_V)) Q +
      6*(Q:ℚ)^2/(256^32:ℚ) := by
  have bound := Round188.average_END_arbitrary post D iv C_H Q_H Q hash count budget
    extractorCoins 0 (fun coins => outside_target_zero coins post D)
  linarith

/-- With only the compression budget: `Q_H = C_H`. -/
theorem average_END_arbitrary_closed_compression
    (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) (C_H Q : Nat)
    (hash : ∀ l r H, Round187.compSum (eval H (post l r)).1 ≤ C_H)
    (budget : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix post D))).1 ≤ Q)
    (extractorCoins : HonestIdeal.Coins) :
    mean (fun coins => weakMass (erase (Round188.gen coins post D))) ≤
      mean (fun coins => lazyMean (erase (Round188.gen coins post D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round188.gen coins post D))))) +
      ((C_H + 524290 + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm (64 * (C_H + Round133.C_V)) Q +
      6*(Q:ℚ)^2/(256^32:ℚ) :=
  average_END_arbitrary_closed post D iv C_H C_H Q hash
    (Round188.count_le_of_hash post C_H hash) budget extractorCoins

#print axioms mass_zero_of_never
#print axioms outside_target_zero
#print axioms average_END_arbitrary_closed
#print axioms average_END_arbitrary_closed_compression
end AspisRR.Round189
end
