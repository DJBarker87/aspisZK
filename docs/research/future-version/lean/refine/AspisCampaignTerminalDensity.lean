import AspisCampaignTerminalClassifier
import AspisNumeric

/-! Round 6: independent row laws for terminal-length current messages.
This file does not transport those laws through decFinal or the read schedule. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.R572SequentialWordMass
attribute [local instance] Classical.propDecidable

theorem circleCeiling_eq : circleCeiling =
    5444517880876220229045745149051146347265 / (2:ℚ)^256 := by
  norm_num [circleCeiling, atomCeiling, AspisV8R15.ExactTowerBase.P]

theorem circleCeiling_le_pair : circleCeiling ≤ AspisRowDensity.QM31.capPair := by
  rw [circleCeiling_eq, AspisRowDensity.QM31.capPair_eq]
  norm_num

theorem capPair_eq_ceiling : AspisRowDensity.QM31.capPair = 21*circleCeiling := by
  rw [circleCeiling_eq, AspisRowDensity.QM31.capPair_eq]
  ring

theorem bad0_mean_le :
    mean (fun s : State => indicator
      (LiteralCircleDensity.bad0 (SelectedChallengeMap.sigma 25 s))) ≤ circleCeiling := by
  have hv (s : State) : LiteralCircleDensity.bad0 (SelectedChallengeMap.sigma 25 s) ↔
      R0P.SemSource.qm31Sample s = R0P.SemSource.circleFallbackParameter1 := by
    simpa only [LiteralCircleDensity.bad0, SelectedChallengeMap.first_circle_view] using
      R0P.SemSource.circleSample0_bad_iff s
  rw [mean_congr (fun s => indicator_iff (hv s))]
  exact qm31_atom_le _

theorem bad1_mean_le (P : LiteralTranscript.Prefix) :
    mean (fun s : State => indicator
      (LiteralCircleEvents.bad1 P (SelectedChallengeMap.sigma 26 s))) ≤ circleCeiling := by
  cases hr : LiteralChallengeRead.ordinaryAt P.rounds 25 with
  | none => simpa [LiteralCircleEvents.bad1, hr, mean_const, indicator_false] using circleCeiling_nonneg
  | some z =>
    let z0 := R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf z)
    by_cases hz : z0 = R0P.SemSource.circleFallback1
    · simpa [LiteralCircleEvents.bad1, hr, LiteralCircleDensity.bad1, z0, hz,
        mean_const, indicator_false] using circleCeiling_nonneg
    · have he (s : State) : LiteralCircleEvents.bad1 P (SelectedChallengeMap.sigma 26 s) ↔
          R0P.SemSource.circleBad1Pred z0 (R0P.SemSource.qm31Sample s) := by
        simp only [LiteralCircleEvents.bad1, hr, LiteralCircleDensity.bad1]
        rw [(SelectedChallengeMap.circle_parameter_rows s).2]
        exact and_iff_right hz
      rw [mean_congr (fun s => indicator_iff (he s))]
      exact circle1_mass_le z0 hz

def rowAtomCap (i : Nat) : ℚ :=
  if i = 25 ∨ i = 26 then circleCeiling else if i = 32 then 21*circleCeiling else 0

theorem rowAtomCap_le_pair (i : Nat) : rowAtomCap i ≤ AspisRowDensity.QM31.capPair := by
  unfold rowAtomCap
  rw [capPair_eq_ceiling]
  split_ifs <;> nlinarith [circleCeiling_nonneg]

/-- Explicit row bounds: rows 25/26 one atom, row 32 at most 21 atoms,
every other row zero. These bounds hold for any fixed literal prefix. -/
theorem independent_row_bound (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (h : MerkleMessage m) :
    independentMean (LiteralTranscript.samp P.round P m).toProgram
      (fun v => indicator (AspisAcceptance.bad AspisOneTx.decodePairS P m v.2)) ≤
        rowAtomCap P.round := by
  by_cases h25 : P.round = 25
  · have hd := LiteralOrdinaryDensity.density P m LiteralCircleDensity.bad0 circleCeiling
      (by omega) circleCeiling_nonneg (by simpa only [h25] using bad0_mean_le)
    simpa [AspisAcceptance.bad, LiteralClassifier.bad, h25, rowAtomCap] using hd
  · by_cases h26 : P.round = 26
    · have hd := LiteralOrdinaryDensity.density P m (LiteralCircleEvents.bad1 P) circleCeiling
        (by omega) circleCeiling_nonneg (by simpa only [h26] using bad1_mean_le P)
      simpa [AspisAcceptance.bad, LiteralClassifier.bad, h26, rowAtomCap] using hd
    · by_cases h32 : P.round = 32
      · have hd := AspisPairResidual.Row32.row32_pair_density P m h32
        rw [← AspisRowDensity.QM31.capPair_eq_rhoCap, capPair_eq_ceiling] at hd
        simpa [AspisAcceptance.bad, h32, rowAtomCap] using hd
      · have he (c : LiteralTranscript.Challenge) :
            ¬ AspisAcceptance.bad AspisOneTx.decodePairS P m c := by
          intro hb
          rcases classifier_support P m h c hb with hh | hh | hh <;> contradiction
        simp only [he, indicator_false, independentMean_const]
        simp [rowAtomCap, h25, h26, h32]

#print axioms circleCeiling_eq
#print axioms capPair_eq_ceiling
#print axioms bad0_mean_le
#print axioms bad1_mean_le
#print axioms rowAtomCap_le_pair
#print axioms independent_row_bound
end AspisCampaign.Terminal
end
