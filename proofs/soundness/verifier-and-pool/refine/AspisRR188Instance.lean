import AspisRR188End

/-! Round 188: round 168's fixture campaign is the instance
`post = fixedPost f` of the arbitrary-continuation campaign. Round 187's two
fixture END statements are recovered as corollaries of the general ones, with
`C_H = 9` (the 514-byte probe read), `Q_H = 1` and `Q = Fixed.Q`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round188
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable

/-- Round 168's continuation: read the probe once, submit `f` or the fallback. -/
def fixedPost (f : Input) : Reply → Reply → Program Bytes State Input :=
  fun _ r => .ask Round168.Fixed.probe fun v =>
    .done (if v = 0 then f else r.getD (Round155.fallback Round155.fixedPublic))

theorem fixedPost_campaign (tape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) :
    Round168.Fixed.campaign tape f D = genFixed tape (fixedPost f) D := rfl

theorem fixedPost_operational (coins : Fin Round168.coinCount) (f : Input)
    (D : LiteralByteProtocol.Decoder) :
    Round168.campaign coins f D = gen coins (fixedPost f) D := rfl

theorem fixedPost_suffix (f : Input) (D : LiteralByteProtocol.Decoder) (l r : Reply) :
    Round187.advSuffix (fixedPost f) D l r = Round180.endSuffix f D l r := by
  unfold Round187.advSuffix fixedPost Round180.endSuffix
  simp only [AspisV8R19.OracleProgramOps.bind]

theorem fixedPost_hash (f : Input) (l r : Reply) (H : Bytes → State) :
    Round187.compSum (eval H (fixedPost f l r)).1 ≤ 9 := by
  have c : Round132.compressionCalls Round168.Fixed.probe.length = 9 := by
    rw [Round157.probe_length]; decide
  simp only [fixedPost,eval,Round187.compSum_cons,c]
  simp [Round187.compSum]

theorem fixedPost_count (f : Input) (l r : Reply) (H : Bytes → State) :
    (eval H (fixedPost f l r)).1.length ≤ 1 := by
  simp [fixedPost,eval]

theorem fixedPost_budget (f : Input) (D : LiteralByteProtocol.Decoder)
    (coins : Fin Round168.coinCount) (H : Bytes → State) :
    firstReads emptyTable (eval H (Round174.twoCallProgram
      (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix (fixedPost f) D))).1 ≤
      Round168.Fixed.Q := by
  rw [show Round187.advSuffix (fixedPost f) D = Round180.endSuffix f D from
    funext (fun l => funext (fun r => fixedPost_suffix f D l r))]
  exact Round180.end_program_budget _ f D H

/-- Round 187's fixture terminal bound, as a corollary of the general one. -/
theorem fixture_terminal_mass (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    averageMass (fun coins : Fin Round168.coinCount => Round168.campaign coins f D)
      (fun _ => Round170.chargedTerminal D iv Round168.Fixed.Q) ≤
    Round179.threeTerm Round187.endW Round168.Fixed.Q := by
  have h := terminal_mass_bound (fixedPost f) D iv 9 Round168.Fixed.Q
    (fixedPost_hash f) (fixedPost_budget f D)
  exact h

/-- Round 187's fixture averaged END, as a corollary of the general one. -/
theorem fixture_average_END (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : ∀ coins, OutsideTarget (Round168.T coins D) D eps_outside) :
    mean (fun coins => weakMass (erase (Round168.T coins D))) ≤
      mean (fun coins => lazyMean (erase (Round168.T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round168.T coins D))))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm Round187.endW Round168.Fixed.Q +
      6*1574126^2/(256^32:ℚ) + eps_outside := by
  have h := average_END_arbitrary (fixedPost (Round158.acceptedInput D)) D 0 9 1
    Round168.Fixed.Q (fixedPost_hash _) (fixedPost_count _)
    (fixedPost_budget _ D) extractorCoins eps_outside outside
  have q : (1 + 524290 + 1111 : Nat) = 525402 := rfl
  have e : Round168.Fixed.Q = 1574126 := Round168.Fixed.numerical_Q
  simp only [q,e,Nat.cast_ofNat] at h
  exact h

#print axioms fixedPost_hash
#print axioms fixture_terminal_mass
#print axioms fixture_average_END
end AspisRR.Round188
end
