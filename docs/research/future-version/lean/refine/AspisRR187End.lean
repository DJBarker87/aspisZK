import AspisRR187Probe

/-! Round 187: the window budget discharged on round 168's campaign, and the
clean-suffix window mass for an arbitrary adversary continuation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round187
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
open Round176.HashTree Round178 Round179 Round180
attribute [local instance] Classical.propDecidable

/-- Distinct-window budget of the END suffix: 64 windows per compression call,
9 calls for the 514-byte probe read and `C_V = 2,276,439` for the verifier. -/
def endW : Nat := 64 * (9 + Round133.C_V)

theorem endW_value : endW = 145692672 := by
  norm_num [endW, Round133.C_V_value]

theorem end_windows (f : Input) (D : LiteralByteProtocol.Decoder) :
    ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      Round178.distinctW (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (Round180.endSuffix f D l r)))).2.1 ≤ endW := by
  intro coins H
  rw [Round180.captured_post_log]
  have h := end_suffix_windows f D (Round168.Fixed.firstTrack (Round168.expand (Round168.decodeCoins coins)) H).2.1.reply
    (Round168.Fixed.secondTrack (Round168.expand (Round168.decodeCoins coins)) H).2.1.reply H
  rw [Round157.probe_length] at h
  have c : Round132.compressionCalls 514 = 9 := by decide
  rw [c] at h
  exact h

/-- Round 186's terminal bound with the window premise discharged. -/
theorem terminal_mass_bound_proved (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    averageMass (fun coins : Fin Round168.coinCount => Round168.campaign coins f D)
      (fun _ => Round170.chargedTerminal D iv Round168.Fixed.Q) ≤
    Round179.threeTerm endW Round168.Fixed.Q :=
  Round186.terminal_mass_bound f D iv endW (end_windows f D)

/-- Round 186's averaged END substitution with no window premise: `W = endW`. -/
theorem average_END_proved (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : ∀ coins, Round154.OutsideTarget (Round168.T coins D) D eps_outside) :
    mean (fun coins => weakMass (erase (Round168.T coins D))) ≤
      mean (fun coins => lazyMean (erase (Round168.T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round168.T coins D))))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm endW Round168.Fixed.Q +
      6*1574126^2/(256^32:ℚ) + eps_outside :=
  Round186.average_END_terminal_substituted D extractorCoins eps_outside endW
    (end_windows (Round158.acceptedInput D) D) outside

/-- Arbitrary adversary continuation, terminal arm at the level of the clean
suffix window event: for every oracle program `A` run after the two honest
calls (any queries, any submitted input), followed by the terminal verifier,
within the first-read budget `Q` and the adversary's compression budget `C_H`,
the mean over honest coins, injective salts and eligible labels of the
Collision-free suffix-window score is at most `threeTerm (64*(C_H+C_V)) Q`. -/
theorem arbitrary_suffix_window_mass
    (A : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (C_H Q : Nat)
    (hash : ∀ l r H, compSum (eval H (A l r)).1 ≤ C_H)
    (budget : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (advSuffix A D))).1 ≤ Q) :
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then
          mean (fun labels : Fin Round174.B → State =>
            lazyMean (phaseProgram coins salt (fun l r => Round87.capture (advSuffix A D l r)))
              (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q))
        else 0)) ≤ Round179.threeTerm (64 * (C_H + Round133.C_V)) Q := by
  refine Round186.interleaved_kernel Bool iv (64 * (C_H + Round133.C_V)) Q (advSuffix A D) budget ?_
  intro coins H
  rw [Round180.captured_post_log]
  exact adv_suffix_windows A D C_H hash _ _ H

#print axioms end_windows
#print axioms terminal_mass_bound_proved
#print axioms average_END_proved
#print axioms arbitrary_suffix_window_mass
end AspisRR.Round187
end
