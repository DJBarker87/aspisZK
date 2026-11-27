import AspisRRProbabilityLift

/-! Corrected RR bound SHAPES with A^(8 Q_P). These conditional theorems do not
establish the older A^Q_P target Props RR_weak / RR_honest. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Operational
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortStoredExperimentC4 AspisRR.LazyContext
variable {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]

def weakTest (r : Run) : ℚ := by
  classical
  exact mean (fun c => if WinRR r c then 1 else 0)

def honestTest (r : Run) : ℚ := by
  classical
  exact if Win_h r then 1 else 0

theorem weakTest_bounded : Bounded weakTest := by
  classical
  intro r
  constructor
  · simpa only [weakTest, mean_const] using
      (mean_mono (fun c : GSConcreteByteDecoderBank.RawCoins =>
        show (0 : ℚ) ≤ (if WinRR r c then 1 else 0) by split <;> norm_num))
  · simpa only [weakTest, mean_const] using
      (mean_mono (fun c : GSConcreteByteDecoderBank.RawCoins =>
        show (if WinRR r c then (1 : ℚ) else 0) ≤ 1 by split <;> norm_num))

theorem honestTest_bounded : Bounded honestTest := by
  classical
  intro r
  unfold honestTest
  split <;> norm_num

/-- Weak RR event, same extractor and private extractor coins as round 1.
The ideal KS/Prog bound is retained explicitly as an obligation. -/
theorem RR_weak_bound_shape
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (Q_H Q_P c_P c_S : Nat) (budget : CallLimit Q_P adv 0)
    (δ : ℚ) (εKS εSim : Nat → ℚ) (εProg : Nat → Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (he : ∀ j < Q_P, 0 ≤ εSim j)
    (density : ∀ j < Q_P, CallDensity entry sim (poleFactor δ ^ 8) (εSim j))
    (ideal : mean (fun t => weakMass
      (experiment D d (allSimGame sample sim (nc t) (pc t) adv 0 [] [] 0
        ⟨fun _ => none,[],[]⟩))) ≤
          εKS (Q_H + Q_P*(c_P+c_S)) + εProg Q_H Q_P) :
    mean (fun t => weakMass (realExperiment sample entry nc pc D d adv t)) ≤
      poleFactor δ ^ (8*Q_P) *
        (εKS (Q_H + Q_P*(c_P+c_S)) +
          (∑ j ∈ Finset.range Q_P, εSim j) + εProg Q_H Q_P) := by
  have h := campaign_probability_lift Q_P sample entry sim nc pc D d adv budget
    δ εSim (εKS (Q_H + Q_P*(c_P+c_S)) + εProg Q_H Q_P)
    hδ0 hδ1 he density weakTest weakTest_bounded ideal
  change _ ≤ _ at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

/-- Honest RR event needs its distinct ideal WH obligation as well as KS/Prog.
No inference from extraction failure to Win_h is made. -/
theorem RR_honest_bound_shape
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (Q_H Q_P c_P c_S : Nat) (budget : CallLimit Q_P adv 0)
    (δ : ℚ) (εKS εSim : Nat → ℚ) (εProg εWH : Nat → Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (he : ∀ j < Q_P, 0 ≤ εSim j)
    (density : ∀ j < Q_P, CallDensity entry sim (poleFactor δ ^ 8) (εSim j))
    (ideal : mean (fun t => honestMass
      (experiment D d (allSimGame sample sim (nc t) (pc t) adv 0 [] [] 0
        ⟨fun _ => none,[],[]⟩))) ≤
          εKS (Q_H + Q_P*(c_P+c_S)) + εProg Q_H Q_P + εWH Q_H Q_P) :
    mean (fun t => honestMass (realExperiment sample entry nc pc D d adv t)) ≤
      poleFactor δ ^ (8*Q_P) *
        (εKS (Q_H + Q_P*(c_P+c_S)) +
          (∑ j ∈ Finset.range Q_P, εSim j) + εProg Q_H Q_P + εWH Q_H Q_P) := by
  have h := campaign_probability_lift Q_P sample entry sim nc pc D d adv budget
    δ εSim (εKS (Q_H + Q_P*(c_P+c_S)) + εProg Q_H Q_P + εWH Q_H Q_P)
    hδ0 hδ1 he density honestTest honestTest_bounded ideal
  calc
    _ ≤ _ := h
    _ = _ := by ring

#print axioms weakTest_bounded
#print axioms honestTest_bounded
#print axioms RR_weak_bound_shape
#print axioms RR_honest_bound_shape
end AspisRR.Operational
end
