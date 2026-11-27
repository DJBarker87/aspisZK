import AspisRRHonestIdeal

/-! Round 5 conditional RR_honest composition. The simulator's public hybrid
contract is named and OPEN. It does not require transporting an extractor log.
The ideal KS and WH estimates are separate named parameters. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Operational
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortStoredExperimentC4 AspisRR.LazyContext AspisRR.HonestIdeal
variable {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]

/-- Public marginal contract required from S and the erasure/alias proof.
Quantifies over all bounded public tests, including bottom and adaptive output.
This is a pointwise ratio for each adjacent experiment, not statistical distance
for the pole term. Deriving it from the conditional per-history S law, S6',
PoleSetBound and PoleAfterCommit remains OPEN. Internal logs may differ freely.
The tape and shared table remain the actual H programs from rounds 1--3. -/
def PublicHybridDensity (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (δ : ℚ) (εSim εErase εAlias : Nat → ℚ) : Prop :=
  ∀ j < cap, ∀ f : PublicRecord → ℚ, Bounded f →
    mean (fun t => lazyMean (H j sample entry sim (nc t) (pc t) D d adv)
      (fun _ => none) (fun r => f (publicRecord r))) ≤
    poleFactor δ ^ 8 *
      (mean (fun t => lazyMean (H (j+1) sample entry sim (nc t) (pc t) D d adv)
        (fun _ => none) (fun r => f (publicRecord r))) +
        εSim j + εErase j + εAlias j)

def publicHonestTest (p : PublicRecord) : ℚ := indicator publicWin p

theorem publicHonestTest_bounded : Bounded publicHonestTest := by
  classical
  intro p
  unfold publicHonestTest indicator
  split <;> constructor <;> norm_num

/-- Transport ONLY the public win event over the actual hybrid endpoints.
Erasure and alias terms are charged inside the pole envelope. -/
theorem honest_public_campaign_transport
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (Q_P : Nat) (budget : CallLimit Q_P adv 0)
    (δ : ℚ) (εSim εErase εAlias : Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (he : ∀ j < Q_P, 0 ≤ εSim j + εErase j + εAlias j)
    (S : PublicHybridDensity Q_P sample entry sim nc pc D d adv δ εSim εErase εAlias) :
    mean (fun t => honestMass (realExperiment sample entry nc pc D d adv t)) ≤
      poleFactor δ ^ (8*Q_P) *
        (mean (fun t => honestMass (experiment D d
          (allSimGame sample sim (nc t) (pc t) adv 0 [] [] 0 ⟨fun _ => none,[],[]⟩))) +
          ∑ j ∈ Finset.range Q_P, (εSim j + εErase j + εAlias j)) := by
  have hA : 1 ≤ poleFactor δ := by
    have hp : 0 < 1-δ := by linarith
    have hi := inv_pos.mpr hp
    have hid := mul_inv_cancel₀ (ne_of_gt hp)
    unfold poleFactor
    nlinarith
  have tests : (fun r : Run => publicHonestTest (publicRecord r)) = honestTest := by
    funext r
    rfl
  have mass_eq (P : Program Bytes State (Outcome × Bool)) :
      honestMass P = lazyMean P (fun _ => none) honestTest := rfl
  have step := ratio_additive_compose
    (fun j => mean (fun t => lazyMean
      (H j sample entry sim (nc t) (pc t) D d adv) (fun _ => none) honestTest))
    (fun _ => poleFactor δ ^ 8) (fun j => εSim j + εErase j + εAlias j)
    Q_P (fun _ _ => one_le_pow₀ hA) he
    (fun j hj => by
      simpa only [tests, add_assoc] using S j hj publicHonestTest publicHonestTest_bounded)
  simpa only [Finset.prod_const, Finset.card_range, ← pow_mul,
    H_zero, H_all Q_P sample entry sim _ _ D d adv budget,
    mass_eq, realExperiment] using step

/-- Named endpoint families keep equality transport symbolic. -/
def idealRunFamily
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) : Tape → Program Bytes State (Outcome × Bool) :=
  fun t => experiment D d
    (allSimGame sample sim (nc t) (pc t) adv 0 [] [] 0 ⟨fun _ => none,[],[]⟩)

def publicIdealRunFamily
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) : Tape → Program Bytes State (Outcome × Bool) :=
  fun t => experiment D d
    (witnessFreeGame (fun i seed => publicOnly (sample i seed)) sim
      (nc t) (pc t) adv 0 [] [] 0 ⟨fun _ => none,[],[]⟩)

theorem ideal_family_eq
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i seed, ValidSample (sample i seed))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) :
    idealRunFamily sample sim nc pc D d adv = publicIdealRunFamily sample sim nc pc D d adv := by
  funext t
  exact congrArg (experiment D d)
    (allSim_witness_free sample valid sim (nc t) (pc t) adv 0 [] [] 0 ⟨fun _ => none,[],[]⟩)

/-- Restructured bound: public transport first, extraction on the ideal
algorithm's own log second. εKS keeps the rust_failure_bound_oca_six name and
its uninstantiated contracts/budget transport; εWH keeps the witness-free
nullifier-preimage hardness name. Neither estimate is proved here. -/
theorem RR_honest_round5
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i seed, ValidSample (sample i seed))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (Q_H Q_P c_P c_S : Nat) (budget : CallLimit Q_P adv 0)
    (δ : ℚ) (εKS : Nat → ℚ) (εWH : Nat → Nat → ℚ)
    (εSim εErase εAlias : Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (he : ∀ j < Q_P, 0 ≤ εSim j + εErase j + εAlias j)
    (S : PublicHybridDensity Q_P sample entry sim nc pc D d adv δ εSim εErase εAlias)
    (ks : mean (fun t : Tape => lazyMean (publicIdealRunFamily sample sim nc pc D d adv t)
      (fun _ => none) (coinScore KSFailure)) ≤ εKS (Q_H + Q_P*(c_P+c_S)))
    (wh : mean (fun t : Tape => lazyMean (publicIdealRunFamily sample sim nc pc D d adv t)
      (fun _ => none) (coinScore WHSuccess)) ≤ εWH Q_H Q_P) :
    mean (fun t => honestMass (realExperiment sample entry nc pc D d adv t)) ≤
      poleFactor δ ^ (8*Q_P) *
        (εKS (Q_H + Q_P*(c_P+c_S)) + εWH Q_H Q_P +
          ∑ j ∈ Finset.range Q_P, (εSim j + εErase j + εAlias j)) := by
  have endpoint := ideal_honest_bound (publicIdealRunFamily sample sim nc pc D d adv)
    (εKS (Q_H + Q_P*(c_P+c_S))) (εWH Q_H Q_P) ks wh
  rw [← ideal_family_eq sample valid sim nc pc D d adv] at endpoint
  have transport := honest_public_campaign_transport sample entry sim nc pc D d adv Q_P
    budget δ εSim εErase εAlias hδ0 hδ1 he S
  unfold idealRunFamily at endpoint
  have added := add_le_add endpoint
    (le_refl (∑ j ∈ Finset.range Q_P, (εSim j + εErase j + εAlias j)))
  have nonneg : 0 ≤ poleFactor δ ^ (8*Q_P) :=
    pow_nonneg (inv_nonneg.mpr (by linarith)) _
  exact transport.trans (mul_le_mul_of_nonneg_left added nonneg)

#check @publicHonestTest_bounded
#print axioms publicHonestTest_bounded
#check @honest_public_campaign_transport
#print axioms honest_public_campaign_transport
#check @ideal_family_eq
#print axioms ideal_family_eq
#check @RR_honest_round5
#print axioms RR_honest_round5
end AspisRR.Operational
end
