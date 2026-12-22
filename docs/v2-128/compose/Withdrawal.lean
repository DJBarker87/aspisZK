import compose.Compose
import compose.AuditProbe
import compose.Linked
import f10.Projection

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace V2.Compose.Linked
open V2.Campaign V2.Redirect V2.Redirect2 V2Model V2.Sound.RO.Exchange
open V2.Funds5P V2.Funds10 V2.SimSound V2.ZK
variable {R I V : Type}

/-- Fix the payment and envelope before sampling. The client still chooses
the proof and transcript from the public view. Settlement is a function of
the observed output, including on the simulated side. -/
structure Withdrawal (R I V : Type) where
  source : Experiment R I V 1 1 Qpriv 1
  accounts : V2.Funds10.Sample.Keys
  initial : V2.Funds5P.State
  final : V2.Funds5P.State
  committed : Live.CampaignOut I V → Prop

namespace Withdrawal
variable (d : Withdrawal R I V)

def event := Event.spend (V2.Funds10.Sample.withdrawal d.accounts)

def trial : Experiment R I V 1 1 Qpriv 1 :=
  { d.source with
    pool := { d.source.pool with vault := ⟨d.accounts.vault,false⟩ }
    build := fun pub =>
      let p := d.source.build pub
      { p with submit := fun view i => { p.submit view i with pay, env := envelope } }
    execution := fun out => if d.committed out then ⟨d.initial,d.final,[d.event]⟩
      else ⟨d.initial,d.initial,[]⟩ }

def coupling (C : d.source.Coupling) : d.trial.Coupling :=
  ⟨C.honest,⟨rfl,C.model.seedLaw,C.model.seedEntropy,C.model.rustMasked⟩,C.marginal,C.asks⟩

def reduction : d.trial.SerialReduction 256 where
  code := fun _ _ => literal key
  salt := fun _ _ => literal salt
  cost := fun _ _ => Nat.le_refl _
  serialEq := fun _ _ _ _ _ _ _ _ => serial_eq

/-- The assumed linear curves at the exact single-owner work allowance.
Only the fixed test vector and one independently sampled wallet enter
the collision experiment. -/
structure Poseidon2W24 (schedule : Schedule 1 1) : Prop where
  pre : Extract10.Pre owner 400 (400 / 2^128)
  prf : Extract10.PRF Extract10.family 400 (400 / 2^128)
  collision : mass (uniformOfFintype (Keys 1)) (fun x =>
    NullifierPair.valid ⟨joinInput key salt,V2.Redirect2.input schedule x 0⟩) ≤ 400 / 2^128

theorem level400 : level (256 + Extract10.overhead 1 1) = 400 / 2^128 := by
  norm_num [level,Extract10.overhead]

theorem games (a : Poseidon2W24 d.source.schedule) : d.trial.GamesFor d.reduction := by
  constructor
  · rw [level400]
    exact a.pre
  · rw [level400]
    exact a.prf
  · rw [level400]
    unfold V2.Campaign.mass Experiment.law
    rw [PMF.map_bind]
    refine yes_bind_le _ _ _ (by positivity) fun r _ => ?_
    rw [PMF.map_bind]
    simp only [PMF.map_comp]
    change yes ((uniformOfFintype (Keys 1)).bind (fun x =>
      (uniformOfFintype (Words Qpriv)).bind fun y => PMF.pure
        (decide (d.trial.collision d.reduction.code d.reduction.salt (r,x,y))))) ≤ _
    rw [PMF.bind_comm]
    refine yes_bind_le _ _ _ (by positivity) fun y _ => ?_
    refine le_trans (yes_pure_decide_le (uniformOfFintype (Keys 1))
      (fun x => d.trial.collision d.reduction.code d.reduction.salt (r,x,y)) _ ?_) a.collision
    rintro x ⟨i,hit⟩
    have hz : d.trial.target = 0 := Subsingleton.elim _ _
    change NullifierPair.valid ⟨_,V2.Redirect2.input d.trial.schedule x d.trial.target⟩ at hit
    rw [hz] at hit
    exact hit

/-- 13 December 2026 HKDF-SHA256 key independence, one user and four
derivations. Work and KDF queries are separate from the two literal reads. -/
def hkdfLoss (t q : ℕ) : ℝ := 4 * ((t : ℝ) + q) / 2^128

def derivedLaw (real : PMF (R × Keys 1)) : PMF (Sample R 1 Qpriv) :=
  real.bind fun rx => (uniformOfFintype (Words Qpriv)).map fun y => (rx.1,rx.2,y)

def HKDFKeyIndependence (real : PMF (R × Keys 1)) (t q : ℕ) : Prop :=
  |mass (derivedLaw real) d.trial.redirect - mass d.trial.law d.trial.redirect| ≤ hkdfLoss t q

theorem bounds (sec : d.trial.Security 256) :
    mass d.trial.law d.trial.starkFailure ≤
      (2 : ℝ)^96 * 2^(-(668 : ℝ)/5) + 2^(-(267 : ℝ)/2) + shaTerm Qpriv ∧
    mass d.trial.law d.trial.redirect ≤ starkTerm Qpriv 1 + shaTerm Qpriv + 1200 / 2^128 ∧
    mass d.trial.law d.trial.redirect < 1 / 2^36 := by
  have red := sec.resistance
  rw [level400] at red
  refine ⟨?_,by linarith only [red],by linarith only [red,one_submission.2.1]⟩
  simpa only [starkTerm,Qpriv,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,one_mul]
    using sec.soundness.1

theorem hkdf_bound (sec : d.trial.Security 256) (real : PMF (R × Keys 1))
    (t q : ℕ) (h : d.HKDFKeyIndependence real t q) :
    mass (derivedLaw real) d.trial.redirect ≤
      starkTerm Qpriv 1 + shaTerm Qpriv + 1200 / 2^128 + hkdfLoss t q := by
  exact (sub_le_iff_le_add'.mp (abs_le.mp h).2).trans
    (add_le_add_left (d.bounds sec).2.1 _)

theorem security (rt : d.trial.Runtime) (C : d.source.Coupling)
    (a : Poseidon2W24 d.source.schedule) : d.trial.Security 256 :=
  compose_of_serial d.trial verifier_checked prover_checked rt (d.coupling C) d.reduction (d.games a)

#print axioms security
#print axioms reduction
#print axioms games
#print axioms bounds
#print axioms hkdf_bound
end Withdrawal
end V2.Compose.Linked
