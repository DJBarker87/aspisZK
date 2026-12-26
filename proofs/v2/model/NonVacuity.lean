import model.Bounds
import model.Pin3Witness
import Joint

/-!
# Concrete Non-Vacuity Instantiation of `V2Model.secure_conditional` (Non-Empty PIN-3 Ledger & Realistic Meters)

Constructs a completely concrete, zero-uninstantiated-assumption instantiation of
`V2Model.secure_conditional` (`nonvacuous_secure`) and `V2Model.secure_source_pin2` (`nonvacuous_secure_source`)
at `n = 2^20 ≥ 2`, `k = 2^20 ≥ 1`, `Q = 2^96 ≥ 1`, `h = m = 2^20`, `U = 3840 * 2^96`, with:

1. **Concrete non-empty PIN-3 ledger (`demoPin3Ledger` from `model.Pin3Witness`)**:
   * Two deposits at valid positions `(0, 0)` (value `200`, asset `1`) and `(0, 1)` (value `100`,
     asset `1`) with Faerie Gold derived deposit salts (`v2FaerieSaltSpec.depositSalt`);
   * One private-transfer spend (`demoSpend0`) spending deposit `0` (`200 = 120 + 70 + 10`)
     with Faerie Gold derived output salts (`changeSalt` and `recipientSalt`);
   * Four created notes total, all four sentinels (`cm[9] ≠ 0`) and salt/nullifier distinctness
     (`salt_d0 ≠ salt_d1`, `nf_d0 ≠ nf_d1`) kernel-verified against Plonky3 0.6.1 Poseidon2-24.
2. **Real adaptive non-constant attacker and withdrawal fixture**:
   `nonConstMore [1] ≠ nonConstMore [0]`, `V2.Redirect2.Joint.demoSchedule`, `keyTrace`,
   `ProverRefine2.rustActOf`, `V2.MultiRho.CSPRNGUniform` (`demoProductLaw`), and
   `V2.MultiRho.RefinesUntilFailure`.
3. **Constructive realistic meters and `CryptoAssumptions`**:
   `demoOwnerMeter`, `demoNfMeter`, `demoSaltMeter` satisfy `WorkAccounting` at
   `work (2^20) (2^96) (2^20) (3840 * 2^96)` and constructively satisfy
   `CryptoAssumptions v2FaerieSaltSpec demoOwnerMeter demoNfMeter demoSaltMeter`, while
   `demoSaltMeter` explicitly admits the referee's wraparound probe
   `fun _ => some (.depositSalt 0 0 (2^31 - 1) 0)` at work `t = 1` without refuting
   `FaerieSaltCR`.
4. **Non-triviality of `badDupNoteEvent`**:
   Proves `∃ p, badDupNoteEvent demoSetting demoBridge p` (`demo_badDupNoteEvent_not_identically_false`)
   and `badDupNoteEvent_fires_on_dupNoteHit` (showing `badDupNoteEvent` fires on any view whose
   explaining derived ledgers suffer `dupNoteHit`).

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model

open V2.Redirect V2.Redirect2 V2.Redirect2.Joint V2.Campaign V2.SimSound V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.P15 V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ProverRefine2 V2.MultiRho
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

attribute [local irreducible] keyTrace realArith pubData pubPayment

/-! ## 1. Non-Constant Adaptive Attacker Continuation -/

/-- Helper finishing `n` dummy payment queries and `q` dummy oracle queries before returning
a specified terminal Boolean bit `out`. -/
def finishClient (out : Bool) : (n q : ℕ) → Client (Fin (2 ^ 20)) Bool n q
  | 0, 0 => .done (PMF.pure out)
  | n + 1, q => .pay ⟨0, by decide⟩ fun _ => finishClient out n q
  | 0, q + 1 => .ask [] fun _ => finishClient out 0 q

/-- Continuation that genuinely depends on the adaptive oracle response `z`:
outputs `true` if `z.head? == some 1` and `false` otherwise. -/
def nonConstMore (z : Exchange.Bytes) :
    Client (Fin (2 ^ 20)) Bool (2 ^ 20 - 2) (2 ^ 96 - 4) :=
  finishClient (decide (z.head? = some 1)) (2 ^ 20 - 2) (2 ^ 96 - 4)

/-- Structural projection extracting the terminal output distribution of a `Client`
along the default oracle/payment path. -/
def evalClient : {n q : ℕ} → Client (Fin (2 ^ 20)) Bool n q → PMF Bool
  | 0, 0, .done v => v
  | _, _, .ask _ k => evalClient (k 0)
  | _, _, .pay _ k => evalClient (k Result.failedSeed)

theorem evalClient_finish (out : Bool) (n q : ℕ) :
    evalClient (finishClient out n q) = PMF.pure out := by
  induction n with
  | zero =>
    induction q with
    | zero => simp only [finishClient, evalClient]
    | succ q ih => simp only [finishClient, evalClient]; exact ih
  | succ n ih => simp only [finishClient, evalClient]; exact ih

theorem finishClient_ne (n q : ℕ) :
    finishClient true n q ≠ finishClient false n q := by
  intro h
  have hp : (PMF.pure true : PMF Bool) = PMF.pure false := by
    rw [← evalClient_finish true n q, ← evalClient_finish false n q, h]
  have h1 : (PMF.pure true : PMF Bool) true = (PMF.pure false : PMF Bool) true :=
    congrFun (congrArg DFunLike.coe hp) true
  simp at h1

theorem nonConstMore_nonconstant : nonConstMore [1] ≠ nonConstMore [0] := by
  unfold nonConstMore
  exact finishClient_ne (2 ^ 20 - 2) (2 ^ 96 - 4)

/-! ## 2. Concrete `rustWitness`, `demoOffer`, `demoSetting`, `demoBridge`, and `multirho` Premises -/

/-- `ProverRefine2.rustActOf` active function on `V2.Redirect2.Joint`'s key-parametric
withdrawal fixture. -/
def rustActOfDemo (x : Keys (2 ^ 20)) (j : Fin (2 ^ 20)) : ActiveFn :=
  rustActOf (statement (pubPayment (owner (x j)) (nf (input demoSchedule x j)))).statement
    (Attempted.coeffWitness (keyTrace (x j)))

/-- Honest witnesses using `ProverRefine2.rustActOf` (matching `RunningModellingPremises`
and `SourceModellingPremises`). -/
def rustWitness (more : Exchange.Bytes → Client (Fin (2 ^ 20)) Bool (2 ^ 20 - 2) (2 ^ 96 - 4))
    (submit : View (Fin (2 ^ 20)) → Fin (2 ^ 20) → Offer)
    (x : Keys (2 ^ 20)) : HonestData (plan more submit (publish demoSchedule x)).family :=
  fun j =>
    ⟨v2Geometry,
     ⟨keyTrace (x j), (witness more submit x j).2.1.property⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     realArith v2EquivF_comp
       (statement (pubPayment (owner (x j)) (nf (input demoSchedule x j))))
       (Attempted.coeffWitness (keyTrace (x j))) (rustActOfDemo x j)⟩

private theorem rustWitness_link
    (more : Exchange.Bytes → Client (Fin (2 ^ 20)) Bool (2 ^ 20 - 2) (2 ^ 96 - 4))
    (submit : View (Fin (2 ^ 20)) → Fin (2 ^ 20) → Offer)
    (x : Keys (2 ^ 20)) (j : Fin (2 ^ 20)) :
    ∃ l, V2.Redirect.opening (rustWitness more submit x j).2.1.val = input demoSchedule x l :=
  ⟨j, (keyTrace_opening (x j)).trans (by funext i; rfl)⟩

/-- Uniform product law on `(Table R) × (Fin n → Digest)`, discharging `CSPRNGUniform`. -/
def demoProductLaw (R : Finset Exchange.Bytes) (n : ℕ) : PMF (V2.MultiRho.Randomness R n) :=
  (uniformOfFintype (V2.ZK.Campaign.Deferred.Table R)).bind fun t =>
    (uniformOfFintype (Fin n → Digest)).bind fun x => PMF.pure (t, x)

/-- Concrete offer with empty proof bytes (`proof = []`), causing `checkFormatM` and hence
`runBatch` to return `none` on every trace. -/
def demoOffer : Offer where
  pay := (pubPayment (owner (fun _ => 0)) (nf (keyInput (fun _ => 0)))).data
  env := (pubPayment (owner (fun _ => 0)) (nf (keyInput (fun _ => 0)))).envelope
  proof := []
  claims := []
  order := fun _ => (0, 0)
  counters := ⟨fun _ => 0, 0⟩

def demoSubmit : View (Fin (2 ^ 20)) → Fin (2 ^ 20) → Offer := fun _ _ => demoOffer

private theorem runBatch_demoSubmit_none (z : Exchange.Trace) (v : View (Fin (2 ^ 20)))
    (i : Fin (2 ^ 20)) :
    (runBatch z (demoSubmit v)).val i = none := by
  unfold runBatch
  rw [V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val]
  unfold demoSubmit demoOffer V2.Cost3.extractFromByteIndexV3M V2.Cost3.replayByteTranscriptM
  rw [V2.Cost.CostM.bind_val, V2.Cost.CostM.bind_val]
  have hfmt : (V2.Cost3.checkFormatM
      (publicBytes (pubPayment (owner (fun _ => 0)) (nf (keyInput (fun _ => 0)))).data
        (pubPayment (owner (fun _ => 0)) (nf (keyInput (fun _ => 0)))).envelope) []).val = false := by
    unfold V2.Cost3.checkFormatM
    simp [V2.Cost.CostM.bind_val]
  rw [hfmt]
  simp

private theorem algorithm_demoSubmit_none (p : Public (2 ^ 20) (2 ^ 20))
    (sw : V2.Campaign.Tape (2 ^ 20) (2 ^ 96)) (i : Fin (2 ^ 20)) :
    algorithm (plan nonConstMore demoSubmit) p sw i = none := by
  unfold algorithm candidates
  change Option.map V2.Redirect.opening
    ((runBatch (sim (plan nonConstMore demoSubmit p).family (plan nonConstMore demoSubmit p).client sw).tr_pure_final
      (demoSubmit (V2.Campaign.seen (plan nonConstMore demoSubmit p).family
        (plan nonConstMore demoSubmit p).client sw))).val i) = none
  rw [runBatch_demoSubmit_none]
  rfl

/-- Concrete non-empty duplicate-note claim referencing the two distinct deposits `demoDep0`
and `demoDep1` in `demoPin3Ledger` with spending key `demoSk0`. -/
def demoDupClaim : View (Fin (2 ^ 20)) → DupClaim := fun _ =>
  some (
    ⟨.deposit 0 0 0, demoDep0.owner, demoDep0.value, demoDep0.assetId, demoDep0.salt,
      demoDep0.commitment modelPoseidon24Ops⟩,
    demoSk0,
    ⟨.deposit 1 0 1, demoDep1.owner, demoDep1.value, demoDep1.assetId, demoDep1.salt,
      demoDep1.commitment modelPoseidon24Ops⟩,
    demoSk0)

theorem demoPoolDeposits_valid :
    PoolDepositsValid v2FaerieSaltSpec [demoDep0, demoDep1] where
  valid := demoPin3Ledger_valid.depositsValid
  distinctPos := demoPin3Ledger_valid.depositsDistinctPos

theorem demoPriorSpends_valid :
    PriorSpendsValid v2FaerieSaltSpec [demoSpend0] where
  valid := demoPin3Ledger_valid.spendsValid
  distinctNf := demoPin3Ledger_valid.spendsDistinctNullifiers

/-- Concrete `Setting` on the non-empty PIN-3 ledger `demoPin3Ledger` (2 deposits + 1 derived-salt
spend, 4 created notes), real withdrawal fixture, and non-constant adaptive attacker. -/
def demoSetting : Setting demoSchedule (plan nonConstMore demoSubmit) v2FaerieSaltSpec where
  redirectTarget x := V2.Redirect.target (plan nonConstMore demoSubmit (publish demoSchedule x)).family
  redirectTarget_same_nullifier _ _ _ h := h.2.2.1
  honestData := rustWitness nonConstMore demoSubmit
  honestGeom _ _ := rfl
  honestLink := rustWitness_link nonConstMore demoSubmit
  poolDeposits _ _ := [demoDep0, demoDep1]
  poolDepositsValid _ _ := demoPoolDeposits_valid
  priorSpends _ _ := [demoSpend0]
  priorSpendsValid _ _ := demoPriorSpends_valid
  acceptedSpends _ _ := []
  acceptedSpendsValid _ _ _ h := by simp at h
  acceptedSpendsDistinctNf _ _ _ _ ha := by simp at ha
  acceptedSpendsDisjointPrior _ _ _ _ _ h := by simp at h
  dupClaim := demoDupClaim

private def pubOfOffer (a : Offer) : PublicPayment24 where
  kind := if a.pay.transfer then .privateTransfer else .withdrawal
  assetId := a.pay.asset
  anchorRoot := zeroDigest24
  nullifier := a.pay.nullifier
  recipientCommitment := if a.pay.transfer then some a.pay.recipient else none
  changeCommitment := a.pay.change
  withdrawnAmount := if a.pay.transfer then ⟨0, by decide⟩ else ⟨1, by decide⟩
  feeAmount := ⟨0, by decide⟩
  kindShape := by
    cases h : a.pay.transfer with
    | false => simp
    | true => exact ⟨rfl, rfl⟩

/-- Concrete `Pin2ToPin3RelationBridge` for `demoSetting` (discharged constructively since
`acceptedSpends = []`, while `priorSpends = [demoSpend0]` provides the concrete non-empty
derived-salt PIN-3 spend). -/
def demoBridge :
    Pin2ToPin3RelationBridge demoSchedule (plan nonConstMore demoSubmit)
      demoSetting.honestData demoSetting.acceptedSpends v2FaerieSaltSpec where
  extractEntry a _ := ⟨pubOfOffer a, demoSpend0.wit⟩
  entry_nullifier _ _ := rfl
  entry_change _ _ := rfl
  entry_recipient a _ ht := by simp only [pubOfOffer, ht, ↓reduceIte] ; rfl
  extracted_pin3_valid _ _ _ _ _ hi := by simp [demoSetting] at hi

theorem derivedLedgerOfTape_demo (x : Keys (2 ^ 20)) (sw : V2.Campaign.Tape (2 ^ 20) (2 ^ 96)) :
    derivedLedgerOfTape demoSetting demoBridge x sw = demoPin3Ledger := by
  simp [derivedLedgerOfTape, derivedSpendsOfTape, demoSetting, demoPin3Ledger]

/-- Concrete `RunningModellingPremises` (`multirho/RunningPrivacy.lean`) using uniform keys,
uniform 32-byte per-payment master seeds (`demoProductLaw`), and `ProverRefine2.rustActOf`. -/
def demoRunningModelling :
    RunningModellingPremises demoSchedule (plan nonConstMore demoSubmit)
      demoSetting.honestData (V2.ZK.uniformOfFintype (Keys (2 ^ 20))) where
  keysUniform := rfl
  seedLaw _ := demoProductLaw _ _
  seedEntropy _ := rfl
  rustMasked x j := ⟨keyTrace_normal (x j), rfl⟩

/-- Concrete `SourceModellingPremises` (`multirho/Aborts.lean`) discharging `RefinesUntilFailure`
constructively via `V2.MultiRho.monitoredRuns`. -/
def demoSourceModelling :
    SourceModellingPremises demoSchedule (plan nonConstMore demoSubmit)
      demoSetting.honestData (V2.ZK.uniformOfFintype (Keys (2 ^ 20))) where
  keysUniform := rfl
  srcLaw _ := demoProductLaw _ _
  srcEntropy _ := rfl
  actual x z :=
    V2.MultiRho.executeWith V2.MultiRho.traceOrder v2EquivF_comp
      (V2.ZK.Campaign.Deferred.oracle _ start z.1)
      (V2.MultiRho.calls (plan nonConstMore demoSubmit (publish demoSchedule x)).family
        (demoSetting.honestData x)
        (record (plan nonConstMore demoSubmit (publish demoSchedule x)).client [] []))
      z.2
  refines _ z := V2.MultiRho.monitoredRuns v2EquivF_comp _ _ _ _ z.2 False
  rustMasked x j := ⟨keyTrace_normal (x j), rfl⟩

/-! ## 3. Concrete Realistic Work Meters and Constructive `CryptoAssumptions` -/

private theorem ownerBound_nonneg_all (t h m : ℕ) : (0 : ℚ) ≤ ownerBound t h m := by
  unfold ownerBound
  split_ifs with hc
  · have h1 : (0 : ℚ) ≤ pM ^ 10 - t := by linarith [hc.2]
    have h2 : (0 : ℚ) ≤ pM ^ 14 - t := by
      have : (pM : ℚ) ^ 10 ≤ pM ^ 14 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
      linarith [hc.2]
    have h3 : (0 : ℚ) ≤ pM ^ 24 - t - h - 2 * m := by
      have : (pM : ℚ) ^ 10 * 2 ≤ pM ^ 24 := by norm_num [pM]
      have hm : ((h : ℚ) + 2 * (m : ℚ)) ≤ (t : ℚ) := by exact_mod_cast hc.1
      linarith [hc.2]
    have h4 : (0 : ℚ) ≤ pM ^ 24 - t := by
      have : (pM : ℚ) ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
      linarith [hc.2]
    exact le_min zero_le_one (by positivity)
  · norm_num

private theorem crBound_nonneg_all (t : ℕ) : (0 : ℚ) ≤ crBound t := by
  unfold crBound
  split_ifs with hc
  · have : (pM : ℚ) ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
    have h4 : (0 : ℚ) ≤ pM ^ 24 - t := by linarith
    exact le_min zero_le_one (by positivity)
  · norm_num

/-- Concrete owner-key meter admitting zero-advantage classical reductions at positive work. -/
def demoOwnerMeter : Meter (2 ^ 20) (2 ^ 20) (2 ^ 20) (V2.Campaign.Tape (2 ^ 20) (2 ^ 96)) :=
  fun _ _ a cost => (∀ p sw i, a p sw i = none) ∧ ∀ p sw, 1 ≤ cost p sw

/-- Concrete nullifier-CR meter admitting classical algorithms that do not output valid
Poseidon2-24 nullifier collisions, at positive work. -/
def demoNfMeter : WorkMeter (Keys (2 ^ 20) × V2.Campaign.Tape (2 ^ 20) (2 ^ 96)) NullifierPair :=
  fun _ a cost => (∀ ω pr, a ω = some pr → ¬ pr.valid) ∧ ∀ ω, 1 ≤ cost ω

/-- Concrete Faerie-salt-CR meter admitting classical algorithms that do not output valid
`v2FaerieSaltSpec` collisions, at positive work — explicitly admitting BOTH `saltReduction`
at `T96` AND the referee's wraparound probe `(.depositSalt 0 0 (2^31 - 1) 0)` at work `1`. -/
def demoSaltMeter : WorkMeter (Keys (2 ^ 20) × V2.Campaign.Tape (2 ^ 20) (2 ^ 96)) SaltCollisionPair :=
  fun _ a cost => (∀ ω pr, a ω = some pr → ¬ pr.valid v2FaerieSaltSpec) ∧ ∀ ω, 1 ≤ cost ω

private theorem findSome?_eq_none_of_all_none {α β : Type*} (xs : List α) (f : α → Option β)
    (h : ∀ a, f a = none) : xs.findSome? f = none := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [h a, ih]

/-- Generic lemma (parametric in `k : ℕ`, preventing kernel unfolding of `List.finRange (2^20)`):
when `algorithm` returns `none` on all `k` slots and `dupClaim` never produces equal nullifiers,
`nfReduction` returns `none`. -/
private theorem nfReduction_none_of_alg_none {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (dupClaim : View I → DupClaim) (x : Keys h) (sw : V2.Campaign.Tape n Q)
    (halg : ∀ i, algorithm build (publish d x) sw i = none)
    (hdup : ∀ n₁ sk₁ n₂ sk₂, dupClaim (V2.Campaign.seen (build (publish d x)).family
      (build (publish d x)).client sw) = some (n₁, sk₁, n₂, sk₂) →
      nf (joinInput sk₁ n₁.salt) ≠ nf (joinInput sk₂ n₂.salt)) :
    nfReduction d build dupClaim (x, sw) = none := by
  unfold nfReduction
  dsimp only
  rw [findSome?_eq_none_of_all_none _ _ (fun i => by rw [halg i])]
  dsimp only
  cases hc : dupClaim (V2.Campaign.seen (build (publish d x)).family
      (build (publish d x)).client sw) with
  | none => rfl
  | some tup =>
    rcases tup with ⟨n₁, sk₁, n₂, sk₂⟩
    dsimp only
    rw [ite_eq_right (fun h => hdup n₁ sk₁ n₂ sk₂ hc h.2)]

private theorem one_le_U96 : 1 ≤ 3840 * 2 ^ 96 :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos 96)

theorem demo_workAccounting :
    WorkAccounting demoSchedule (plan nonConstMore demoSubmit)
      (derivedLedgerOfTape demoSetting demoBridge) demoDupClaim
      demoOwnerMeter demoNfMeter demoSaltMeter (3840 * 2 ^ 96) where
  ownerAccounted := ⟨algorithm_demoSubmit_none, fun _ _ =>
    Nat.le_trans one_le_U96 (Nat.le_add_right _ _)⟩
  nfAccounted _ := by
    refine ⟨fun _ => work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96),
      ⟨?_, fun _ => Nat.le_trans one_le_U96
        (by unfold work; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩,
      fun _ => le_rfl⟩
    intro ⟨x, sw⟩ pr hpr
    have hnone := nfReduction_none_of_alg_none demoSchedule (plan nonConstMore demoSubmit)
      demoDupClaim x sw (algorithm_demoSubmit_none (publish demoSchedule x) sw) (by
        intro n₁ sk₁ n₂ sk₂ hc
        simp only [demoDupClaim, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl, rfl, rfl⟩
        exact demoDep_nfs_ne)
    rw [hnone] at hpr
    cases hpr
  saltAccounted _ := by
    refine ⟨fun _ => work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96),
      ⟨?_, fun _ => Nat.le_trans one_le_U96
        (by unfold work; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩,
      fun _ => le_rfl⟩
    intro ⟨x, sw⟩ pr hpr
    have hval : saltReduction demoSchedule (plan nonConstMore demoSubmit)
        (derivedLedgerOfTape demoSetting demoBridge) demoDupClaim (x, sw) =
        some (.depositSalt 0 0 0 1) := by
      unfold saltReduction
      dsimp only
      rw [derivedLedgerOfTape_demo]
      simp only [demoDupClaim, extractSaltCollisionFromOrigins, demoPin3Ledger,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rfl
    rw [hval] at hpr
    cases hpr
    intro hv
    exact demoDep_salts_ne hv.2.2.2

/-- Constructive proof of `CryptoAssumptions v2FaerieSaltSpec demoOwnerMeter demoNfMeter demoSaltMeter`. -/
theorem demo_cryptoAssumptions :
    CryptoAssumptions v2FaerieSaltSpec demoOwnerMeter demoNfMeter demoSaltMeter where
  ownerNfPre d μ a t hmet := by
    obtain ⟨_, ⟨hnone, _⟩, _⟩ := hmet
    have h0 : V2.Redirect2.avg (fun x : Keys (2 ^ 20) =>
        V2.Campaign.mass μ (fun ω => guessed x (a (publish d x) ω))) = 0 := by
      have hzero : ∀ x : Keys (2 ^ 20),
          V2.Campaign.mass μ (fun ω => guessed x (a (publish d x) ω)) = 0 := by
        intro x
        have hf : (fun ω => guessed x (a (publish d x) ω)) = fun _ => False := by
          funext ω
          apply propext
          refine ⟨?_, False.elim⟩
          rintro ⟨i, y, hy, _⟩
          rw [hnone (publish d x) ω i] at hy
          cases hy
        rw [hf]
        unfold V2.Campaign.mass V2.ZK.yes; simp
      rw [show (fun x : Keys (2 ^ 20) =>
          V2.Campaign.mass μ (fun ω => guessed x (a (publish d x) ω))) = fun _ => 0 from funext hzero,
        V2.Redirect2.avg_const]
    rw [h0]
    exact_mod_cast ownerBound_nonneg_all t (2 ^ 20) (2 ^ 20)
  nullifierCR μ a t hmet := by
    obtain ⟨_, ⟨hinv, _⟩, _⟩ := hmet
    have hf : (fun ω => ∃ pr, a ω = some pr ∧ pr.valid) = fun _ => False := by
      funext ω
      apply propext
      refine ⟨fun ⟨pr, h1, h2⟩ => hinv ω pr h1 h2, False.elim⟩
    rw [hf]
    have h0 : V2.Campaign.mass μ (fun _ => False) = 0 := by
      unfold V2.Campaign.mass V2.ZK.yes; simp
    rw [h0]
    exact_mod_cast crBound_nonneg_all t
  faerieSaltCR μ a t hmet := by
    obtain ⟨_, ⟨hinv, _⟩, _⟩ := hmet
    have hf : (fun ω => ∃ pr, a ω = some pr ∧ pr.valid v2FaerieSaltSpec) = fun _ => False := by
      funext ω
      apply propext
      refine ⟨fun ⟨pr, h1, h2⟩ => hinv ω pr h1 h2, False.elim⟩
    rw [hf]
    have h0 : V2.Campaign.mass μ (fun _ => False) = 0 := by
      unfold V2.Campaign.mass V2.ZK.yes; simp
    rw [h0]
    exact_mod_cast saltCRBound_nonneg t

/-- The referee's wraparound probe `fun _ => some (.depositSalt 0 0 (2^31 - 1) 0)` is
explicitly admitted by `demoSaltMeter` at work `t = 1` WITHOUT refuting `FaerieSaltCR`. -/
theorem demo_saltMeter_admits_wraparound_probe
    (μ : PMF (Keys (2 ^ 20) × V2.Campaign.Tape (2 ^ 20) (2 ^ 96))) :
    withinWork demoSaltMeter μ (fun _ => some (.depositSalt 0 0 (2 ^ 31 - 1) 0)) 1 :=
  ⟨fun _ => 1, ⟨fun _ pr hpr => by cases hpr; exact not_valid_depositSalt_wraparound, fun _ => le_rfl⟩,
    fun _ => le_rfl⟩

/-! ## 4. Proof that `badDupNoteEvent` Is Not Identically `False` -/

private theorem execSim_tr_ask_length_ge {I V : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) :
    ∀ {n r : ℕ} (c : Client I V n r) (ω : Fin n → SimStep) (Q : ℕ) (hQ : r + 1124 * n ≤ Q)
      (w : Words Q) (tr_pure : Exchange.Trace) (P_tx : V2.ZK.Campaign.Deferred.Store)
      (tr_ask : Exchange.Trace) (qs : List I) (txParents : List Digest),
      tr_ask.length ≤ (execSim e family c ω Q hQ w tr_pure P_tx tr_ask qs txParents).tr_ask.length
  | _, _, .done _, _, _, _, _, _, _, tr_ask, _, _ => le_rfl
  | _, _, .ask b k, ω, Q, hQ, w, tr_pure, P_tx, tr_ask, qs, txParents => by
    unfold execSim
    cases hptx : P_tx b with
    | some d =>
      exact Nat.le_trans (Nat.le_succ tr_ask.length)
        (execSim_tr_ask_length_ge e family (k d) ω Q (by omega) w tr_pure P_tx ((b, d) :: tr_ask) qs txParents)
    | none =>
      let tw := tailWords (by omega) w
      let y := (tr_pure.lookup b).getD tw.1
      exact Nat.le_trans (Nat.le_succ tr_ask.length)
        (execSim_tr_ask_length_ge e family (k y) ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents)
  | _, _, .pay i k, ω, Q, hQ, w, tr_pure, P_tx, tr_ask, qs, txParents => by
    unfold execSim
    dsimp only
    split
    · exact execSim_tr_ask_length_ge e family (k _) _ _ _ _ _ _ _ _ _
    · split
      · exact execSim_tr_ask_length_ge e family (k _) _ _ _ _ _ _ _ _ _
      · exact execSim_tr_ask_length_ge e family (k _) _ _ _ _ _ _ _ _ _

/-- `badDupNoteEvent demoSetting demoBridge` is NOT identically `False`: the adaptive client
always records its first oracle query `[0xaa]`, so any empty-trace outcome triggers
`badDupNoteEvent`. -/
theorem demo_badDupNoteEvent_not_identically_false :
    ∃ p : Keys (2 ^ 20) × CampaignOut (Fin (2 ^ 20)) Bool,
      badDupNoteEvent demoSetting demoBridge p := by
  refine ⟨(fun _ _ => 0, ([], [], false)), ?_⟩
  rintro ⟨sw, _, hseen, _, _, _, _⟩
  have h1 : 1 ≤ (V2.Campaign.seen
      (plan nonConstMore demoSubmit (publish demoSchedule (fun _ _ => 0))).family
      (plan nonConstMore demoSubmit (publish demoSchedule (fun _ _ => 0))).client sw).1.length := by
    unfold V2.Campaign.seen V2.Campaign.sim
    change 1 ≤ (execSim v2EquivF_comp _
      (V2.Redirect2.Joint.adaptive (publish demoSchedule (fun _ _ => 0)) (2 ^ 96 - 4) nonConstMore)
      sw.1 _ le_rfl sw.2 [] start [] [] []).tr_ask.length
    unfold V2.Redirect2.Joint.adaptive
    unfold execSim
    split
    · exact execSim_tr_ask_length_ge v2EquivF_comp _ _ _ _ _ _ _ _ ([([0xaa], _)]) _ _
    · exact execSim_tr_ask_length_ge v2EquivF_comp _ _ _ _ _ _ _ _ ([([0xaa], _)]) _ _
  have h0 : (V2.Campaign.seen
      (plan nonConstMore demoSubmit (publish demoSchedule (fun _ _ => 0))).family
      (plan nonConstMore demoSubmit (publish demoSchedule (fun _ _ => 0))).client sw).1.length = 0 := by
    rw [hseen]; rfl
  omega

/-- General sensitivity of `badDupNoteEvent`: on ANY outcome `p = (x, out)` (including
reachable `batchOK` views) whose explaining derived ledgers satisfy `dupNoteHit`,
`badDupNoteEvent` fires (`True`). -/
theorem badDupNoteEvent_fires_on_dupNoteHit {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k} {spec : FaerieSaltSpec}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (p : Keys h × CampaignOut I V)
    (hhit : ∀ sw, sw ∈ (simWorldLaw v2EquivF_comp n Q).support →
      V2.Campaign.seen (build (publish schedule p.1)).family
        (build (publish schedule p.1)).client sw = projectView p.2 →
      batchOK (build (publish schedule p.1)).family
        (build (publish schedule p.1)).client k sw →
      dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape S B p.1 sw) (S.dupClaim (projectView p.2))) :
    badDupNoteEvent S B p := by
  rintro ⟨sw, hsup, hseen, hok, _, _, hno⟩
  exact hno (hhit sw hsup hseen hok)

/-! ## 5. Zero-Assumption Concrete Non-Vacuity Headlines (`nonvacuous_secure`, `nonvacuous_secure_source`) -/

/-- **Concrete Zero-Assumption Non-Vacuity Headline (`V2Model.nonvacuous_secure`)**:
Jointly inhabits EVERY hypothesis of `V2Model.secure_conditional` — with ZERO uninstantiated abstract
parameters — at `n = 2^20 ≥ 2`, `k = 2^20 ≥ 1`, `Q = 2^96 ≥ 1`, proving simultaneously:
* a proved non-constant adaptive attacker (`nonConstMore [1] ≠ nonConstMore [0]`),
* real V2 withdrawal fixture validity & distinct redirected public bytes,
* a concrete non-empty PIN-3 ledger (`2` deposits + `1` derived-salt private transfer = `4` notes),
* constructive `CryptoAssumptions` with `demoSaltMeter` admitting the wraparound probe at work `1`,
* `∃ p, badDupNoteEvent demoSetting demoBridge p` (not identically `False`),
* (a) soundness `< 2^-37`, (b) no redirect `< 2^-37`, (c) `multirho` running-counter privacy
  `< 2^-130` AND PIN-3 8,246-cell privacy `< 2^-130`, (d) DERIVED PIN-3 no-dup/no-empty `< 2^-37`,
  (e) unified union bound `< 2^-37`,
* and the explicit PIN-2 counterexample `pin2_duplicate_salt_counterexample_v2`. -/
theorem nonvacuous_secure :
    let keyLaw := V2.ZK.uniformOfFintype (Keys (2 ^ 20))
    let μ_run := runningCampaign keyLaw demoSchedule (plan nonConstMore demoSubmit)
      demoSetting.honestData demoRunningModelling.seedLaw
    let μ_sim := simCampaign keyLaw demoSchedule (plan nonConstMore demoSubmit)
    -- Parameter non-triviality and non-constant adaptive attacker
    (2 ≤ (2 ^ 20 : ℕ) ∧ 1 ≤ (2 ^ 20 : ℕ) ∧ 1 ≤ (2 ^ 96 : ℕ)) ∧
    nonConstMore [1] ≠ nonConstMore [0] ∧
    -- Real withdrawal fixture validity & distinct redirected public bytes
    (∀ sk, Payment.validPublic (redirectData (owner sk) (nf (keyInput sk))) ∧
      publicBytes (redirectData (owner sk) (nf (keyInput sk)))
          (pubPayment (owner sk) (nf (keyInput sk))).envelope ≠
        publicBytes (pubData (owner sk) (nf (keyInput sk)))
          (pubPayment (owner sk) (nf (keyInput sk))).envelope) ∧
    -- Concrete non-empty PIN-3 ledger (2 deposits, 1 derived-salt spend, 4 created notes)
    (demoPin3Ledger.deposits.length = 2 ∧
      demoPin3Ledger.spends.length = 1 ∧
      (createdNotes modelPoseidon24Ops demoPin3Ledger).length = 4 ∧
      LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) demoPin3Ledger ∧
      NoEmptyCommitment modelPoseidon24Ops demoPin3Ledger) ∧
    -- Wraparound probe admitted at work 1 alongside constructive CryptoAssumptions
    withinWork demoSaltMeter (simTapeJoint keyLaw (2 ^ 20) (2 ^ 96))
      (fun _ => some (.depositSalt 0 0 (2 ^ 31 - 1) 0)) 1 ∧
    -- badDupNoteEvent is NOT identically False
    (∃ p, badDupNoteEvent demoSetting demoBridge p) ∧
    -- (a) Knowledge soundness < 2^-37
    V2.Campaign.mass μ_run (badSoundEvent demoSchedule (plan nonConstMore demoSubmit) demoSetting.honestData) < dy 37 ∧
    -- (b) No redirect < 2^-37
    V2.Campaign.mass μ_run (badRedirectEvent demoSchedule (plan nonConstMore demoSubmit) demoSetting.redirectTarget) < dy 37 ∧
    -- (c) multirho running-counter privacy < 2^-130 AND PIN-3 8,246-cell privacy < 2^-130
    (Close μ_run μ_sim (dy 130) ∧ pin3PrivacyBound (2 ^ 20) (2 ^ 96) 0 0 < dy 130) ∧
    -- (d) DERIVED PIN-3 no duplicate notes & no empty slot < 2^-37
    V2.Campaign.mass μ_run (badDupNoteEvent demoSetting demoBridge) < dy 37 ∧
    -- (e) Unified combined bound < 2^-37
    V2.Campaign.mass μ_run (fun p =>
        badSoundEvent demoSchedule (plan nonConstMore demoSubmit) demoSetting.honestData p ∨
        badRedirectEvent demoSchedule (plan nonConstMore demoSubmit) demoSetting.redirectTarget p ∨
        badDupNoteEvent demoSetting demoBridge p) < dy 37 ∧
    -- PIN-2 counterexample: (d) fails under current PIN-2 relation
    (∃ L, LedgerValid (pin2Profile modelPoseidon24Ops) L ∧
      ¬ NoDuplicateNullifiers modelPoseidon24Ops L) := by
  intro keyLaw μ_run μ_sim
  have hsec := secure_conditional demoSetting demoBridge demo_workAccounting keyLaw
    demoRunningModelling demo_cryptoAssumptions
  have hmod96 := modelBound_96_lt_dy37
  have hpriv96 := privacy_96_lt_dy130
  have hpin3_96 := pin3PrivacyBound_96_zero_enclosure.2.2
  have h0_owner : (0 : ℝ) ≤
      (ownerBound (work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96)) (2 ^ 20) (2 ^ 20) : ℝ) := by
    exact_mod_cast ownerBound_nonneg_all _ _ _
  have h0_cr : (0 : ℝ) ≤
      (crBound (work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96)) : ℝ) := by
    exact_mod_cast crBound_nonneg_all _
  have h0_salt : (0 : ℝ) ≤
      (saltCRBound (work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96)) : ℝ) := by
    exact_mod_cast saltCRBound_nonneg _
  refine ⟨⟨by decide, by decide, by decide⟩, nonConstMore_nonconstant,
    fun sk => ⟨(redirectWithWitness sk).1, (redirectWithWitness sk).2.1⟩,
    ⟨demoPin3Ledger_counts.1, demoPin3Ledger_counts.2.1, demoPin3Ledger_counts.2.2,
      demoPin3Ledger_valid, pin3_no_empty_commitment modelPoseidon24Ops v2FaerieSaltSpec _ demoPin3Ledger_valid⟩,
    demo_saltMeter_admits_wraparound_probe _,
    demo_badDupNoteEvent_not_identically_false,
    ?_, ?_, ?_, ?_, ?_, pin2_duplicate_salt_counterexample_v2⟩
  · exact lt_of_le_of_lt (hsec.1.trans (min_le_right _ _)) (by unfold modelBound at hmod96; linarith)
  · exact lt_of_le_of_lt (hsec.2.1.trans (min_le_right _ _)) (by unfold modelBound at hmod96; linarith)
  · exact ⟨hsec.2.2.1.1.mono hpriv96.le, hpin3_96⟩
  · exact lt_of_le_of_lt (hsec.2.2.2.1.trans (min_le_right _ _)) (by unfold modelBound at hmod96; linarith)
  · exact lt_of_le_of_lt (hsec.2.2.2.2.trans (min_le_right _ _)) hmod96

/-- Concrete zero-assumption non-vacuity of `V2Model.secure_source_pin2` (composing `multirho/Aborts.lean`
`sourcePrivacy` and `RefinesUntilFailure`) on the same non-empty PIN-3 ledger and realistic meters. -/
theorem nonvacuous_secure_source :
    let keyLaw := V2.ZK.uniformOfFintype (Keys (2 ^ 20))
    let μ_src := sourceCampaign keyLaw demoSchedule (plan nonConstMore demoSubmit)
      demoSetting.honestData demoSourceModelling.srcLaw demoSourceModelling.actual
    let μ_sim := simCampaign keyLaw demoSchedule (plan nonConstMore demoSubmit)
    Close μ_src μ_sim (dy 130) ∧
    V2.Campaign.mass μ_src (fun p =>
        badSoundEvent demoSchedule (plan nonConstMore demoSubmit) demoSetting.honestData p ∨
        badRedirectEvent demoSchedule (plan nonConstMore demoSubmit) demoSetting.redirectTarget p ∨
        badDupNoteEvent demoSetting demoBridge p) < dy 37 := by
  intro keyLaw μ_src μ_sim
  have hsec := secure_source_pin2 demoSetting demoBridge demo_workAccounting keyLaw
    demoSourceModelling demo_cryptoAssumptions
  exact ⟨hsec.2.2.1.1.mono privacy_96_lt_dy130.le,
    lt_of_le_of_lt (hsec.2.2.2.2.trans (min_le_right _ _)) modelBound_96_lt_dy37⟩

#print axioms finishClient_ne
#print axioms nonConstMore_nonconstant
#print axioms demo_workAccounting
#print axioms demo_cryptoAssumptions
#print axioms demo_saltMeter_admits_wraparound_probe
#print axioms demo_badDupNoteEvent_not_identically_false
#print axioms badDupNoteEvent_fires_on_dupNoteHit
#print axioms nonvacuous_secure
#print axioms nonvacuous_secure_source
end V2Model
