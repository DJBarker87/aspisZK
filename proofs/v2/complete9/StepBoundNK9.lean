import complete9.HonestProverVerifyNK9
import complete9.RetryComplete9

/-!
# Single-Step V2-PIN-8 Prover-to-Verifier Completeness Bound (`StepBoundNK9`)

Proves the per-payment-step (`n = 1, r = 0`) quantitative completeness bound directly on
the translated V2-PIN-8 prover (`AspisV2ProverPin8`, `4c82b27d`), the translated V2-PIN-8
client (`AspisV2ClientPin8`, `d9787e0d`), and the translated V2-PIN-8 verifier
(`AspisV2Pin8`, `a99cc563`) with no inner verifier-acceptance premise:

1. `ideal_single_step_nonpub_bound_nk`: bounds ideal single-step non-publication by
   `(897443 / 10^7)^8 + 8 / 2^70` directly from `GuardSZ.failure12NK` and `guard_8_retry_bounds_9`.
2. `single_step_driver_nonpub_bound_nk`: bounds translated PIN-8 driver non-publication over
   the single-step table `singleStepTable pay valid` and uniform 32-byte master seed by
   `(897443 / 10^7)^8 + 8 / 2^70 + (620901 / 10^45 + 1 / 2^211)` via `Compare7NK.comparisonNK`,
   `Compare7NK.distanceNK_single`, and `ArithDecisionBridgeNK.decision15_arithmetic_exact_nk`.
3. `single_step_wallet_realOut_nonpub_bound_nk`: instantiates `Client7NK.client7_nk` at
   `n = 1, r = 0` directly onto the real translated wallet execution (`Runtime.NK.executionNK` /
   `Client.drive` → `realOut`) under `Inputs8NK` and `HonestDeviceAllocations10NK`.
4. `single_step_seedRejected_bound_nk`: bounds `Pr[SeedRejectedNK] ≤ 620901 / 10^45` at
   `n = 1, r = 0` via `Compare7NK.balancedNK` and `Adaptive.supported`.
5. `fillNK_birthday` and `single_step_path_collision_bound_nk`: bounds
   `Pr[HonestCollisionNK] ≤ 1 / 2^179` at `n = 1, r = 0` via `ReorderNK.reorderDistanceNK`
   and an adaptive birthday induction on `fillNK`.
6. `single_step_prover_verifier_completeness_nk`: composes `honest_prover_driver_verified_nk`
   with (2), (4), and (5) to prove per-step prover+verifier failure probability
   `< 42078 / 10^13 < 4208 / 10^12` with zero inner verifier-acceptance premise.
-/

noncomputable section
namespace V2.Complete9.HonestNK

open PMF Finset
open Aeneas Aeneas.Std
open AspisV2Prover AspisV2Prover.f5w24_prover
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term
open AspisV2 AspisV2.aspis_r1_cost_probe AspisV2.aspis_r1_cost_probe.f5w24_one_tx
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling.NK V2.Coupling.NK.R3 V2.Coupling.NK.R3.Stop12
open V2.Coupling.NK.Fourteen V2.Coupling.NK.Fourteen.Adaptive V2.Coupling.NK.Fourteen.Worker
open V2.Coupling.NK.Fifteen V2.Coupling.NK.Seven
open V2.ClientProof.NK V2.ClientProof.Runtime.NK V2.ClientProof.RealHooks.NK
open V2Model.NK V2Model.NK.Privacy
open V2.NKWallet.Arith V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.HeaderTransport
open V2.NKWallet.Mask.AttemptedNK
open V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.ArithDecisionBridgeNK
open V2.NKWallet.Join.Client7NK
open V2.Complete9 V2.Complete9.RevNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "D₀" => v2Geometry

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  V2.NKWallet.Join.ReorderNK.logOfNK V2.Coupling.NK.R3.Stop12.log12
  V2.NKWallet.Join.RealArithInstanceNK.realArithNK Online.stops
  Wire.gather
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace

/-! ### 1. Single-step (`n = 1, r = 0`) client, collision-flag tree, and key table -/

/-- Non-publication test on a serialised wire outcome. -/
def isNonPublishedNK : Wire.Result → Bool
  | .proof _ _ => false
  | _ => true

/-- Single-payment (`n = 1, r = 0`) client executing one payment and returning its wire result. -/
def singleStepClient : Wire.Client Unit Wire.Result 1 0 :=
  .pay () fun r => .done (PMF.pure r)

/-- Single-payment (`n = 1, r = 0`) collision-flag call tree. -/
def flagCallsNK (c : Online.Request) : Online.Calls Bool 1 0 :=
  .pay c fun y => .done (PMF.pure (decide (PathCollisionNK y)))

/-- Concrete finite `HeaderClosed` key universe covering a single V2-PIN-8 payment step and its
disclosed-path collision event (`n = 1, r = 0`). -/
def singleStepTable (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀)) : Finset Bytes :=
  walletTableNK e₀ layoutNK D₀ (fun _ _ => pay) (fun _ _ => valid)
    (fun _ : Unit => singleStepClient)
    (fun _ : Unit => Wire.scope (compileWithNK layoutNK e₀ (flagCallsNK (honestReq pay valid)))) ()

/-! ### 2. Ideal single-step non-publication bound from `GuardSZ.failure12NK` -/

private theorem renderPaymentNK_isNonPublished_false (e : Fin orderF ≃ Sound.F) (a : Online.Input)
    (u : Forest.Derivation.Extended.Schedule.Rest) (rs : List Reason)
    (w : V2.ZK5.Honest.Trial.Pool) (hscan : chooseSet w.1.2 ≠ none)
    (b : V2.ZK5.Base M) (y : V2.ZK5.V F 600 × V2.ZK5.V F 270) :
    isNonPublishedNK (Wire.serialise (renderPaymentNK e a u rs w b y)) = false := by
  unfold renderPaymentNK Wire.assemble Online.conclude
  dsimp only
  have h1 := Wire.assembledScan e (Wire.tape u w)
    (decodeNK e (replies (Wire.nodes (Wire.tape u w)) (Fin.ofNat 8 rs.length)) a w b y)
    a (Fin.ofNat 8 rs.length)
  have h2 : challenges (replies (Wire.nodes (Wire.tape u w)) (Fin.ofNat 8 rs.length)) = w := by
    change challenges (fun j => Wire.tape u w (Forest.Derivation.Extended.Schedule.hashAt (Fin.ofNat 8 rs.length, j))) = w
    exact Wire.challenged u w (Fin.ofNat 8 rs.length)
  rw [h1, h2]
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hscan
  rw [hs]
  rfl

private theorem retry_nk_bind_isNonPublished (e : Fin orderF ≃ Sound.F) (a : Online.Input)
    (u : Forest.Derivation.Extended.Schedule.Rest) :
    ∀ (k : ℕ) (rs : List V2.ZK3.Honest.Reason) (rs5 : List V2.ZK5.Honest.Reason),
      (V2.ZK3.retry (V2.ZK3.uniformOfFintype PoolNK)
        (check12NK3 e V2.ZK5.Honest.Trial.Domain.node)
        (V2.NKWallet.Mask.AttemptedNK.simulatedNK e
          (fun rs i b v => PMF.pure (renderPaymentNK e a u rs i b v))
          (fun rs z => PMF.pure (Online.failed rs z))) k rs).bind
        (fun o => PMF.pure (isNonPublishedNK (Wire.serialise o))) =
      V2.ZK5.retry (V2.ZK5.uniformOfFintype PoolNK)
        (check12NK e V2.ZK5.Honest.Trial.Domain.node)
        V2.ZK5.Honest.noPublication k rs5 := by
  intro k
  induction k with
  | zero =>
    intro rs rs5
    simp only [V2.ZK3.retry, V2.ZK5.retry, V2.NKWallet.Mask.AttemptedNK.simulatedNK, PMF.pure_bind,
      Online.failed, Wire.serialise, isNonPublishedNK, V2.ZK5.Honest.noPublication]
    rfl
  | succ k ih =>
    intro rs rs5
    rw [V2.ZK3.retry, V2.ZK5.retry, PMF.bind_bind]
    have hunif : V2.ZK3.uniformOfFintype PoolNK = V2.ZK5.uniformOfFintype PoolNK := rfl
    rw [hunif]
    congr 1
    funext i
    simp only [check12NK3]
    cases h : check12NK e V2.ZK5.Honest.Trial.Domain.node i with
    | inl r =>
      exact ih (rs ++ [reason3of5 r]) (rs5 ++ [r])
    | inr t =>
      cases t with
      | none =>
        simp only [V2.NKWallet.Mask.AttemptedNK.simulatedNK, PMF.pure_bind, Online.failed,
          Wire.serialise, isNonPublishedNK, V2.ZK5.Honest.noPublication]
        rfl
      | some w =>
        have hp := (publishes12NK e V2.ZK5.Honest.Trial.Domain.node i w).mp h
        have hw : i = w := hp.2.2.2
        subst hw
        have hscan : chooseSet i.1.2 ≠ none := hp.1.2.1
        simp only [V2.NKWallet.Mask.AttemptedNK.simulatedNK, PMF.bind_bind, PMF.pure_bind,
          V2.ZK5.Honest.noPublication]
        have hfn : ∀ (x : V2.ZK5.V M 8246)
            (u1 : BalancedNK (V2.ZK5.Honest.Trial.pointsOf e V2.ZK5.Honest.Trial.Domain.node
              (V2.ZK5.Honest.Trial.remaining i))),
            ((V2.ZK5.uniformOfFintype (V2.ZK5.V F 270)).bind fun m =>
              PMF.pure (isNonPublishedNK (Wire.serialise
                (renderPaymentNK e a u rs i
                  (V2.ZK5.Concrete.full (V2.ZK5.Honest.Trial.pointsOf e V2.ZK5.Honest.Trial.Domain.node
                    (V2.ZK5.Honest.Trial.remaining i)) (V2.NKWallet.Mask.RealArithNK.freeMapNK x))
                  (openingsNK (V2.ZK5.Honest.Trial.pointsOf e V2.ZK5.Honest.Trial.Domain.node
                    (V2.ZK5.Honest.Trial.remaining i)) u1, m))))) =
            PMF.pure false := fun x u1 => by
          simp_rw [renderPaymentNK_isNonPublished_false e a u rs i hscan, PMF.bind_const]
        simp_rw [hfn, PMF.bind_const]
        rfl

/-- Ideal single-step non-publication probability for `Adaptive.simulation e₀` on `singleStepClient`
is at most `(897443 / 10^7)^8 + 8 / 2^70`, proved directly from `GuardSZ.failure12NK`. -/
theorem ideal_single_step_nonpub_bound_nk (pay : Wire.PublicPayment) :
    V2.ZK3.yes
      ((Adaptive.simulation e₀ (PMF.pure ()) (fun _ _ => pay) (fun _ : Unit => singleStepClient)).bind
        fun p => PMF.pure (isNonPublishedNK p.2)) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 := by
  have hcheck :
      V2.ZK5.yes (V2.ZK5.retry (V2.ZK5.uniformOfFintype PoolNK)
        (check12NK e₀ V2.ZK5.Honest.Trial.Domain.node) V2.ZK5.Honest.noPublication 8 []) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 := by
    have hscan : V2.ZK5.Honest.chance (V2.ZK5.uniformOfFintype PoolNK)
        (fun i => check12NK e₀ V2.ZK5.Honest.Trial.Domain.node i = .inr none) ≤
        (V2.Sound.RO.Rate.scan : ℝ) := by
      have hEarly : ∀ i : PoolNK,
          check12NK e₀ V2.ZK5.Honest.Trial.Domain.node i = .inr none →
          (V2.ZK5.Honest.Trial.model e₀ V2.ZK5.Honest.Trial.Domain.node i).scan = none := by
        intro i h
        simp only [check12NK] at h
        split_ifs at h <;> first | assumption | cases h
      apply le_trans _ (V2.ZK5.Honest.Trial.scan e₀ (V2.ZK5.Honest.Trial.model e₀ V2.ZK5.Honest.Trial.Domain.node))
      unfold V2.ZK5.Honest.chance V2.ZK5.avg
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hEarly i h1) h2
      · exact zero_le_one
      · exact le_rfl
    exact (guard_8_retry_bounds_9 (check12NK e₀ V2.ZK5.Honest.Trial.Domain.node)
      (failure12NK e₀) hscan).2.1
  have hsim_eq :
      ((Adaptive.simulation e₀ (PMF.pure ()) (fun _ _ => pay) (fun _ : Unit => singleStepClient)).bind
        fun p => PMF.pure (isNonPublishedNK p.2)) =
      V2.ZK5.retry (V2.ZK5.uniformOfFintype PoolNK)
        (check12NK e₀ V2.ZK5.Honest.Trial.Domain.node) V2.ZK5.Honest.noPublication 8 [] := by
    have hsw : swapClient8 singleStepClient = singleStepClient := rfl
    unfold Adaptive.simulation
    simp only [PMF.pure_bind, PMF.bind_map, Function.comp_def]
    rw [hsw]
    unfold singleStepClient
    rw [Adaptive.ideal.eq_def]
    simp only [Adaptive.ideal.eq_def, PMF.pure_bind, PMF.bind_bind]
    unfold Adaptive.simulate simulatorNK
    rw [PMF.bind_bind]
    have hconst : ∀ u : Forest.Derivation.Extended.Schedule.Rest,
        ((simulate12NK e₀ (renderPaymentNK e₀ (Wire.statement pay)) u).bind fun o =>
          PMF.pure (isNonPublishedNK (Wire.serialise o))) =
        V2.ZK5.retry (V2.ZK5.uniformOfFintype PoolNK)
          (check12NK e₀ V2.ZK5.Honest.Trial.Domain.node) V2.ZK5.Honest.noPublication 8 [] := fun u =>
      retry_nk_bind_isNonPublished e₀ (Wire.statement pay) u 8 [] []
    simp_rw [hconst, PMF.bind_const]
  rw [hsim_eq]
  exact hcheck

/-! ### 3. Single-step real driver and real wallet (`realOut`) non-publication bounds -/

private def stopOutNK : (n : ℕ) → (Fin n → U8 × V2.Retry5.NK.Trial) → V2.Retry5.NK.Output
  | 0, _ => exhausted
  | n + 1, f =>
    match V2.Retry5.NK.classify (f 0) with
    | .inl _ => stopOutNK n (Fin.tail f)
    | .inr o => o.getD exhausted

private theorem stop_eq_pure_stopOutNK :
    ∀ (n : ℕ) (f : Fin n → U8 × V2.Retry5.NK.Trial) (rs : List U8),
      V2.ZK3.Hybrid.Lazy.stop V2.Retry5.NK.classify V2.Retry5.NK.finish n f rs = PMF.pure (stopOutNK n f)
  | 0, _, _ => rfl
  | n + 1, f, rs => by
    rw [V2.ZK3.Hybrid.Lazy.stop, stopOutNK]
    cases h : V2.Retry5.NK.classify (f 0) with
    | inl a => exact stop_eq_pure_stopOutNK n (Fin.tail f) (rs ++ [a])
    | inr o => rfl

private theorem reserveRunNK_out_cases (H : MultiRho3.Hash) :
    ∀ (n : ℕ) (x : Fin n → Step) (d : List Bytes),
      (reserveRun H n x d).out = refused ∨
      (reserveRun H n x d).out = stopOutNK n (fun i => item (x i))
  | 0, _, _ => .inr rfl
  | n + 1, x, d => by
    unfold reserveRun
    by_cases hd : has d (x 0).key
    · rw [ite_eq_left hd]; exact .inl rfl
    · rw [ite_eq_right hd]
      dsimp only
      rw [stopOutNK]
      cases hc : V2.Retry5.NK.classify (item (x 0)) with
      | inr o => exact .inr rfl
      | inl a =>
        have ih := reserveRunNK_out_cases H n (Fin.tail x) (d ++ [record80 H d.length (x 0).key])
        have htail : (fun i => item (Fin.tail x i)) = Fin.tail (fun i => item (x i)) := rfl
        rw [htail] at ih
        exact ih

private theorem observeNK_isNonPublished_of_isFailure (o : V2.Retry5.NK.Output)
    (hf : V2.Retry5.NK.isFailure o = true) :
    isNonPublishedNK (V2.Coupling.NK.observe (fun _ => Wire.Result.exhausted) o) = true := by
  unfold V2.Retry5.NK.isFailure at hf
  unfold V2.Coupling.NK.observe
  cases hm : o.match with
  | ok r =>
    rw [hm] at hf
    cases r with
    | Ok p =>
      rcases p with ⟨v, rk, idx⟩
      simp at hf
    | Err e =>
      cases e <;> rfl
  | vis e => rfl
  | div => rfl

private theorem reserveRunNK_isNonPublished_of_driver_isFailure
    (H : MultiRho3.Hash) (req : Unit → Online.Request) (u : V2.Coupling.NK.InputPair)
    (lo hi : SharedLoPoints)
    (hl : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (s₀ : Digest)
    (hf : V2.Retry5.NK.isFailure (V2.Coupling.NK.driver H u.pub u.trace s₀) = true) :
    isNonPublishedNK
      (V2.Coupling.NK.observe (fun _ => Wire.Result.exhausted)
        (reserveRun H 8 (steps H req (fun _ => u) lo hi () s₀) []).out) = true := by
  have hrun : PMF.pure (V2.Coupling.NK.driver H u.pub u.trace s₀) =
      PMF.pure (stopOutNK 8 (fun i => (idx i, trial H u.pub u.trace s₀ lo hi i))) := by
    rw [running H u.pub u.trace s₀ lo hi hl hh, stop_eq_pure_stopOutNK]
  have hdrv : V2.Coupling.NK.driver H u.pub u.trace s₀ =
      stopOutNK 8 (fun i => (idx i, trial H u.pub u.trace s₀ lo hi i)) :=
    (PMF.mem_support_pure_iff _ _).mp (by rw [← hrun]; simp)
  have hitem : (fun i : Fin 8 => item (steps H req (fun _ => u) lo hi () s₀ i)) =
      (fun i : Fin 8 => (idx i, trial H u.pub u.trace s₀ lo hi i)) := by
    funext i; rfl
  rcases reserveRunNK_out_cases H 8 (steps H req (fun _ => u) lo hi () s₀) [] with href | hst
  · rw [href]
    exact observeNK_isNonPublished_of_isFailure refused rfl
  · rw [hst, hitem, ← hdrv]
    exact observeNK_isNonPublished_of_isFailure _ hf

private def trivialPlanNK : Plan := fun p s =>
  ⟨s.sequential, List.finRange (count p), fun k => List.mem_finRange k⟩

private def serialPoolNK (H : MultiRho3.Hash) (rust : Unit → V2.Coupling.NK.InputPair)
    (lo hi : SharedLoPoints) : Adaptive.Pool H rust lo hi where
  jobs j s _ i := .stop (trial H (rust j).pub (rust j).trace s lo hi i)
  plans _ _ _ := PMF.pure (fun _ => trivialPlanNK)
  link _ _ _ _ := rfl

private theorem reqNK_eq_honestReq (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀)) :
    reqNK e₀ D₀ (fun _ _ : Unit => pay) (fun _ _ : Unit => valid) () () = honestReq pay valid := by
  unfold reqNK arithNK actOfNK traceNK logicalNK rowsNK honestReq honestCoeffWitness honestRows
  rfl

/-- Single-step (`n = 1, r = 0`) non-publication bound for the translated PIN-8 prover driver
`V2.Coupling.NK.driver`, proved via `Compare7NK.comparisonNK`, `Compare7NK.distanceNK_single`,
`GuardSZ.failure12NK`, and `ArithDecisionBridgeNK.decision15_arithmetic_exact_nk`. -/
theorem single_step_driver_nonpub_bound_nk
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (u : V2.Coupling.NK.InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (V2.Coupling.NK.Fifteen.Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocationsNK lo hi) :
    let U := singleStepTable pay valid
    let H := Adaptive.oracle (fun _ : Unit => U) (n := 1) ()
    V2.ZK3.Honest.chance (coins U 1) (fun z =>
        V2.Retry5.NK.isFailure (V2.Coupling.NK.driver (H z) u.pub u.trace (z.2 0)) = true) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 + privacyLimitWithSeedNK := by
  intro U H
  let payK : Unit → Unit → Wire.PublicPayment := fun _ _ => pay
  let validK : ∀ (_ : Unit) (_ : Unit),
      ValidTrace (Payment.baseNK (Wire.statement (payK () ())).statement D₀) := fun _ _ => valid
  let rustK : Unit → Unit → V2.Coupling.NK.InputPair := fun _ _ => u
  let clientK : Unit → Wire.Client Unit Wire.Result 1 0 := fun _ => singleStepClient
  let extraK : Unit → Finset Bytes := fun _ =>
    Wire.scope (compileWithNK layoutNK e₀ (flagCallsNK (honestReq pay valid)))
  let other : V2.Retry5.NK.Output → Wire.Result := fun _ => Wire.Result.exhausted
  let S := walletTableNK e₀ layoutNK D₀ payK validK clientK extraK
  let pool : ∀ x z, Adaptive.Pool (Adaptive.oracle S x (n := 1) z) (rustK x) lo hi :=
    fun x z => serialPoolNK (Adaptive.oracle S x z) (rustK x) lo hi
  have hcmp := comparisonNK e₀ layoutNK (PMF.pure ()) D₀ payK validK clientK extraK
    rustK lo hi other pool allocP.shared_lo_1024 allocP.shared_lo_256
  -- Discharge `Adaptive.mismatch = 0` directly from `decision15_arithmetic_exact_nk`
  have hmis0 : Adaptive.mismatch (PMF.pure ()) e₀ layoutNK lo hi S
      (reqNK e₀ D₀ payK validK) rustK clientK = 0 := by
    unfold Adaptive.mismatch V2.ZK3.avg
    rw [Fintype.sum_unique]
    simp only [PMF.pure_apply, ite_true, ENNReal.toReal_one, one_mul]
    unfold V2.ZK3.Honest.chance V2.ZK3.avg
    apply Finset.sum_eq_zero
    intro z _
    have hacc : Adaptive.sampled e₀ layoutNK (Adaptive.oracle S () z)
        (reqNK e₀ D₀ payK validK ()) singleStepClient z.2 →
        Adaptive.accurate e₀ layoutNK (Adaptive.oracle S () z)
        (reqNK e₀ D₀ payK validK ()) (rustK ()) lo hi singleStepClient z.2 := by
      intro hsamp
      unfold singleStepClient Adaptive.sampled at hsamp
      unfold singleStepClient Adaptive.accurate
      refine ⟨hsamp.1, ?_, trivial⟩
      have hbr : V2.Coupling.NK.Fifteen.branches (Adaptive.oracle S () z) u.pub u.trace (z.2 0) lo hi
          e₀ layoutNK (reqNK e₀ D₀ payK validK () ()) :=
        V2.Coupling.NK.Fifteen.decision (Adaptive.oracle S () z) u.pub u.trace (z.2 0) lo hi
          e₀ layoutNK (reqNK e₀ D₀ payK validK () ()) fun j hlj => by
            exact decision15_arithmetic_exact_nk D₀ pay hfp valid u htrans hpub_ex hcols
              lo hi allocP (Adaptive.oracle S () z) (z.2 0) j hlj
      exact (stageIff _ _ _ _ _ _ _ _ _).mpr ((V2.Coupling.NK.Fifteen.attempt _ _ _ _ _ _ _ _ _).mp hbr)
    have hneg : ¬ (Adaptive.sampled e₀ layoutNK (Adaptive.oracle S () z)
        (reqNK e₀ D₀ payK validK ()) (clientK ()) z.2 ∧
      ¬ Adaptive.accurate e₀ layoutNK (Adaptive.oracle S () z)
        (reqNK e₀ D₀ payK validK ()) (rustK ()) lo hi (clientK ()) z.2) :=
      fun h => h.2 (hacc h.1)
    simp [hneg]
  rw [hmis0, add_zero] at hcmp
  have hdist : D_NK 1 0 + R3.cost 0 (8 * 1) ≤ privacyLimitWithSeedNK :=
    distanceNK_single (r := 0) (by decide)
  have htv := (hcmp.mono hdist) (fun p => PMF.pure (isNonPublishedNK p.2))
  have hideal := ideal_single_step_nonpub_bound_nk pay
  have hreal_yes : V2.ZK3.yes ((threaded lo hi other (PMF.pure ()) S (reqNK e₀ D₀ payK validK)
      rustK clientK pool).bind fun p => PMF.pure (isNonPublishedNK p.2)) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 + privacyLimitWithSeedNK := by
    have hle := (le_abs_self _).trans htv
    linarith only [hle, hideal]
  refine le_trans ?_ hreal_yes
  have hthr_eq : V2.ZK3.yes ((threaded lo hi other (PMF.pure ()) S (reqNK e₀ D₀ payK validK)
      rustK clientK pool).bind fun p => PMF.pure (isNonPublishedNK p.2)) =
      V2.ZK3.Honest.chance (coins U 1) (fun z =>
        isNonPublishedNK (V2.Coupling.NK.observe other
          (reserveRun (H z) 8 (steps (H z) (reqNK e₀ D₀ payK validK ()) (rustK ()) lo hi () (z.2 0)) []).out) = true) := by
    unfold threaded
    simp only [serialise, PMF.pure_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [V2.ZK3.yes_bind]
    unfold V2.ZK3.Honest.chance V2.ZK3.avg
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    dsimp only [clientK, singleStepClient]
    simp only [Adaptive.wallet, PMF.pure_bind]
    have hH : Adaptive.oracle S () z = H z := rfl
    rw [hH]
    by_cases hnp : isNonPublishedNK (V2.Coupling.NK.observe other
        (reserveRun (H z) 8 (steps (H z) (reqNK e₀ D₀ payK validK ()) (rustK ()) lo hi () (z.2 0)) []).out) = true
    · simp [hnp, V2.ZK3.yes]
    · have hnpf : isNonPublishedNK (V2.Coupling.NK.observe other
        (reserveRun (H z) 8 (steps (H z) (reqNK e₀ D₀ payK validK ()) (rustK ()) lo hi () (z.2 0)) []).out) = false := by
        simpa using hnp
      simp [hnp, hnpf, V2.ZK3.yes]
  rw [hthr_eq]
  unfold V2.ZK3.Honest.chance V2.ZK3.avg
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  dsimp only
  by_cases hf : V2.Retry5.NK.isFailure (V2.Coupling.NK.driver (H z) u.pub u.trace (z.2 0)) = true
  · rw [if_pos hf, if_pos (reserveRunNK_isNonPublished_of_driver_isFailure (H z)
      (reqNK e₀ D₀ payK validK ()) u lo hi allocP.shared_lo_1024 allocP.shared_lo_256 (z.2 0) hf)]
  · rw [if_neg hf]
    split_ifs <;> norm_num

/-- **Single-step (`n = 1, r = 0`) real translated wallet (`realOut`) non-publication bound**:
directly instantiates `Client7NK.client7_nk` and `GuardSZ.failure12NK` onto the real translated
PIN-8 wallet execution `Runtime.NK.executionNK` / `Client.drive` (`realOut`). -/
theorem single_step_wallet_realOut_nonpub_bound_nk
    (pay : Wire.PublicPayment)
    (args : ArgsNK)
    (honest : Inputs8NK (fun _ _ : Unit => pay) (fun _ _ : Unit => args))
    (extra : Unit → Finset Bytes)
    (lo hi : SharedLoPoints)
    (other : V2.Retry5.NK.Output → Wire.Result)
    (io : V2.ClientProof.Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (plans : ∀ x, MultiRho3.Randomness
        (tableOfNK D₀ (fun _ _ : Unit => pay) (fun _ _ : Unit => args) honest
          (fun _ : Unit => singleStepClient) extra x) 1 →
      Unit → Digest → V2.Coupling.NK.Fifteen.Client.Disk → PMF (Fin 8 → Plan))
    (cb : ∀ x, MultiRho3.Randomness
        (tableOfNK D₀ (fun _ _ : Unit => pay) (fun _ _ : Unit => args) honest
          (fun _ : Unit => singleStepClient) extra x) 1 → CallbacksNK Unit)
    (alloc : HonestDeviceAllocations10NK w lo hi)
    (published : ∀ x z,
      publicationNK
        (Adaptive.oracle
          (tableOfNK D₀ (fun _ _ : Unit => pay) (fun _ _ : Unit => args) honest
            (fun _ : Unit => singleStepClient) extra) (n := 1) x z)
        mode (supplyOf w) (cb x z)) :
    let S := tableOfNK D₀ (fun _ _ : Unit => pay) (fun _ _ : Unit => args) honest
      (fun _ : Unit => singleStepClient) extra
    let realOut : PMF (Unit × Wire.Result) :=
      (coins (S ()) 1).bind fun z =>
        let Hx := Adaptive.oracle S (n := 1) () z
        let exec := executionNK Hx io mode (fun _ => args)
          (stOf (fun _ _ : Unit => pay) (fun _ _ : Unit => args) honest.toInputsR16NK ())
          (trOf (fun _ _ : Unit => pay) (fun _ _ : Unit => args) honest.toInputsR16NK ())
          (supplyOf w) (plans () z) (cb () z)
        (V2.Coupling.NK.Fifteen.Client.drive Hx exec other singleStepClient z.2 []).map fun v => ((), v)
    V2.ZK3.yes (realOut.bind fun p => PMF.pure (isNonPublishedNK p.2)) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 + privacyLimitWithSeedNK := by
  intro S realOut
  have hcl := client7_nk (PMF.pure ()) D₀ (fun _ _ : Unit => pay) (fun _ _ : Unit => args)
    honest (fun _ : Unit => singleStepClient) extra lo hi other io mode w plans cb alloc published
  simp only [PMF.pure_bind] at hcl
  have hdist : distanceNK 1 0 ≤ privacyLimitWithSeedNK := distanceNK_single (r := 0) (by decide)
  have htv : |V2.ZK3.yes (realOut.bind fun p => PMF.pure (isNonPublishedNK p.2)) -
      V2.ZK3.yes ((Adaptive.simulation e₀ (PMF.pure ()) (fun _ _ : Unit => pay)
        (fun _ : Unit => singleStepClient)).bind fun p => PMF.pure (isNonPublishedNK p.2))| ≤
      privacyLimitWithSeedNK :=
    (hcl.mono hdist) (fun p => PMF.pure (isNonPublishedNK p.2))
  have hideal := ideal_single_step_nonpub_bound_nk pay
  have hle := (le_abs_self _).trans htv
  linarith only [hle, hideal]

/-! ### 4. Single-step (`n = 1, r = 0`) failed-seed bound (`SeedRejectedNK`) -/

private theorem yes_bind_eq_zero_nk {A : Type} (p : PMF A) (f : A → PMF Bool)
    (h : ∀ a ∈ p.support, V2.ZK3.yes (f a) = 0) : V2.ZK3.yes (p.bind f) = 0 := by
  unfold V2.ZK3.yes
  rw [PMF.bind_apply]
  have : ∀ a, p a * f a true = 0 := by
    intro a
    by_cases ha : p a = 0
    · simp [ha]
    · have := h a ((PMF.mem_support_iff _ _).mpr ha)
      unfold V2.ZK3.yes at this
      have h0 : f a true = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).mp this with h | h
        · exact h
        · exact absurd h (PMF.apply_ne_top _ _)
      simp [h0]
  simp [this]

/-- Single-step (`n = 1, r = 0`) failed-seed probability bound:
`Pr[SeedRejectedNK] ≤ 620901 / 10^45`, proved directly via `Compare7NK.balancedNK` and
`Adaptive.supported`. -/
theorem single_step_seedRejected_bound_nk
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀)) :
    let U := singleStepTable pay valid
    let H := Adaptive.oracle (fun _ : Unit => U) (n := 1) ()
    V2.ZK3.Honest.chance (coins U 1) (fun z => SeedRejectedNK pay valid (H z) (z.2 0)) ≤
      620901 / 10 ^ 45 := by
  intro U H
  let payK : Unit → Unit → Wire.PublicPayment := fun _ _ => pay
  let validK : ∀ (_ : Unit) (_ : Unit),
      ValidTrace (Payment.baseNK (Wire.statement (payK () ())).statement D₀) := fun _ _ => valid
  let clientK : Unit → Wire.Client Unit Wire.Result 1 0 := fun _ => singleStepClient
  let extraK : Unit → Finset Bytes := fun _ =>
    Wire.scope (compileWithNK layoutNK e₀ (flagCallsNK (honestReq pay valid)))
  let S := walletTableNK e₀ layoutNK D₀ payK validK clientK extraK
  have hb := balancedNK e₀ layoutNK (PMF.pure ()) D₀ payK validK
    (fun x => Adaptive.mark (clientK x) True) S
    (walletTableNK_closed e₀ layoutNK D₀ payK validK clientK extraK)
    (walletTableNK_complete e₀ layoutNK D₀ payK validK clientK extraK)
    (walletTableNK_scope e₀ layoutNK D₀ payK validK clientK extraK)
    (walletTableNK_footprint e₀ layoutNK D₀ payK validK clientK extraK)
  let test : Unit × Option Wire.Result → PMF Bool := fun p => PMF.pure (decide (p.2 = none))
  have hd := hb test
  simp only [Adaptive.balanced, PMF.pure_bind, PMF.bind_bind, PMF.bind_map] at hd
  have hsim : V2.ZK3.yes ((Adaptive.simulation e₀ (PMF.pure ()) payK
      fun x => Adaptive.mark (clientK x) True).bind test) = 0 := by
    have hsw : swapClient8 (Adaptive.mark (clientK ()) True) =
        Adaptive.mark (clientK ()) True := rfl
    unfold Adaptive.simulation
    simp only [PMF.pure_bind, PMF.bind_map, Function.comp_def, test]
    rw [hsw, Adaptive.unmarked, PMF.bind_map]
    apply yes_bind_eq_zero_nk
    intro y _
    simp [V2.ZK3.yes]
  have hmk : ∀ z : MultiRho3.Randomness U 1,
      V2.ZK3.yes ((Adaptive.reference e₀ layoutNK (H z) (reqNK e₀ D₀ payK validK ())
          (Adaptive.mark singleStepClient True) z.2).bind (test ∘ fun y => ((), y))) =
        if ¬ Adaptive.sampled e₀ layoutNK (H z) (reqNK e₀ D₀ payK validK ())
          singleStepClient z.2 then 1 else 0 := by
    intro z
    rw [Adaptive.marked]
    by_cases hs : Adaptive.sampled e₀ layoutNK (H z) (reqNK e₀ D₀ payK validK ()) singleStepClient z.2
    · simp [hs, test, PMF.bind_map, Function.comp_def, V2.ZK3.yes]
    · simp [hs, test, V2.ZK3.yes]
  have hl : V2.ZK3.yes ((coins (S ()) 1).bind fun a =>
        (Adaptive.reference e₀ layoutNK (Adaptive.oracle S () a) (reqNK e₀ D₀ payK validK ())
          (Adaptive.mark (clientK ()) True) a.2).bind (test ∘ fun y => ((), y))) =
      V2.ZK3.Honest.chance (coins U 1) (fun z =>
        ¬ Adaptive.sampled e₀ layoutNK (H z) (reqNK e₀ D₀ payK validK ()) singleStepClient z.2) := by
    have hEq : ((coins (S ()) 1).bind fun a =>
        (Adaptive.reference e₀ layoutNK (Adaptive.oracle S () a) (reqNK e₀ D₀ payK validK ())
          (Adaptive.mark (clientK ()) True) a.2).bind (test ∘ fun y => ((), y))) =
      ((coins U 1).bind fun z =>
        (Adaptive.reference e₀ layoutNK (H z) (reqNK e₀ D₀ payK validK ())
          (Adaptive.mark singleStepClient True) z.2).bind (test ∘ fun y => ((), y))) := rfl
    rw [hEq, V2.ZK3.yes_bind]
    unfold V2.ZK3.Honest.chance V2.ZK3.avg
    apply Finset.sum_congr rfl
    intro z _
    dsimp only
    rw [hmk z]
    congr 1
    split_ifs <;> rfl
  rw [hl, hsim, sub_zero] at hd
  have hD : D_NK 1 0 ≤ 620901 / 10 ^ 45 := by
    have h1 := D_NK9_le_campaign (n := 1) (r := 0) (by decide) (by decide)
    exact le_of_lt h1.1
  have hns : V2.ZK3.Honest.chance (coins U 1) (fun z =>
      ¬ Adaptive.sampled e₀ layoutNK (H z) (reqNK e₀ D₀ payK validK ()) singleStepClient z.2) ≤
      620901 / 10 ^ 45 :=
    ((le_abs_self _).trans hd).trans hD
  refine le_trans ?_ hns
  unfold V2.ZK3.Honest.chance V2.ZK3.avg
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  dsimp only
  by_cases hsr : SeedRejectedNK pay valid (H z) (z.2 0)
  · have hns1 : ¬ Adaptive.sampled e₀ layoutNK (H z) (reqNK e₀ D₀ payK validK ()) singleStepClient z.2 := by
      intro hs
      unfold singleStepClient Adaptive.sampled at hs
      have hm : Adaptive.model e₀ layoutNK (H z) (reqNK e₀ D₀ payK validK ()) () (z.2 0) =
          Wire.serialise (finish12 e₀ (honestW pay valid (H z) (z.2 0)) (honestL pay valid (H z) (z.2 0))) := by
        unfold Adaptive.model Adaptive.tape Adaptive.digestAt honestL honestW V2.Coupling.NK.Fifteen.bundle
        rw [reqNK_eq_honestReq pay valid]
      rw [hm] at hs
      exact hs.1 hsr
    rw [ite_eq_left hsr, ite_eq_left hns1]
  · rw [ite_eq_right hsr]; split_ifs <;> norm_num

/-! ### 5. Single-step (`n = 1, r = 0`) disclosed-path collision bound (`HonestCollisionNK`) -/

private def StoreInjNK (h : Store) : Prop := ∀ k k' v, h k = some v → h k' = some v → k = k'
private def LogInNK (h : Store) (l : Log) : Prop := ∀ j k v, l j = some (k, v) → h k = some v

private theorem not_logCollisionNK {h : Store} {l : Log} (hi : StoreInjNK h) (hl : LogInNK h l) :
    ¬ LogCollisionNK l := by
  rintro ⟨j, j', k, k', v, h1, h2, hne⟩
  exact hne (hi k k' v (hl j k v h1) (hl j' k' v h2))

private theorem chance_eq_yes_nk {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    V2.ZK3.Honest.chance (uniformOfFintype A) P =
      V2.ZK3.yes ((uniformOfFintype A).bind fun a => PMF.pure (decide (P a))) := by
  rw [V2.ZK3.yes_bind]
  unfold V2.ZK3.Honest.chance
  congr 1; funext a
  by_cases ha : P a <;> simp [ha, V2.ZK3.yes]

private theorem chance_le_one_nk {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    V2.ZK3.Honest.chance (uniformOfFintype A) P ≤ 1 := by
  rw [chance_eq_yes_nk]; exact V2.SimSound3.yes_le_one _

private theorem sum_uniform_toReal_nk {A : Type} [Fintype A] [Nonempty A] :
    ∑ a : A, (uniformOfFintype A a).toReal = 1 := by
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem avg_uniform_le_chance_add_nk {A : Type} [Fintype A] [Nonempty A]
    (P : A → Prop) (f : A → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h1 : ∀ a, f a ≤ 1) (h0 : ∀ a, ¬ P a → f a ≤ C) :
    V2.ZK3.avg (uniformOfFintype A) f ≤ V2.ZK3.Honest.chance (uniformOfFintype A) P + C := by
  unfold V2.ZK3.avg V2.ZK3.Honest.chance
  have hpt : ∀ a : A, f a ≤ (if P a then (1 : ℝ) else 0) + C := fun a => by
    by_cases hp : P a
    · rw [if_pos hp]; linarith [h1 a]
    · rw [if_neg hp, zero_add]; exact h0 a hp
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg).trans ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniform_toReal_nk, one_mul]
  apply le_of_eq
  apply congrArg (· + C)
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P a <;> simp [hp]

private theorem avg_uniform_le_const_nk {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) (C : ℝ)
    (h : ∀ a, f a ≤ C) : V2.ZK3.avg (uniformOfFintype A) f ≤ C := by
  unfold V2.ZK3.avg
  calc ∑ a : A, (uniformOfFintype A a).toReal * f a
      ≤ ∑ a : A, (uniformOfFintype A a).toReal * C :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = C := by rw [← Finset.sum_mul, sum_uniform_toReal_nk, one_mul]

private theorem chance_uniform_card_nk {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    V2.ZK3.Honest.chance (uniformOfFintype A) P =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card A : ℝ) := by
  unfold V2.ZK3.Honest.chance V2.ZK3.avg
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    zero_mul, add_zero, div_eq_mul_inv, mul_comm]

private theorem scope_ask_sub_nk {V : Type} {n r : ℕ} (k : Bytes)
    (t : Digest → Game V n r) (R : Finset Bytes)
    (h : Wire.scope (.ask k t : Game V n (r + 1)) ⊆ R) : k ∈ R ∧ ∀ z, Wire.scope (t z) ⊆ R := by
  have hs : Wire.scope (.ask k t : Game V n (r + 1)) = insert k (Wire.gather fun z => Wire.scope (t z)) := rfl
  rw [hs] at h
  refine ⟨h (Finset.mem_insert_self _ _), fun z x hx => h (Finset.mem_insert_of_mem ?_)⟩
  exact Wire.belongs (fun z => Wire.scope (t z)) z x hx

/-- Adaptive birthday collision bound for `fillNK` over a uniform table on `R`. -/
theorem fillNK_birthday (e : Fin orderF ≃ Sound.F) (c : Request) (a : Coins) (R : Finset Bytes) :
    ∀ (m : ℕ) (p : Fin m → Event) (h : Store) (l : Log) (S : Finset Bytes),
      Wire.scope (driveNK e c a (fun _ => (.done (PMF.pure ()) : Game Unit 0 0)) m p l) ⊆ R →
      (∀ k, h k ≠ none → k ∈ S) → StoreInjNK h → LogInNK h l →
      V2.ZK3.Honest.chance (uniformOfFintype (Deferred.Table R))
        (fun t => LogCollisionNK (fillNK e c a (Deferred.oracle R h t) m p l)) ≤
        ((m : ℝ) * S.card + (m : ℝ) * (m - 1) / 2) / (radix : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro p h l S _ _ hi hl
    have hno : ¬ LogCollisionNK l := not_logCollisionNK hi hl
    have h0 : V2.ZK3.Honest.chance (uniformOfFintype (Deferred.Table R))
        (fun t => LogCollisionNK (fillNK e c a (Deferred.oracle R h t) 0 p l)) = 0 := by
      unfold V2.ZK3.Honest.chance V2.ZK3.avg
      apply Finset.sum_eq_zero
      intro t _
      have : ¬ LogCollisionNK (fillNK e c a (Deferred.oracle R h t) 0 p l) := hno
      simp [this]
    rw [h0]; simp
  | succ m ih =>
    intro p h l S hsc hS hi hl
    let u := nextNK e c a l (p 0)
    let k := askKey c u
    have hdr : driveNK e c a (fun _ => (.done (PMF.pure ()) : Game Unit 0 0)) (m + 1) p l =
        (.ask k (fun z => driveNK e c a (fun _ => (.done (PMF.pure ()) : Game Unit 0 0)) m
          (Fin.tail p) (record l (p 0) u z)) : Game Unit 0 (0 + m + 1)) := rfl
    rw [hdr] at hsc
    obtain ⟨hkR, hz⟩ := scope_ask_sub_nk k _ R hsc
    have hrec : ∀ (h' : Store) (z : Digest), (h' k = some z) → LogInNK h' l →
        LogInNK h' (record l (p 0) u z) := by
      intro h' z hz' hl' j k0 v hj
      by_cases hjp : j = p 0
      · subst hjp
        simp only [record, Function.update_self] at hj
        cases hu : u with
        | none => rw [hu] at hj; simp at hj
        | some b =>
          rw [hu] at hj
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨hb, hv⟩ := hj
          have : k = k0 := by
            show askKey c u = k0
            rw [hu]; simp only [askKey, Option.getD_some]; exact hb
          rw [← this, ← hv]; exact hz'
      · simp only [record, Function.update_of_ne hjp] at hj
        exact hl' j k0 v hj
    have hrw : V2.ZK3.Honest.chance (uniformOfFintype (Deferred.Table R))
        (fun t => LogCollisionNK (fillNK e c a (Deferred.oracle R h t) (m + 1) p l)) =
        V2.ZK3.avg (uniformOfFintype Digest) (fun z =>
          V2.ZK3.Honest.chance (uniformOfFintype (Deferred.Table R))
            (fun t => LogCollisionNK (fillNK e c a (Deferred.oracle R (Deferred.save R h k z) t) m
              (Fin.tail p) (record l (p 0) u (Deferred.response R h k z))))) := by
      rw [chance_eq_yes_nk]
      have hr := Deferred.read R h k (fun d H' =>
        (PMF.pure (decide (LogCollisionNK (fillNK e c a H' m (Fin.tail p) (record l (p 0) u d)))) : PMF Bool))
      refine (congrArg V2.ZK3.yes hr).trans ?_
      rw [V2.ZK3.yes_bind]
      unfold V2.ZK3.avg
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      exact (chance_eq_yes_nk _).symm
    rw [hrw]
    rcases hkh : h k with _ | d0
    · have hresp : ∀ z, Deferred.response R h k z = z := by intro z; simp [Deferred.response, hkh, hkR]
      have hsave : ∀ z, Deferred.save R h k z = Function.update h k (some z) := by
        intro z; simp [Deferred.save, hresp]
      simp only [hresp, hsave]
      let C : ℝ := ((m : ℝ) * (S.card + 1) + (m : ℝ) * (m - 1) / 2) / (radix : ℝ)
      have hC : 0 ≤ C := by
        have hrad : (0 : ℝ) < radix := by unfold radix; positivity
        apply div_nonneg _ hrad.le
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp
        · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
          have : (0 : ℝ) ≤ (m : ℝ) * (m - 1) := mul_nonneg (by linarith) (by linarith)
          have : (0 : ℝ) ≤ (m : ℝ) * (S.card + 1) := by positivity
          linarith
      have hbad : V2.ZK3.Honest.chance (uniformOfFintype Digest) (fun z => ∃ k', h k' = some z) ≤
          (S.card : ℝ) / (radix : ℝ) := by
        rw [chance_uniform_card_nk]
        have hcard : (Finset.univ.filter (fun z : Digest => ∃ k', h k' = some z)).card ≤ S.card := by
          calc _ ≤ (S.image fun k' => (h k').getD 0).card := by
                apply Finset.card_le_card
                intro z hz'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
                obtain ⟨k', hk'⟩ := hz'
                refine Finset.mem_image.mpr ⟨k', hS k' (by simp [hk']), by simp [hk']⟩
            _ ≤ S.card := Finset.card_image_le
        have hfc : Fintype.card Digest = radix := by unfold Digest; exact Fintype.card_fin _
        rw [hfc]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by unfold radix; positivity)
      refine (avg_uniform_le_chance_add_nk (fun z => ∃ k', h k' = some z) _ C hC
        (fun z => chance_le_one_nk _) ?_).trans ?_
      · intro z hzb
        push Not at hzb
        have hi' : StoreInjNK (Function.update h k (some z)) := by
          intro k1 k2 v h1 h2
          by_cases e1 : k1 = k <;> by_cases e2 : k2 = k
          · rw [e1, e2]
          · subst e1
            simp only [Function.update_self, Option.some.injEq] at h1
            rw [Function.update_of_ne e2] at h2
            exact absurd (h1 ▸ h2) (hzb k2)
          · subst e2
            simp only [Function.update_self, Option.some.injEq] at h2
            rw [Function.update_of_ne e1] at h1
            exact absurd (h2 ▸ h1) (hzb k1)
          · rw [Function.update_of_ne e1] at h1
            rw [Function.update_of_ne e2] at h2
            exact hi k1 k2 v h1 h2
        have hS' : ∀ k', Function.update h k (some z) k' ≠ none → k' ∈ insert k S := by
          intro k' hk'
          by_cases e1 : k' = k
          · rw [e1]; exact Finset.mem_insert_self _ _
          · rw [Function.update_of_ne e1] at hk'
            exact Finset.mem_insert_of_mem (hS k' hk')
        have hl0 : LogInNK (Function.update h k (some z)) l := by
          intro j k0 v hj
          have := hl j k0 v hj
          have hne : k0 ≠ k := by intro hk0; rw [hk0, hkh] at this; cases this
          rw [Function.update_of_ne hne]; exact this
        have hl' := hrec (Function.update h k (some z)) z (by simp) hl0
        have := ih (Fin.tail p) (Function.update h k (some z)) (record l (p 0) u z) (insert k S)
          (hz z) hS' hi' hl'
        refine this.trans ?_
        apply div_le_div_of_nonneg_right _ (by unfold radix; positivity)
        have hc : ((insert k S).card : ℝ) ≤ S.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith
      · rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        have hrad : (0 : ℝ) < radix := by unfold radix; positivity
        have : (S.card : ℝ) / radix + C = (((m : ℝ) + 1) * S.card + ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2) / radix := by
          simp only [C]; field_simp; ring
        linarith [hbad]
    · have hresp : ∀ z, Deferred.response R h k z = d0 := by intro z; simp [Deferred.response, hkh]
      have hsave : ∀ z, Deferred.save R h k z = h := by
        intro z; simp only [Deferred.save, hresp]; exact Function.update_eq_self_iff.mpr hkh.symm
      simp only [hresp, hsave]
      have hl' := hrec h d0 hkh hl
      have := ih (Fin.tail p) h (record l (p 0) u d0) S (hz d0) hS hi hl'
      refine (avg_uniform_le_const_nk _ _ (fun _ => this)).trans ?_
      apply div_le_div_of_nonneg_right _ (by unfold radix; positivity)
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hs : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      nlinarith

private theorem pathCollisionNK_finish12 (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log)
    (h : PathCollisionNK (finish12 e w l)) : LogCollisionNK l := by
  unfold finish12 at h
  split_ifs at h with h1 h2 h3
  · unfold conclude at h
    split at h
    · exact h.elim
    · rename_i s hs
      obtain ⟨j, j', k, k', v, e1, e2, hne⟩ := h
      simp only [release] at e1 e2
      split_ifs at e1 e2 <;> first | exact ⟨j, j', k, k', v, e1, e2, hne⟩ | simp at e1 e2
  · exact h.elim
  · exact h.elim
  · exact h.elim

private theorem mem_gather_nk {A : Type} [Fintype A] {f : A → Finset Bytes} {x : Bytes}
    (h : x ∈ Wire.gather f) : ∃ j, x ∈ f j := by
  unfold Wire.gather at h
  simpa using h

private theorem scope_cast_nk {V : Type} {n r j : ℕ} (eq : r = j) (t : Game V n j) :
    Wire.scope (Eq.mpr (congrArg (Game V n) eq) t) = Wire.scope t := by
  subst eq; rfl

private theorem scope_driveNK_mono {V W : Type} {n r n' r' : ℕ}
    (e : Fin orderF ≃ Sound.F) (c : Request) (a : Coins)
    (k₁ : Log → Game V n r) (k₂ : Log → Game W n' r')
    (hk : ∀ l, Wire.scope (k₁ l) ⊆ Wire.scope (k₂ l)) :
    ∀ (m : ℕ) (p : Fin m → Event) (l : Log),
      Wire.scope (driveNK e c a k₁ m p l) ⊆ Wire.scope (driveNK e c a k₂ m p l)
  | 0, _, l => hk l
  | m + 1, p, l => by
    change insert _ (Wire.gather fun z => Wire.scope (driveNK e c a k₁ m (Fin.tail p) _)) ⊆
      insert _ (Wire.gather fun z => Wire.scope (driveNK e c a k₂ m (Fin.tail p) _))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      obtain ⟨z, hz⟩ := mem_gather_nk hx
      exact Wire.belongs _ z x (scope_driveNK_mono e c a k₁ k₂ hk m (Fin.tail p) _ hz)

private theorem scope_ask_pay_mem_nk {V : Type} {n r : ℕ}
    (k : Bytes) (b : Digest → MultiRho3.Batch)
    (sim : Digest → PMF Coins)
    (law : ∀ d, V2.ZK3.Close ((uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords).map (b d).emit)
      (sim d) Seeded.Strict.loss)
    (t : Digest → Coins → Game V n r)
    (d : Digest) (w : Forest.Derivation.Extended.Schedule.AllWords) :
    Wire.scope (t d ((b d).emit w)) ⊆
      Wire.scope (.ask k fun d' => .pay (b d') (sim d') (law d') fun a => t d' a) := by
  intro x hx
  unfold Wire.scope
  apply Finset.mem_insert_of_mem
  refine Wire.belongs _ d x ?_
  unfold Wire.scope
  refine Wire.belongs _ w x ?_
  exact Finset.mem_union_right _ hx

private theorem scope_issueNK_sub_compile (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
    (c : Request) (d : Digest) (w : Forest.Derivation.Extended.Schedule.AllWords) :
    Wire.scope (issueNK e ((MultiRho3.reordered π e c.publicInput d).emit w) c
      (fun y => .done (PMF.pure (decide (PathCollisionNK y))))) ⊆
    Wire.scope (compileWithNK π e (flagCallsNK c)) := by
  unfold flagCallsNK compileWithNK
  rw [scope_cast_nk (Online.single 0 0)]
  exact scope_ask_pay_mem_nk (List.ofFn c.publicInput.bytes)
    (fun u => MultiRho3.reordered π e c.publicInput u)
    (fun _ => Online.freshCoins e)
    (fun u => by rw [MultiRho3.reorderedLaw]; exact (V2.ZK3.Close.same _).mono (by rw [Seeded.Strict.floorValue]; positivity))
    (fun _ a => issueNK e a c fun y => .done (PMF.pure (decide (PathCollisionNK y)))) d w

private theorem avg_swap_nk {A B : Type} [Fintype A] [Fintype B] (p : PMF A) (q : PMF B) (g : A → B → ℝ) :
    V2.ZK3.avg p (fun a => V2.ZK3.avg q (fun b => g a b)) =
    V2.ZK3.avg q (fun b => V2.ZK3.avg p (fun a => g a b)) := by
  unfold V2.ZK3.avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- Single-step (`n = 1, r = 0`) honest disclosed-path collision bound:
`Pr[HonestCollisionNK] ≤ 1 / 2^179`, proved directly via `ReorderNK.reorderDistanceNK` at
`n = 1, r = 0` and `fillNK_birthday` (with `HeaderTransport.swapTable8` for `pin8Oracle`). -/
theorem single_step_path_collision_bound_nk
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀)) :
    let U := singleStepTable pay valid
    let H := Adaptive.oracle (fun _ : Unit => U) (n := 1) ()
    V2.ZK3.Honest.chance (coins U 1) (fun z => HonestCollisionNK pay valid (H z) (z.2 0)) ≤
      1 / (2 : ℝ) ^ 179 := by
  intro U H
  let c := honestReq pay valid
  let payK : Unit → Unit → Wire.PublicPayment := fun _ _ => pay
  let validK : ∀ (_ : Unit) (_ : Unit),
      ValidTrace (Payment.baseNK (Wire.statement (payK () ())).statement D₀) := fun _ _ => valid
  let clientK : Unit → Wire.Client Unit Wire.Result 1 0 := fun _ => singleStepClient
  let extraK : Unit → Finset Bytes := fun _ => Wire.scope (compileWithNK layoutNK e₀ (flagCallsNK c))
  have hclosed : HeaderClosed U := walletTableNK_closed e₀ layoutNK D₀ payK validK clientK extraK ()
  have hsub : Wire.scope (compileWithNK layoutNK e₀ (flagCallsNK c)) ⊆ U :=
    walletTableNK_extra e₀ layoutNK D₀ payK validK clientK extraK ()
  -- Apply `reorderDistanceNK` at `n = 1, r = 0`
  have hreord := reorderDistanceNK layoutNK e₀ (PMF.pure ()) (fun _ : Unit => flagCallsNK c)
    (fun _ : Unit => U) (fun _ => hsub) 0 0 0 (by decide)
  simp only [PMF.pure_bind] at hreord
  have h1 := hreord (fun b => PMF.pure b)
  -- Rewrite real side via `swapTable8` (measure-preserving bijection for `pin8Oracle`)
  have hreal_eq :
      V2.ZK3.yes (((uniformOfFintype (Deferred.Table U)).bind fun u =>
        (uniformOfFintype (Fin 1 → Digest)).bind fun s =>
          executeWithNK layoutNK e₀ (Deferred.oracle U start u) (flagCallsNK c) s).bind PMF.pure) =
      V2.ZK3.Honest.chance (coins U 1) (fun z => HonestCollisionNK pay valid (H z) (z.2 0)) := by
    have hsw := uniform_bind_perm (swapTable8 hclosed)
      (fun u => ((uniformOfFintype (Fin 1 → Digest)).bind fun s =>
        executeWithNK layoutNK e₀ (Deferred.oracle U start u) (flagCallsNK c) s).bind PMF.pure)
    rw [PMF.bind_bind, ← hsw]
    have heq_coins :
        ((uniformOfFintype (Deferred.Table U)).bind fun u =>
          ((uniformOfFintype (Fin 1 → Digest)).bind fun s =>
            executeWithNK layoutNK e₀ (Deferred.oracle U start (swapTable8 hclosed u)) (flagCallsNK c) s).bind PMF.pure) =
        (coins U 1).bind fun z => PMF.pure (decide (HonestCollisionNK pay valid (H z) (z.2 0))) := by
      unfold coins
      simp only [PMF.bind_bind, PMF.pure_bind]
      apply congrArg (PMF.bind _)
      funext u
      apply congrArg (PMF.bind _)
      funext s
      have hor : Deferred.oracle U start (swapTable8 hclosed u) = pin8Oracle (Deferred.oracle U start u) := by
        have h0 := oracle_swapTable8 hclosed start u
        have hs0 : swapStore8 start = start := rfl
        rw [hs0] at h0
        funext k; exact h0 k
      rw [hor]
      unfold flagCallsNK executeWithNK
      dsimp only
      rw [visitEqNK]
      unfold executeWithNK
      rw [PMF.pure_bind]
      congr 1; congr 1
      unfold resultOfNK HonestCollisionNK honestL honestW Stop12.log12 V2.Coupling.NK.Fifteen.bundle
      rw [← permSeed_pin8Oracle layoutNK e₀ c.publicInput (Deferred.oracle U start u) (s 0)]
      rfl
    rw [heq_coins, V2.ZK3.yes_bind]
    unfold V2.ZK3.Honest.chance V2.ZK3.avg
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    by_cases hp : HonestCollisionNK pay valid (H z) (z.2 0) <;> simp [hp, V2.ZK3.yes]
  -- Bound the ideal (`Secret.ideal (compileNK ...)`) side by `fillNK_birthday`
  have hideal_le :
      V2.ZK3.yes (((uniformOfFintype (Deferred.Table U)).bind fun u =>
        Secret.ideal (compileNK e₀ (flagCallsNK c)) (Deferred.oracle U start u)).bind PMF.pure) ≤
      (((8 * widthAttempt : ℕ) : ℝ) * (((8 * widthAttempt : ℕ) : ℝ) - 1) / 2) / (radix : ℝ) := by
    have hcomp_w : ∀ u : Deferred.Table U,
        (Secret.ideal (compileNK e₀ (flagCallsNK c)) (Deferred.oracle U start u)).bind PMF.pure =
        (uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords).bind fun w =>
          PMF.pure (decide (PathCollisionNK (resultOfNK e₀ (Deferred.oracle U start u) c
            ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w)))) := fun u => by
      rw [← idealWithNK layoutNK e₀ (Deferred.oracle U start u) (flagCallsNK c)]
      unfold flagCallsNK compileWithNK
      rw [Online.castIdeal (Online.single 0 0) _ (Deferred.oracle U start u),
        Online.stepAsk, Secret.payIdeal]
      unfold experiment
      rw [PMF.bind_bind]
      have hdrive : ∀ a : Coins,
          (Secret.ideal (issueNK e₀ a c fun y => compileWithNK layoutNK e₀ (.done (PMF.pure (decide (PathCollisionNK y)))))
            (Deferred.oracle U start u)).bind PMF.pure =
          PMF.pure (decide (PathCollisionNK (resultOfNK e₀ (Deferred.oracle U start u) c a))) := fun a => by
        rw [issueNK, dryDriveNK, Secret.ideal]
        simp only [compileWithNK, Secret.dry, PMF.bind_const, PMF.pure_bind, resultOfNK, logOfNK]
      have hstep :
          ((uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords).bind fun w =>
            (Secret.ideal (issueNK e₀ ((MultiRho3.reordered layoutNK e₀ c.publicInput
              (Deferred.oracle U start u (List.ofFn c.publicInput.bytes))).emit w) c fun y =>
                compileWithNK layoutNK e₀ (.done (PMF.pure (decide (PathCollisionNK y)))))
              (Deferred.oracle U start u)).bind PMF.pure) =
          ((uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords).bind fun w =>
            PMF.pure (decide (PathCollisionNK (resultOfNK e₀ (Deferred.oracle U start u) c
              ((MultiRho3.reordered layoutNK e₀ c.publicInput
                (Deferred.oracle U start u (List.ofFn c.publicInput.bytes))).emit w))))) := by
        apply congrArg (PMF.bind _)
        funext w
        exact hdrive _
      rw [hstep]
      have hlaw : (uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords).map
            (MultiRho3.reordered layoutNK e₀ c.publicInput
              (Deferred.oracle U start u (List.ofFn c.publicInput.bytes))).emit =
          (uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords).map
            (MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit :=
        (MultiRho3.reorderedLaw layoutNK e₀ c.publicInput _).trans
          (MultiRho3.reorderedLaw layoutNK e₀ c.publicInput 0).symm
      have hbind := congrArg (fun p : PMF Coins =>
          p.bind fun a => PMF.pure (decide (PathCollisionNK (resultOfNK e₀ (Deferred.oracle U start u) c a)))) hlaw
      simpa only [PMF.bind_map, Function.comp_def] using hbind
    have hstep_avg :
        V2.ZK3.yes (((uniformOfFintype (Deferred.Table U)).bind fun u =>
          Secret.ideal (compileNK e₀ (flagCallsNK c)) (Deferred.oracle U start u)).bind PMF.pure) =
        V2.ZK3.avg (uniformOfFintype (Deferred.Table U)) (fun u =>
          V2.ZK3.avg (uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords) (fun w =>
            if PathCollisionNK (resultOfNK e₀ (Deferred.oracle U start u) c
                ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w))
            then (1 : ℝ) else 0)) := by
      rw [PMF.bind_bind, V2.ZK3.yes_bind]
      unfold V2.ZK3.avg
      refine Finset.sum_congr rfl fun u _ => ?_
      apply congrArg (((uniformOfFintype (Deferred.Table U)) u).toReal * ·)
      dsimp only
      rw [hcomp_w u, V2.ZK3.yes_bind]
      unfold V2.ZK3.avg
      refine Finset.sum_congr rfl fun w _ => ?_
      apply congrArg (((uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords) w).toReal * ·)
      dsimp only
      by_cases hp : PathCollisionNK (resultOfNK e₀ (Deferred.oracle U start u) c
          ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w)) <;>
        simp [hp, V2.ZK3.yes]
    rw [hstep_avg]
    have hsw_avg :
        V2.ZK3.avg (uniformOfFintype (Deferred.Table U)) (fun u =>
          V2.ZK3.avg (uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords) (fun w =>
            if PathCollisionNK (resultOfNK e₀ (Deferred.oracle U start u) c
                ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w))
            then (1 : ℝ) else 0)) =
        V2.ZK3.avg (uniformOfFintype Forest.Derivation.Extended.Schedule.AllWords) (fun w =>
          V2.ZK3.avg (uniformOfFintype (Deferred.Table U)) (fun u =>
            if PathCollisionNK (resultOfNK e₀ (Deferred.oracle U start u) c
                ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w))
            then (1 : ℝ) else 0)) := by
      unfold V2.ZK3.avg
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hsw_avg]
    apply avg_uniform_le_const_nk
    intro w
    have hsc : Wire.scope (driveNK e₀ c ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w)
        (fun _ => (.done (PMF.pure ()) : Game Unit 0 0)) (8 * widthAttempt) order.symm (fun _ => none)) ⊆ U := by
      refine Finset.Subset.trans ?_ (Finset.Subset.trans (scope_issueNK_sub_compile layoutNK e₀ c 0 w) hsub)
      rw [issueNK]
      exact scope_driveNK_mono e₀ c ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w) _ _
        (fun _ x hx => by simp [Wire.scope] at hx) (8 * widthAttempt) order.symm (fun _ => none)
    have hb := fillNK_birthday e₀ c ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w) U
      (8 * widthAttempt) order.symm start (fun _ => none) ∅ hsc
      (by intro k hk; simp [start] at hk)
      (by intro k k' v h1; simp [start] at h1) (by intro j k v h1; simp at h1)
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add] at hb
    refine le_trans ?_ hb
    unfold V2.ZK3.Honest.chance V2.ZK3.avg
    apply Finset.sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    by_cases hp : PathCollisionNK (resultOfNK e₀ (Deferred.oracle U start u) c
        ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w))
    · have hlc : LogCollisionNK (fillNK e₀ c ((MultiRho3.reordered layoutNK e₀ c.publicInput 0).emit w)
          (Deferred.oracle U start u) (8 * widthAttempt) order.symm (fun _ => none)) := by
        have := pathCollisionNK_finish12 e₀ _ _ hp
        unfold logOfNK at this
        exact this
      rw [ite_eq_left hp, ite_eq_left hlc]
    · rw [ite_eq_right hp]; split_ifs <;> norm_num
  have hdiff := (abs_le.mp h1).2
  rw [hreal_eq] at hdiff
  have htot : V2.ZK3.Honest.chance (coins U 1) (fun z => HonestCollisionNK pay valid (H z) (z.2 0)) ≤
      (1 : ℝ) * Secret.cost internal 200 (Strict.limit 1 0 0 0) radix +
      (((8 * widthAttempt : ℕ) : ℝ) * (((8 * widthAttempt : ℕ) : ℝ) - 1) / 2) / (radix : ℝ) := by
    have hle := sub_le_iff_le_add.mp hdiff
    have hcast : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
    rw [hcast] at hle
    linarith only [hle, hideal_le]
  refine htot.trans ?_
  norm_num [Secret.cost, internal, Strict.limit, radix, widthAttempt, widthTree, V2.Sound.N,
    V2.ZK3.Hybrid.internal]

/-! ### 6. Composed single-step prover-to-verifier completeness (`< 42078 / 10^13`) -/

/-- Accepted single-step publication: the translated PIN-8 prover driver publishes a proof
`out` that is accepted by `AspisV2Pin8...verify_unobserved_with_slices` run on the oracle `H`. -/
def AcceptedPublicationNK (u : V2.Coupling.NK.InputPair)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (H : MultiRho3.Hash) (s : Digest) : Prop :=
  ∃ out ranks k,
    V2.Coupling.NK.driver H u.pub u.trace s = .ok (.Ok (out, ranks, k)) ∧
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      (V2.Complete9.OracleRevNK.pureDispatchNK (V2.Complete9.OracleRevNK.answer (V2.Coupling.block ∘ H)))
      pub_v o (alloc.vec.Vec.deref out) () = Result.ok (.Ok ())

private theorem chance_le_three_nk {α : Type} [Fintype α] (p : PMF α) (P Q R S : α → Prop)
    (h : ∀ z, P z → Q z ∨ R z ∨ S z) :
    V2.ZK3.Honest.chance p P ≤ V2.ZK3.Honest.chance p Q + V2.ZK3.Honest.chance p R + V2.ZK3.Honest.chance p S := by
  unfold V2.ZK3.Honest.chance V2.ZK3.avg
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have nq : (0 : ℝ) ≤ if Q z then 1 else 0 := by split_ifs <;> norm_num
  have nr : (0 : ℝ) ≤ if R z then 1 else 0 := by split_ifs <;> norm_num
  have ns : (0 : ℝ) ≤ if S z then 1 else 0 := by split_ifs <;> norm_num
  beta_reduce
  by_cases hp : P z
  · rw [ite_eq_left hp]
    rcases h z hp with h1 | h1 | h1
    · rw [ite_eq_left h1]; linarith
    · rw [ite_eq_left h1]; linarith
    · rw [ite_eq_left h1]; linarith
  · rw [ite_eq_right hp]; linarith

/-- **Single-step V2-PIN-8 prover-to-verifier completeness (`single_step_prover_verifier_completeness_nk`)**:
Over the single-step uniform oracle table `singleStepTable pay valid` and uniform 32-byte master
seed (`n = 1, r = 0`), with no inner verifier-acceptance premise and no `SHA` premise, the
probability that the translated V2-PIN-8 prover fails to publish a proof accepted by
`AspisV2Pin8...verify_unobserved_with_slices` (backed by the same random oracle) is strictly
below `42078 / 10^13 < 4208 / 10^12`. -/
theorem single_step_prover_verifier_completeness_nk
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (u : V2.Coupling.NK.InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (V2.Coupling.NK.Fifteen.Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocationsNK lo hi)
    (allocV : VerifierAllocations)
    (drop : V2.Refine.Rev.DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (inputs : InputBytesMatch pub_v o (Exchange.Strict.Run.publicBytes pay.data pay.envelope))
    (hvalid_v : StatementValid pub_v)
    (hstmt_v : StatementMatch pub_v pay.data.toStatement) :
    let U := singleStepTable pay valid
    let H := Adaptive.oracle (fun _ : Unit => U) (n := 1) ()
    V2.ZK3.Honest.chance (coins U 1) (fun z => ¬ AcceptedPublicationNK u pub_v o (H z) (z.2 0)) <
      42078 / 10 ^ 13 ∧
    V2.ZK3.Honest.chance (coins U 1) (fun z => ¬ AcceptedPublicationNK u pub_v o (H z) (z.2 0)) <
      4208 / 10 ^ 12 := by
  intro U H
  have h1 := single_step_driver_nonpub_bound_nk pay hfp valid u htrans hpub_ex hcols lo hi allocP
  have h2 := single_step_seedRejected_bound_nk pay valid
  have h3 := single_step_path_collision_bound_nk pay valid
  have hu := chance_le_three_nk (coins U 1)
    (fun z => ¬ AcceptedPublicationNK u pub_v o (H z) (z.2 0))
    (fun z => V2.Retry5.NK.isFailure (V2.Coupling.NK.driver (H z) u.pub u.trace (z.2 0)) = true)
    (fun z => SeedRejectedNK pay valid (H z) (z.2 0))
    (fun z => HonestCollisionNK pay valid (H z) (z.2 0))
    (fun z hz => by
      by_contra hcon
      push Not at hcon
      obtain ⟨hf, hs, hc⟩ := hcon
      apply hz
      have hf' : V2.Retry5.NK.isFailure (V2.Coupling.NK.driver (H z) u.pub u.trace (z.2 0)) = false := by
        simpa using hf
      exact honest_prover_driver_verified_oracle_nk pay hfp valid u htrans hpub_ex hcols lo hi
        allocP allocV drop chunks slices widen factor pub_v o inputs hvalid_v hstmt_v
        (H z) (z.2 0) hf' hs hc)
  have hsum : V2.ZK3.Honest.chance (coins U 1) (fun z => ¬ AcceptedPublicationNK u pub_v o (H z) (z.2 0)) ≤
      ((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70) +
        privacyLimitWithSeedNK + 620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 179 := by
    linarith only [hu, h1, h2, h3]
  have hnum : ((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70) +
      privacyLimitWithSeedNK + 620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 179 < 42078 / 10 ^ 13 := by
    unfold privacyLimitWithSeedNK privacyLimitNK seedCollisionLossNK
    norm_num
  exact ⟨hsum.trans_lt hnum, (hsum.trans_lt hnum).trans (by norm_num)⟩

#print axioms ideal_single_step_nonpub_bound_nk
#print axioms single_step_driver_nonpub_bound_nk
#print axioms single_step_wallet_realOut_nonpub_bound_nk
#print axioms single_step_seedRejected_bound_nk
#print axioms single_step_path_collision_bound_nk
#print axioms single_step_prover_verifier_completeness_nk

end V2.Complete9.HonestNK
