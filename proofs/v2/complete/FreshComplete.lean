import RetryBound
import ArithDecision
import OrderedBound15

/-!
# Fresh-Wallet Retry-Exhaustion Bound for the Translated V2-PIN-6 Prover (`FreshComplete`)

Transports the symbolic V2-PIN-6 retry-exhaustion and non-publication bounds of `RetryBound`
directly onto the translated PIN-5 Rust prover `AspisV2Prover.f5w24_prover.prove_f5w24_with_master_seed`
(`AspisV2Prover/Funs.lean`, SHA-256 `16506334...`) via `ArithDecision.decision15_arithmetic_exact`
and `OrderedBound15`.

For any canonical V2-PIN-6 payment (`PrivateTransfer` or `Withdrawal`, including zero-value change
and `cm[9] = 0` commitments under Option B3) and any valid witness trace `valid`, over a fresh
uniform random-oracle table and uniform 32-byte master seed:
- the probability that `prove_f5w24_with_master_seed` fails to publish a proof (covering
  `AttemptsExhausted`, `Transcript`, `Semantic`, `Entropy`, `Merkle`, `Parse`, `Relation`,
  `Query`, `Checkpoint`, `Allocation`, or divergence) is bounded by
  `(897443 / 10^7)^8 + 8 / 2^70 + 620901 / 10^45 + 1 / 2^211 < 420703 / 10^14`
  (`4.2078 × 10^-9`, strictly below `4208 / 10^12` and V1's `33 / 10,000`).

All 13 value-only Rust standard-library contracts are discharged unconditionally by `ArithStdLib`.
Only `HonestDeviceAllocations lo hi` (the three heap-allocation contracts `FreshInsert`, `Box27`,
and the tightened 262,144-byte `ReserveElemSize`-restricted `Reserve`, plus `SharedLoPoints.new`)
remains explicit.
-/

noncomputable section

namespace V2.Complete

open Aeneas Aeneas.Std AspisV2Prover f5w24_prover
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling V2.Coupling.Twelve V2.Coupling.Fourteen V2.Coupling.Fourteen.Adaptive
open V2.Coupling.Fourteen.Worker V2.Coupling.Fifteen V2.Coupling.Fifteen.Ordered
open V2.Coupling.Fifteen.Arith V2.Coupling.R3 V2.MultiRho3
open aspis_statement.pool_v1.f5w24_types
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] V2.Cost2.v2EquivF_comp MultiRho3.logOf Wire.Joint.realArith
  Wire.Attempted.coeffWitness V2.Helper3.rustActOf

/-! ### 1. Pointwise dominance: any failure of `driver` implies failure of `reserveRun` -/

private def stopOut : (n : ℕ) → (Fin n → U8 × Retry5.Trial) → Retry5.Output
  | 0, _ => exhausted
  | n + 1, f =>
    match Retry5.classify (f 0) with
    | .inl _ => stopOut n (Fin.tail f)
    | .inr o => o.getD exhausted

private theorem stop_eq_pure_stopOut :
    ∀ (n : ℕ) (f : Fin n → U8 × Retry5.Trial) (rs : List U8),
      ZK3.Hybrid.Lazy.stop Retry5.classify Retry5.finish n f rs = PMF.pure (stopOut n f)
  | 0, _, _ => rfl
  | n + 1, f, rs => by
    rw [ZK3.Hybrid.Lazy.stop, stopOut]
    cases h : Retry5.classify (f 0) with
    | inl a => exact stop_eq_pure_stopOut n (Fin.tail f) (rs ++ [a])
    | inr o => rfl

private theorem reserveRun_out_cases (H : MultiRho3.Hash) :
    ∀ (n : ℕ) (x : Fin n → Step) (d : List Bytes),
      (reserveRun H n x d).out = refused ∨
      (reserveRun H n x d).out = stopOut n (fun i => item (x i))
  | 0, _, _ => .inr rfl
  | n + 1, x, d => by
    unfold reserveRun
    by_cases hd : has d (x 0).key
    · rw [ite_eq_left hd]; exact .inl rfl
    · rw [ite_eq_right hd]
      dsimp only
      rw [stopOut]
      cases hc : Retry5.classify (item (x 0)) with
      | inr o => exact .inr rfl
      | inl a =>
        have ih := reserveRun_out_cases H n (Fin.tail x) (d ++ [record80 H d.length (x 0).key])
        have htail : (fun i => item (Fin.tail x i)) = Fin.tail (fun i => item (x i)) := rfl
        rw [htail] at ih
        exact ih

private theorem observe_isNonPublished_of_isFailure (o : Retry5.Output)
    (hf : Retry5.isFailure o = true) :
    isNonPublished (V2.Coupling.observe (fun _ => Wire.Result.exhausted) o) = true := by
  unfold Retry5.isFailure at hf
  unfold V2.Coupling.observe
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

private theorem reserveRun_isNonPublished_of_driver_isFailure
    (H : MultiRho3.Hash) (req : Unit → Online.Request) (u : InputPair)
    (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (s₀ : Digest)
    (hf : Retry5.isFailure (driver H u.pub u.trace s₀) = true) :
    isNonPublished
      (V2.Coupling.observe (fun _ => Wire.Result.exhausted)
        (reserveRun H 8 (steps H req (fun _ => u) lo hi () s₀) []).out) = true := by
  have hrun : PMF.pure (driver H u.pub u.trace s₀) =
      PMF.pure (stopOut 8 (fun i => (idx i, trial H u.pub u.trace s₀ lo hi i))) := by
    rw [running H u.pub u.trace s₀ lo hi hl hh, stop_eq_pure_stopOut]
  have hdrv : driver H u.pub u.trace s₀ =
      stopOut 8 (fun i => (idx i, trial H u.pub u.trace s₀ lo hi i)) :=
    (PMF.mem_support_pure_iff _ _).mp (by rw [← hrun]; simp)
  have hitem : (fun i : Fin 8 => item (steps H req (fun _ => u) lo hi () s₀ i)) =
      (fun i : Fin 8 => (idx i, trial H u.pub u.trace s₀ lo hi i)) := by
    funext i; rfl
  rcases reserveRun_out_cases H 8 (steps H req (fun _ => u) lo hi () s₀) [] with href | hst
  · rw [href]
    exact observe_isNonPublished_of_isFailure refused rfl
  · rw [hst, hitem, ← hdrv]
    exact observe_isNonPublished_of_isFailure _ hf

/-! ### 2. Single-payment fresh-wallet client extracting the first payment outcome -/

def ignoreRest : (m : ℕ) → Wire.Result → Wire.Client Unit Wire.Result m 0
  | 0, r => .done (PMF.pure r)
  | m + 1, r => .pay () fun _ => ignoreRest m r

def freshFirstClient : Wire.Client Unit Wire.Result nMax 0 :=
  .pay () fun r => ignoreRest (nMax - 1) r

private theorem wallet_ignoreRest (H : MultiRho3.Hash)
    (req : Unit → Online.Request) (rust : Unit → InputPair)
    (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result) :
    ∀ (m : ℕ) (r : Wire.Result) (s : Fin m → Digest) (file : List Bytes),
      Fourteen.Adaptive.wallet H req rust lo hi other (ignoreRest m r) s file = PMF.pure r
  | 0, r, _, _ => rfl
  | m + 1, r, s, file => by
    rw [ignoreRest, Fourteen.Adaptive.wallet]
    exact wallet_ignoreRest H req rust lo hi other m r (Fin.tail s) _

private theorem ideal_ignoreRest (e : Fin orderF ≃ F) (family : Unit → Wire.PublicPayment) :
    ∀ (m : ℕ) (r : Wire.Result) (h : Campaign.Deferred.Store),
      Fourteen.Adaptive.ideal e family (ignoreRest m r) h = PMF.pure r
  | 0, r, _ => rfl
  | m + 1, r, h => by
    rw [ignoreRest, Fourteen.Adaptive.ideal]
    have hfn : (fun o => Fourteen.Adaptive.ideal e family (ignoreRest m r) (publish h o)) =
        (fun _ => PMF.pure r) :=
      funext fun o => ideal_ignoreRest e family m r (publish h o)
    rw [hfn, PMF.bind_const]

private def trivialPlan : Plan := fun p s =>
  ⟨s.sequential, List.finRange (count p), fun k => List.mem_finRange k⟩

private def serialPool (H : MultiRho3.Hash) (rust : Unit → InputPair)
    (lo hi : SharedLoPoints) : Adaptive.Pool H rust lo hi where
  jobs j s _ i := .stop (trial H (rust j).pub (rust j).trace s lo hi i)
  plans _ _ _ := PMF.pure (fun _ => trivialPlan)
  link _ _ _ _ := rfl

/-! ### 3. Fresh-wallet retry-exhaustion and non-publication theorems for the translated V2-PIN-6 prover -/

/-- Exact finite random-oracle key universe covering the fresh-wallet single-payment experiment
for a canonical V2-PIN-6 payment `(pay, valid)`. -/
def freshTable (D : Geometry M F G) (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D)) :
    Finset Bytes :=
  V2.Coupling.Fifteen.table e₀ R3.FieldOrder.layout D (fun _ _ => pay) (fun _ _ => valid)
    (fun _ : Unit => freshFirstClient) (fun _ => ∅) ()

/-- **Headline fresh-wallet completeness / non-publication bound (abstract random oracle)**:
For ANY canonical V2-PIN-6 payment (`PrivateTransfer` or `Withdrawal`, including zero-value change
and `cm[9] = 0` under Option B3) and any valid witness trace `valid`, under
`HonestDeviceAllocations lo hi`, `TransitionOK u.pub`, `pay.fingerprints = pinnedFingerprints`,
and `hpub_ex`/`hcols`, the probability over a fresh uniform oracle table and uniform 32-byte master
seed that `driver` (the oracle-parameterized translation of
`AspisV2Prover.f5w24_prover.prove_f5w24_with_master_seed` at `16506334`) fails to publish a proof
is bounded by:
- `(897443 / 10^7)^8 + 8 / 2^70 + 620901 / 10^45 + 1 / 2^211`
- `< 42078 / 10^13` (`4.2078 × 10^-9`)
- `< 4208 / 10^12`
- `< 33 / 10,000` (V1 `CpAlignFinalAdopted` parity bar, beat by >784,000×). -/
theorem fresh_driver_noPublication_bound
    (D : Geometry M F G)
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (alloc : HonestDeviceAllocations lo hi) :
    let U := freshTable D pay valid
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
    let pFail := Honest.chance (coins U nMax) fun z =>
      Retry5.isFailure (driver (H z) u.pub u.trace (z.2 0)) = true
    pFail ≤ (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 +
        (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211) ∧
    pFail < 42078 / 10 ^ 13 ∧
    pFail < 4208 / 10 ^ 12 ∧
    pFail < 33 / 10000 := by
  intro U H pFail
  let payK : Unit → Unit → Wire.PublicPayment := fun _ _ => pay
  let validK : ∀ (_ : Unit) (_ : Unit),
      ValidTrace (Payment.Pin3.relation (Wire.statement (payK () ())).statement D) :=
    fun _ _ => valid
  let rustK : Unit → Unit → InputPair := fun _ _ => u
  let clientK : Unit → Wire.Client Unit Wire.Result nMax 0 := fun _ => freshFirstClient
  let extraK : Unit → Finset Bytes := fun _ => ∅
  let other : Retry5.Output → Wire.Result := fun _ => Wire.Result.exhausted
  let S := V2.Coupling.Fifteen.table e₀ R3.FieldOrder.layout D payK validK clientK extraK
  let pool : ∀ x z, Adaptive.Pool (Fourteen.Adaptive.oracle S x (n := nMax) z) (rustK x) lo hi :=
    fun x z => serialPool (Fourteen.Adaptive.oracle S x z) (rustK x) lo hi
  have hwal := V2.Coupling.Fifteen.wallet e₀ R3.FieldOrder.layout (PMF.pure ()) D payK validK clientK extraK
    rustK lo hi other pool alloc.shared_lo_1024 alloc.shared_lo_256 (Nat.zero_le _)
  have hest := Ordered.estimate e₀ (PMF.pure ()) D payK validK clientK extraK rustK lo hi
  -- Discharge `Ordered.discrepancy = 0` directly from `decision15_arithmetic_exact`
  have hal : ∀ (h : MultiRho3.Hash) {n k : ℕ} (t : Wire.Client Unit Wire.Result n k) (s : Fin n → Digest),
      Ordered.aligned e₀ lo hi h
        (requests (payK ()) (Twelve.payment e₀ D payK validK ())) (rustK ()) t s := by
    intro h n k t
    induction t with
    | done v => intro _; trivial
    | ask key f ih => intro s; exact ih (h key) s
    | pay j f ih =>
      intro s
      unfold Ordered.aligned
      refine ⟨fun i hlive12 => ?_, ih _ (Fin.tail s)⟩
      have hreq : requests (payK ()) (Twelve.payment e₀ D payK validK ()) j =
          ⟨(Wire.statement pay).bytes,
            Wire.Joint.realArith e₀ (Wire.statement pay)
              (Wire.Attempted.coeffWitness (R3.Witness.logical (R3.Witness.clean (fun c r => valid.1 c (Payment.number.symm r)))))
              (V2.Helper3.rustActOf (Wire.statement pay).statement
                (Wire.Attempted.coeffWitness (R3.Witness.logical (R3.Witness.clean (fun c r => valid.1 c (Payment.number.symm r))))))⟩ := by
        unfold requests Online.request Twelve.payment Twelve.rows; rfl
      rw [hreq] at hlive12 ⊢
      exact decision15_arithmetic_exact D pay hfp valid u htrans hpub_ex hcols lo hi alloc h (s 0) i hlive12
  have hdisc0 : Ordered.discrepancy e₀ (PMF.pure ()) D payK validK clientK extraK rustK lo hi = 0 := by
    unfold Ordered.discrepancy
    have hzero : ∀ x : Unit, Honest.chance (coins (S x) nMax)
        (fun z => sampled e₀ R3.FieldOrder.layout (Fourteen.Adaptive.oracle S x z)
            (requests (payK x) (Twelve.payment e₀ D payK validK x)) (clientK x) z.2 ∧
          ¬ Ordered.aligned e₀ lo hi (Fourteen.Adaptive.oracle S x z)
            (requests (payK x) (Twelve.payment e₀ D payK validK x)) (rustK x) (clientK x) z.2) = 0 := by
      intro x
      cases x
      simp [Honest.chance, avg, hal]
    simp only [avg, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, PMF.pure_apply_self,
      ENNReal.toReal_one, one_mul]
    exact hzero ()
  have hclose : Close
      (threaded lo hi other (PMF.pure ()) S
        (fun x => requests (payK x) (Twelve.payment e₀ D payK validK x)) rustK clientK pool)
      (simulation e₀ (PMF.pure ()) payK clientK)
      (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211) := by
    apply hwal.mono
    have h0 : Fourteen.Adaptive.mismatch (PMF.pure ()) e₀ R3.FieldOrder.layout lo hi S
        (fun x => requests (payK x) (Twelve.payment e₀ D payK validK x)) rustK clientK ≤ 0 := by
      rw [← hdisc0]; exact hest
    linarith
  -- Evaluate the binary test `test (_, res) = isNonPublished res`
  let test : Unit × Wire.Result → PMF Bool := fun p => PMF.pure (isNonPublished p.2)
  have hdiff := hclose test
  -- Simplify LHS: `yes (threaded.bind test)` equals `chance (coins U nMax) (fun z => isNonPublished (V2.Coupling.observe other (reserveRun ...).out) = true)`
  have hreal_eq : yes ((threaded lo hi other (PMF.pure ()) S
      (fun x => requests (payK x) (Twelve.payment e₀ D payK validK x)) rustK clientK pool).bind test) =
      Honest.chance (coins U nMax) (fun z =>
        isNonPublished (V2.Coupling.observe other
          (reserveRun (H z) 8 (steps (H z) (requests (payK ()) (Twelve.payment e₀ D payK validK ()))
            (rustK ()) lo hi () (z.2 0)) []).out) = true) := by
    unfold threaded
    simp only [PMF.pure_bind, PMF.bind_bind, PMF.bind_map, test]
    have hHS : ∀ z, H z = Fourteen.Adaptive.oracle S () z := fun _ => rfl
    have hpar : ∀ z : MultiRho3.Randomness U nMax,
        parallel (Fourteen.Adaptive.oracle S () z) (requests (payK ()) (Twelve.payment e₀ D payK validK ()))
          (rustK ()) lo hi other (pool () z) freshFirstClient z.2 [] =
        PMF.pure (V2.Coupling.observe other (reserveRun (H z) 8
          (steps (H z) (requests (payK ()) (Twelve.payment e₀ D payK validK ()))
            (rustK ()) lo hi () (z.2 0)) []).out) := fun z => by
      rw [Fourteen.Adaptive.serialise]
      unfold freshFirstClient
      rw [Fourteen.Adaptive.wallet]
      exact wallet_ignoreRest _ _ _ _ _ _ (nMax - 1) _ (Fin.tail z.2) _
    change yes ((coins U nMax).bind fun z =>
      (parallel (Fourteen.Adaptive.oracle S () z) (requests (payK ()) (Twelve.payment e₀ D payK validK ()))
        (rustK ()) lo hi other (pool () z) freshFirstClient z.2 []).bind fun v =>
          PMF.pure (isNonPublished v)) = _
    simp only [hpar, PMF.pure_bind, yes_bind]
    unfold Honest.chance avg
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    cases hb : isNonPublished (V2.Coupling.observe other (reserveRun (H z) 8
      (steps (H z) (requests (payK ()) (Twelve.payment e₀ D payK validK ()))
        (rustK ()) lo hi () (z.2 0)) []).out) <;> simp [yes, hb]
  -- Simplify RHS: `yes (simulation.bind test)` equals `yes ((simulate e₀ (Wire.statement pay)).bind ...)`
  have hsim_eq : yes ((simulation e₀ (PMF.pure ()) payK clientK).bind test) =
      yes ((Fourteen.Adaptive.simulate e₀ (Wire.statement pay)).bind fun o =>
        PMF.pure (isNonPublished (Wire.serialise o))) := by
    unfold simulation
    simp only [PMF.pure_bind, PMF.bind_map, test]
    unfold clientK freshFirstClient
    rw [Fourteen.Adaptive.ideal, PMF.bind_bind]
    apply congrArg yes
    apply congrArg (PMF.bind (Fourteen.Adaptive.simulate e₀ (Wire.statement pay)))
    funext o
    rw [ideal_ignoreRest e₀ (payK ()) (nMax - 1) (Wire.serialise o) _, PMF.pure_bind]
    rfl
  -- Pointwise dominance from `driver` failure to `reserveRun` non-publication
  have hdom : pFail ≤
      Honest.chance (coins U nMax) (fun z =>
        isNonPublished (V2.Coupling.observe other
          (reserveRun (H z) 8 (steps (H z) (requests (payK ()) (Twelve.payment e₀ D payK validK ()))
            (rustK ()) lo hi () (z.2 0)) []).out) = true) := by
    unfold pFail Honest.chance avg
    apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs with hf hnp
    · exact le_rfl
    · exact absurd (reserveRun_isNonPublished_of_driver_isFailure (H z)
        (requests (payK ()) (Twelve.payment e₀ D payK validK ())) u lo hi
        alloc.shared_lo_1024 alloc.shared_lo_256 (z.2 0) hf) hnp
    · exact zero_le_one
    · exact le_rfl
  have hsim_ub := (simulate_noPublication_bound e₀ (Wire.statement pay)).1
  have hreal_ub : pFail ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 +
        (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211) := by
    rw [hreal_eq, hsim_eq] at hdiff
    have habs := (abs_sub_le_iff.mp hdiff).1
    linarith
  have hnum := numerical_retry_bounds
  exact ⟨hreal_ub,
    hreal_ub.trans_lt hnum.2.2.1,
    hreal_ub.trans_lt (hnum.2.2.1.trans hnum.2.2.2.1),
    hreal_ub.trans_lt (hnum.2.2.1.trans (hnum.2.2.2.1.trans hnum.2.2.2.2))⟩

/-- Specialization of `fresh_driver_noPublication_bound` specifically to the
`verifier.Error.AttemptsExhausted` outcome (all 8 attempts rejected). -/
theorem fresh_driver_exhausted_bound
    (D : Geometry M F G)
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (alloc : HonestDeviceAllocations lo hi) :
    let U := freshTable D pay valid
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
    let pExh := Honest.chance (coins U nMax) fun z =>
      driver (H z) u.pub u.trace (z.2 0) = .ok (.Err .AttemptsExhausted)
    pExh < 42078 / 10 ^ 13 ∧ pExh < 4208 / 10 ^ 12 ∧ pExh < 33 / 10000 := by
  intro U H pExh
  have hb := fresh_driver_noPublication_bound D pay hfp valid u htrans hpub_ex hcols lo hi alloc
  have hle : pExh ≤ Honest.chance (coins U nMax) (fun z =>
      Retry5.isFailure (driver (H z) u.pub u.trace (z.2 0)) = true) := by
    unfold pExh Honest.chance avg
    apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs with h h2
    · exact le_rfl
    · rw [h] at h2; exact absurd (Retry5.isFailure_ok_err _) h2
    · exact zero_le_one
    · exact le_rfl
  exact ⟨hle.trans_lt hb.2.1, hle.trans_lt hb.2.2.1, hle.trans_lt hb.2.2.2⟩

/-- Pointwise identification of `driver` with the concrete translated PIN-5 Rust prover
`AspisV2Prover.f5w24_prover.prove_f5w24_with_master_seed` (`16506334`) for any oracle `H`
agreeing with `host_hashv` and `sha256_fast.sha256`. -/
theorem driver_eq_pinned_prover (H : MultiRho3.Hash) (u : InputPair) (s₀ : Digest)
    (hh : HostOracle (block ∘ H)) (hf : FastOracle (block ∘ H)) :
    driver H u.pub u.trace s₀ =
      AspisV2Prover.f5w24_prover.prove_f5w24_with_master_seed u.pub u.trace .S2 (block s₀) :=
  specialise H u.pub u.trace s₀ hh hf

#print axioms fresh_driver_noPublication_bound
#print axioms fresh_driver_exhausted_bound
#print axioms driver_eq_pinned_prover

end V2.Complete
