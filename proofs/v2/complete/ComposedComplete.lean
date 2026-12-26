import CompleteV2
import SeedBound
import CollisionCover

/-!
# Composed fresh-wallet statement (`ComposedComplete`)

Fix 2 and fix 3 of `REFEREE-COMPLETE.md`.

* `recorded_agrees_with_hash`: for a trace `z` that is consistent and sound for a hash `H`,
  `recordedHandler z` and the hash dispatch `oracle H` answer identically on every query of the
  verifier whenever the recorded handler makes the verifier accept.
* `driver_accepted_of_not_failure_of_injective`: pointwise in the oracle `H` and master seed `s`,
  if `driver` publishes, the outcome has no collision (`not HonestCollision`) and the failed-seed
  event does not occur, then the
  published bytes are accepted by the translated verifier run on the hash itself
  (`pureDispatch (oracle (block ∘ H))`), not on a recorded handler.
* `composed_noAcceptedPublication_le`: one probability inequality over the fresh table and
  uniform seed: `Pr[no accepted publication] <= Pr[driver fails] + Pr[SeedRejected] +
  Pr[HonestCollision]`, with all three terms numeric (`path_collision_bound`, `collision_numeric`).

Scope of `composed_noAcceptedPublication_le`: random-oracle model (the table on `freshTable` is
uniform, keys outside it answer 0), uniform 32-byte master seed, no entropy failure (the seed is
uniform and `getrandom` cannot fail), one payment from a fresh wallet. `HonestDeviceAllocations`,
`VerifierAllocations`, `CommonCaller`, `TransitionOK u.pub`, `hpub_ex` and `hcols` are hypotheses.
The additive term `620901/10^45 + 2^-211` is the distance between the real campaign and the
model, taken from the privacy theorem (`Fifteen.wallet`, `Close`); here it instantiates the
total-variation bound for the test `isNonPublished` applied to the first payment outcome of
`freshFirstClient`. The verifier runs on `pureDispatch (oracle (block ∘ H))`, i.e. on the hash.
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std AspisV2Prover AspisV2Prover.f5w24_prover
open V2.ProverRefine2 V2.ProverRefine3 V2.Prover8.Term
open aspis_statement.pool_v1.f5w24_types
open AspisV2 AspisV2.aspis_r1_cost_probe AspisV2.aspis_r1_cost_probe.f5w24_one_tx
open AspisV2.aspis_r1_cost_probe.f5w24_verify V2.Refine.Fwd8
open V2.Coupling.Twelve V2.Coupling.Fourteen.Adaptive
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Iff
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling V2.Coupling.Fourteen V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith
open V2.Coupling.R3 V2.Coupling.R3.FieldOrder
open V2.Helper3 V2.MultiRho3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "D₀" => v2Geometry

/-- The recorded handler agrees with the hash dispatch on every query of the verifier:
if the verifier accepts under `recordedHandler z`, it accepts under the hash itself, every query it
makes is recorded in `z` with the hash's value, and both handlers answer those queries equally. -/
theorem recorded_agrees_with_hash {z : Exchange.Trace} {H : Bytes → V2.Refine.Block}
    (hc : TraceConsistent z) (ht : TraceSound H z)
    {pub : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24}
    {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (hv : verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s =
      Result.ok (.Ok ())) :
    verify_unobserved_with_slices (pureDispatch (V2.Refine.oracle H)) pub o b s =
      Result.ok (.Ok ()) ∧
    TraceContains z (V2.Refine.value ∘ H) (IffParam.V2.Refine.OnlineProof.Requests H pub o b s H) ∧
    ∀ k ∈ IffParam.V2.Refine.OnlineProof.Requests H pub o b s H, ∀ p : Parts, V2.Refine.keyBytes p = k →
      recordedHandler z p = V2.Refine.oracle H p := by
  obtain ⟨okH, hsub, _⟩ :=
    (IffParam.V2.Refine.Iff.recordedHandler_iff_sha_contains H (param_sha_iff H)
      hc ht (pub := pub) (o := o) (b := b) (s := s)).mp hv
  refine ⟨?_, hsub, fun k hk p hp => ?_⟩
  · rw [← param_dispatch_iff]; exact okH
  · have hseen := lookup_eq_some_of_mem_consistent hc (hsub k hk)
    have hback : V2.Refine.fromDigest (V2.Refine.value (H k)) = H k :=
      V2.Refine.value_inj (V2.Refine.fromDigest_value _)
    subst hp
    simp only [recordedHandler, hseen, V2.Refine.oracle]
    exact congrArg Result.ok hback

/-- Honest-key collision event (FIX11): the published outcome of the honest payment contains two
disclosed oracle entries with equal values and different keys. (Before FIX11 the event was
`exists i, the oracle is not injective on honestKeys L i`, over all eight attempts.) -/
def HonestCollision (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) : Prop :=
  PathCollision (Online.finish e₀ (honestW pay valid H s) (honestL pay valid H s))

/-- No path collision gives no collision in the released log of the winning attempt. -/
theorem release_noncollision (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest)
    (hwin : ∃ j, R3.Stop12.live12 e₀ (honestW pay valid H s) (honestL pay valid H s) j ∧
      R3.Stop12.verdict12 e₀ (honestL pay valid H s) j =
        .inr (some (challenges (replies (honestL pay valid H s) j))))
    (hnc : ¬ HonestCollision pay valid H s) :
    ∀ s', chooseSet (challenges (replies (honestL pay valid H s) hwin.choose)).1.2 = some s' →
      ¬ LogCollision (Online.release (honestL pay valid H s) hwin.choose s') := by
  intro s' hs' hlc
  apply hnc
  have hok : ∃ i, Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) i ∧
      Online.verdict e₀ (honestL pay valid H s) i =
        .inr (some (challenges (replies (honestL pay valid H s) i))) :=
    ⟨hwin.choose, live12_imp_live e₀ _ _ _ hwin.choose_spec.1, hwin.choose_spec.2⟩
  unfold HonestCollision Online.finish
  rw [dif_pos hok]
  have hch : hok.choose = hwin.choose := rfl
  unfold Online.conclude
  rw [hch, hs']
  exact hlc

/-- Failed-seed event: the model outcome of the honest payment is `failedSeed`. Equivalently, no
live attempt wins, no live attempt has the transcript-failure verdict, and some attempt has
`ok i = false`. (Before FIX11 the event was the larger `exists i, ok i <> true`.) -/
def SeedRejected (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) : Prop :=
  Wire.serialise (R3.Stop12.finish12 e₀ (honestW pay valid H s) (honestL pay valid H s)) =
    Wire.Result.failedSeed

/-- Pointwise: if the driver publishes and the oracle is injective on the keys of every honest
attempt, the published bytes are accepted by the translated verifier running on the hash itself. -/
theorem driver_accepted_of_not_failure
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocations lo hi)
    (allocV : VerifierAllocations)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (sv : SolanaDigest)
    (caller : CommonCaller pub_v o pay.data pay.envelope)
    (H : MultiRho3.Hash) (s : Digest)
    (hf : Retry5.isFailure (driver H u.pub u.trace s) = false)
    (hs : ¬ SeedRejected pay valid H s)
    (hnc : ¬ HonestCollision pay valid H s) :
    ∃ out ranks k,
      driver H u.pub u.trace s = .ok (.Ok (out, ranks, k)) ∧
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        (pureDispatch (V2.Refine.oracle (V2.Coupling.block ∘ H))) pub_v o
        (alloc.vec.Vec.deref out) sv = Result.ok (.Ok ()) := by
  have hbranches : V2.Coupling.Fifteen.branches H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout
      (honestReq pay valid) :=
    V2.Coupling.Fifteen.decision H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout (honestReq pay valid)
      fun j hlj => honest_arith pay hfp valid u htrans hpub_ex hcols lo hi allocP H s j hlj
  have hat := (V2.Coupling.Fifteen.attempt H u.pub u.trace s lo hi e₀ R3.FieldOrder.layout
      (honestReq pay valid)).mp hbranches
  have hat : R3.Stop12.AtLive12 e₀ (honestW pay valid H s) (honestL pay valid H s) (trial H u.pub u.trace s lo hi) := by
    rw [honestL_eq, honestW_eq]; exact hat
  have hmatch := R3.Stop12.stopped e₀ (honestW pay valid H s) (honestL pay valid H s)
    (trial H u.pub u.trace s lo hi) hat (driver H u.pub u.trace s)
    (running H u.pub u.trace s lo hi allocP.shared_lo_1024 allocP.shared_lo_256)
  unfold R3.Stop12.finish12 at hmatch
  by_cases hwin : ∃ j, R3.Stop12.live12 e₀ (honestW pay valid H s) (honestL pay valid H s) j ∧
      R3.Stop12.verdict12 e₀ (honestL pay valid H s) j =
        .inr (some (challenges (replies (honestL pay valid H s) j)))
  · obtain ⟨hl, hv⟩ := hwin.choose_spec
    have hlive : Online.live e₀ (honestW pay valid H s) (honestL pay valid H s) hwin.choose :=
      live12_imp_live e₀ _ _ _ hl
    have hinj := honest_inj_of_release pay valid H s hwin.choose hlive hv
      (release_noncollision pay valid H s hwin hnc)
    have key := honest_prover_driver_verified pay hfp valid u htrans hpub_ex hcols lo hi allocP allocV
      pub_v o sv caller H s hwin.choose hl hv hinj
    obtain ⟨out, ranks, hdrv, hmod, hver⟩ := key
    have hclean := honestTrace_cleanTrace pay valid H s _ hlive hv hinj
    have hagree := recorded_agrees_with_hash (z := honestTrace H (honestL pay valid H s) hwin.choose)
      (H := V2.Coupling.block ∘ H) hclean.consistent
      (history_traceSound _ _) hver
    exact ⟨out, ranks, _, hdrv, hagree.1⟩
  · exfalso
    by_cases h2 : ∃ i, R3.Stop12.live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i ∧
        R3.Stop12.verdict12 e₀ (honestL pay valid H s) i = .inr none
    · rw [dif_neg hwin, if_pos h2] at hmatch
      simp only [Wire.serialise, V2.Coupling.Matches] at hmatch
      rw [hmatch] at hf; simp [Retry5.isFailure] at hf
    · by_cases hok : ∀ i : Fin 8, (honestW pay valid H s).ok i = true
      · rw [dif_neg hwin, if_neg h2, if_pos hok] at hmatch
        simp only [Wire.serialise, V2.Coupling.Matches] at hmatch
        rw [hmatch] at hf; simp [Retry5.isFailure] at hf
      · apply hs
        unfold SeedRejected R3.Stop12.finish12
        rw [dif_neg hwin, if_neg h2, if_neg hok]
        rfl

/-- Union bound for the finite expectation `Honest.chance`. -/
theorem chance_le_three {α : Type} [Fintype α] (p : PMF α) (P Q R S : α → Prop)
    (h : ∀ z, P z → Q z ∨ R z ∨ S z) :
    Honest.chance p P ≤ Honest.chance p Q + Honest.chance p R + Honest.chance p S := by
  unfold Honest.chance avg
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have nq : (0:ℝ) ≤ if Q z then 1 else 0 := by split_ifs <;> norm_num
  have nr : (0:ℝ) ≤ if R z then 1 else 0 := by split_ifs <;> norm_num
  have ns : (0:ℝ) ≤ if S z then 1 else 0 := by split_ifs <;> norm_num
  beta_reduce
  by_cases hp : P z
  · rw [if_pos hp]
    rcases h z hp with h1 | h1 | h1
    · rw [if_pos h1]; linarith
    · rw [if_pos h1]; linarith
    · rw [if_pos h1]; linarith
  · rw [if_neg hp]; linarith

/-- Acceptance: the driver publishes and the translated verifier, run on the hash itself,
accepts the published bytes. -/
def AcceptedPublication (u : InputPair)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (sv : SolanaDigest)
    (H : MultiRho3.Hash) (s : Digest) : Prop :=
  ∃ out ranks k,
    driver H u.pub u.trace s = .ok (.Ok (out, ranks, k)) ∧
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      (pureDispatch (V2.Refine.oracle (V2.Coupling.block ∘ H))) pub_v o
      (alloc.vec.Vec.deref out) sv = Result.ok (.Ok ())

set_option maxRecDepth 200000 in
/-- The failed-seed event is contained in the event that the marked fresh client is not `sampled`. -/
theorem seedRejected_notSampled (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (t : Fin nMax → Digest)
    (h : SeedRejected pay valid H (t 0)) :
    ¬ Fourteen.Adaptive.sampled e₀ R3.FieldOrder.layout H
      (requests (fun _ : Unit => pay) (Twelve.payment e₀ D₀ (fun _ _ => pay) (fun _ _ => valid) ()))
      freshFirstClient t := by
  intro hs
  unfold freshFirstClient at hs
  rw [Fourteen.Adaptive.sampled] at hs
  exact hs.1 h

/-- **Composed probability statement.** Over a fresh uniform table on `freshTable` and a uniform
master seed, the probability that there is no accepted publication (the driver fails, or its
published bytes are rejected by the translated verifier run on the hash) is at most the
retry-and-coupling bound, plus `620901/10^45` for the failed-seed event, plus `2^-179` for
`HonestCollision` (`path_collision_bound` and `collision_numeric`). -/
theorem composed_noAcceptedPublication_le
    (pay : Wire.PublicPayment)
    (hfp : pay.fingerprints = pinnedFingerprints)
    (valid : ValidTrace (Payment.Pin3.relation (Wire.statement pay).statement D₀))
    (u : InputPair)
    (htrans : TransitionOK u.pub)
    (hpub_ex : ∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement pay).bytes.bytes)
    (hcols : ∀ c : Fin 27, (Client.column u c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (Client.column u c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = valid.1 c (Payment.number.symm r))
    (lo hi : SharedLoPoints)
    (allocP : HonestDeviceAllocations lo hi)
    (allocV : VerifierAllocations)
    (pub_v : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (sv : SolanaDigest)
    (caller : CommonCaller pub_v o pay.data pay.envelope) :
    let U := freshTable D₀ pay valid
    let H := Fourteen.Adaptive.oracle (fun _ : Unit => U) (n := nMax) ()
    Honest.chance (coins U nMax) (fun z => ¬ AcceptedPublication u pub_v o sv (H z) (z.2 0)) ≤
      ((897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 + (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211)) +
      620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 179 := by
  intro U H
  have hb := fresh_driver_noPublication_bound D₀ pay hfp valid u htrans hpub_ex hcols lo hi allocP
  have hseed := fresh_notSampled_bound D₀ pay valid
  have hu := chance_le_three (coins U nMax)
    (fun z => ¬ AcceptedPublication u pub_v o sv (H z) (z.2 0))
    (fun z => Retry5.isFailure (driver (H z) u.pub u.trace (z.2 0)) = true)
    (fun z => SeedRejected pay valid (H z) (z.2 0))
    (fun z => HonestCollision pay valid (H z) (z.2 0))
    (by
      intro z hz
      by_contra hcon
      push_neg at hcon
      obtain ⟨hf, hs, hc⟩ := hcon
      apply hz
      have hf' : Retry5.isFailure (driver (H z) u.pub u.trace (z.2 0)) = false := by simpa using hf
      exact driver_accepted_of_not_failure pay hfp valid u htrans hpub_ex hcols lo hi allocP allocV
        pub_v o sv caller (H z) (z.2 0) hf' hs hc)
  have h1 : Honest.chance (coins U nMax) (fun z =>
      Retry5.isFailure (driver (H z) u.pub u.trace (z.2 0)) = true) ≤
      (897443 / 10000000 : ℝ) ^ 8 + 8 / (2 : ℝ) ^ 70 + (620901 / 10 ^ 45 + 1 / (2 : ℝ) ^ 211) := hb.1
  have h2 : Honest.chance (coins U nMax) (fun z => SeedRejected pay valid (H z) (z.2 0)) ≤
      620901 / 10 ^ 45 := by
    refine le_trans ?_ hseed
    unfold Honest.chance avg
    apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    beta_reduce
    by_cases a : SeedRejected pay valid (H z) (z.2 0)
    · have hn := seedRejected_notSampled pay valid (H z) z.2 a
      simp only [a, if_true]
      rw [if_pos hn]
    · simp only [a, if_false]
      split_ifs <;> norm_num
  have h3 : Honest.chance (coins U nMax) (fun z => HonestCollision pay valid (H z) (z.2 0)) ≤
      1 / (2 : ℝ) ^ 179 :=
    le_trans (path_collision_bound R3.FieldOrder.layout e₀ (honestReq pay valid) U
      (flag_scope_sub pay valid)) collision_numeric
  linarith

#print axioms recorded_agrees_with_hash
#print axioms driver_accepted_of_not_failure
#print axioms seedRejected_notSampled
#print axioms composed_noAcceptedPublication_le

end V2.Complete
