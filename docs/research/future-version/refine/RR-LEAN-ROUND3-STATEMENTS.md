# Round 3 full theorem statements

All results are model theorems. No new emitted-code refinement or security premise instance.

## AspisRRBoundShapes.lean

SHA256: `bc2283ab211cbfea6e3aa16c23af187b31f8ab7742ce6265ce9c0bd797d0e8a4`

Ambient namespace/open/section declarations:

```lean
namespace AspisRR.Operational
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortStoredExperimentC4 AspisRR.LazyContext
variable {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]
```

### weakTest_bounded — AspisRRBoundShapes.lean:21

```lean
theorem weakTest_bounded : Bounded weakTest
```

### honestTest_bounded — AspisRRBoundShapes.lean:32

```lean
theorem honestTest_bounded : Bounded honestTest
```

### RR_weak_bound_shape — AspisRRBoundShapes.lean:40

```lean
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
          (∑ j ∈ Finset.range Q_P, εSim j) + εProg Q_H Q_P)
```

### RR_honest_bound_shape — AspisRRBoundShapes.lean:67

```lean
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
          (∑ j ∈ Finset.range Q_P, εSim j) + εProg Q_H Q_P + εWH Q_H Q_P)
```

## AspisRRCoinReject.lean

SHA256: `e8d39dacde1541d8e1b72c0d2237aefc4194871bafa82045a10b923f128e3004`

Ambient namespace/open/section declarations:

```lean
namespace AspisRR.CoinReject
```

### erased_reject_density — AspisRRCoinReject.lean:24

```lean
theorem erased_reject_density {R : Type} (b accepted candidate rho : R → ℚ)
    (p z δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hp : 0 ≤ p) (hpz : p ≤ δ*z)
    (hb : ∀ r, 0 ≤ b r) (hrho : ∀ r, 0 ≤ rho r)
    (ha : ∀ r, 0 ≤ accepted r) (hac : ∀ r, accepted r ≤ candidate r)
    (r : R) :
    realWeight b accepted rho p r ≤
      poleFactor δ * idealWeight b candidate rho z δ r
```

### retained_challenge_counterexample — AspisRRCoinReject.lean:51

```lean
theorem retained_challenge_counterexample :
    (1/4 : ℚ) ≤ 1/4 ∧
    ¬ (1/4 : ℚ) ≤ poleFactor (1/4) * (1/16)
```

### retained_laws — AspisRRCoinReject.lean:64

```lean
theorem retained_laws :
    (∀ i b, 0 ≤ realRetained i b ∧ 0 ≤ idealRetained i b) ∧
    (∑ i, (realRetained i false + realRetained i true)) = 1 ∧
    (∑ i, (idealRetained i false + idealRetained i true)) = 1 ∧
    ¬ realRetained 0 true ≤ poleFactor (1/4) * idealRetained 0 true
```

### public_filter_rates — AspisRRCoinReject.lean:79

```lean
theorem public_filter_rates :
    (1 : ℚ) > 3/4 + (1/4)*(1/4)
```

## AspisRRFreshnessCounterexample.lean

SHA256: `cf1b4e8a5e1d19835dcfacd84252333bc38879a1c504819ad030a97f245064b9`

Ambient namespace/open/section declarations:

```lean
namespace AspisRR.FreshnessCounterexample
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.RawTranscriptFrameBytes
```

### challenge_length — AspisRRFreshnessCounterexample.lean:16

```lean
theorem challenge_length (H : Bytes → State) (pub : Bytes) (root : State) :
    (firstChallenge H pub root).length = 33
```

### no_public_prefix — AspisRRFreshnessCounterexample.lean:22

```lean
theorem no_public_prefix (H : Bytes → State) (pub : Bytes) (root : State)
    (hlen : 33 < pub.length) : ¬ pub.IsPrefix (firstChallenge H pub root)
```

### constant_table_alias — AspisRRFreshnessCounterexample.lean:32

```lean
theorem constant_table_alias (s root root' : State) (pub pub' : Bytes) :
    firstChallenge (fun _ => s) pub root =
      firstChallenge (fun _ => s) pub' root' := rfl

/-- Distinct byte strings are sufficient to refute the syntactic-prefix claim;
constant_table_alias also holds for any two distinct valid public statements. -/
theorem distinct_public_alias (s root : State) :
    ([] : Bytes) ≠ [0] ∧
    firstChallenge (fun _ => s) [] root =
      firstChallenge (fun _ => s) [0] root
```

### distinct_public_alias — AspisRRFreshnessCounterexample.lean:38

```lean
theorem distinct_public_alias (s root : State) :
    ([] : Bytes) ≠ [0] ∧
    firstChallenge (fun _ => s) [] root =
      firstChallenge (fun _ => s) [0] root
```

### arbitrary_simulator_read — AspisRRFreshnessCounterexample.lean:46

```lean
theorem arbitrary_simulator_read (s root : State) (pub : Bytes) :
    let a := firstChallenge (fun _ => s) pub root
    a ∈ [a]
```

## AspisRRLazyContext.lean

SHA256: `37e7672e1fc01df31b60231158cf191cd7ec148ca066ac99d4f654603a167e5b`

Ambient namespace/open/section declarations:

```lean
namespace AspisRR.LazyContext
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
variable {I A O R : Type} [Fintype A] [Nonempty A] [DecidableEq I]
```

### mean_mono — AspisRRLazyContext.lean:17

```lean
theorem mean_mono {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g
```

### mean_affine — AspisRRLazyContext.lean:21

```lean
theorem mean_affine (f : A → ℚ) (B e : ℚ) :
    mean (fun a => B * (f a + e)) = B * (mean f + e)
```

### bounds — AspisRRLazyContext.lean:29

```lean
theorem bounds (P : Program I A O) (t : Table I A) (f : View I A O → ℚ)
    (hf : Bounded f) : 0 ≤ lazyMean P t f ∧ lazyMean P t f ≤ 1
```

### bind_law — AspisRRLazyContext.lean:46

```lean
theorem bind_law (P : Program I A O) (k : O → Program I A R)
    (t : Table I A) (f : View I A R → ℚ) :
    lazyMean (bind P k) t f = lazyMean P t (fun r =>
      lazyMean (k r.2) (finalTable t r.1) (fun s => f (r.1 ++ s.1,s.2)))
```

### shared_prefix — AspisRRLazyContext.lean:73

```lean
theorem shared_prefix (P : Program I A O) (k l : O → Program I A R)
    (t : Table I A) (f : View I A R → ℚ) (B e : ℚ)
    (step : ∀ o t' f', Bounded f' →
      lazyMean (k o) t' f' ≤ B * (lazyMean (l o) t' f' + e))
    (hf : Bounded f) :
    lazyMean (bind P k) t f ≤ B * (lazyMean (bind P l) t f + e)
```

### postprocess — AspisRRLazyContext.lean:98

```lean
theorem postprocess (P Q : Program I A O) (k : O → Program I A R)
    (t : Table I A) (f : View I A R → ℚ) (B e : ℚ)
    (callDensity : ∀ g, Bounded g → lazyMean P t g ≤ B * (lazyMean Q t g + e))
    (hf : Bounded f) :
    lazyMean (bind P k) t f ≤ B * (lazyMean (bind Q k) t f + e)
```

## AspisRRProbabilityLift.lean

SHA256: `f18c468c1482847bc4e02f73443336aa349282c2a8796083644f62c0773e6e0f`

Ambient namespace/open/section declarations:

```lean
namespace AspisRR.Operational
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisR1 OraclePortStoredExperimentC4 AspisRR.LazyContext
variable {Seed : Type}
```

### after_boundary — AspisRRProbabilityLift.lean:17

```lean
theorem after_boundary (cut : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary)
    (k : Nat) (xs hs : List Public) (q : Nat) (h : History) (hk : cut < k) :
    hybridGame cut sample entry sim nc pc adv k xs hs q h =
      hybridGame (cut+1) sample entry sim nc pc adv k xs hs q h
```

### adjacent_probability — AspisRRProbabilityLift.lean:63

```lean
theorem adjacent_probability (cut : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (B e : ℚ)
    (hB : 1 ≤ B) (he : 0 ≤ e) (density : CallDensity entry sim B e)
    (k : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (t : Table Bytes State) (f : View Bytes State Outcome → ℚ) (hf : Bounded f) :
    lazyMean (hybridGame cut sample entry sim nc pc adv k xs hs q h) t f ≤ B *
      (lazyMean (hybridGame (cut+1) sample entry sim nc pc adv k xs hs q h) t f + e)
```

### H_adjacent — AspisRRProbabilityLift.lean:121

```lean
theorem H_adjacent (cut : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (B e : ℚ) (hB : 1 ≤ B) (he : 0 ≤ e)
    (density : CallDensity entry sim B e) (f : Run → ℚ) (hf : Bounded f) :
    lazyMean (H cut sample entry sim nc pc D d adv) (fun _ => none) f ≤ B *
      (lazyMean (H (cut+1) sample entry sim nc pc D d adv) (fun _ => none) f + e)
```

### operational_composition — AspisRRProbabilityLift.lean:138

```lean
theorem operational_composition (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (δ : ℚ) (εSim : Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (he : ∀ j < cap, 0 ≤ εSim j)
    (density : ∀ j < cap, CallDensity entry sim (poleFactor δ ^ 8) (εSim j))
    (f : Run → ℚ) (hf : Bounded f) :
    lazyMean (H 0 sample entry sim nc pc D d adv) (fun _ => none) f ≤
      poleFactor δ ^ (8*cap) *
        (lazyMean (H cap sample entry sim nc pc D d adv) (fun _ => none) f +
          ∑ j ∈ Finset.range cap, εSim j)
```

### H_all — AspisRRProbabilityLift.lean:167

```lean
theorem H_all (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (budget : CallLimit cap adv 0) :
    H cap sample entry sim nc pc D d adv =
      experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
        ⟨fun _ => none,[],[]⟩)
```

### campaign_probability_lift — AspisRRProbabilityLift.lean:181

```lean
theorem campaign_probability_lift {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (budget : CallLimit cap adv 0)
    (δ : ℚ) (εSim : Nat → ℚ) (C : ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (he : ∀ j < cap, 0 ≤ εSim j)
    (density : ∀ j < cap, CallDensity entry sim (poleFactor δ ^ 8) (εSim j))
    (f : Run → ℚ) (hf : Bounded f)
    (ideal : mean (fun t => lazyMean
      (experiment D d (allSimGame sample sim (nc t) (pc t) adv 0 [] [] 0
        ⟨fun _ => none,[],[]⟩)) (fun _ => none) f) ≤ C) :
    mean (fun t => lazyMean
      (realExperiment sample entry nc pc D d adv t) (fun _ => none) f) ≤
      poleFactor δ ^ (8*cap) * (C + ∑ j ∈ Finset.range cap, εSim j)
```
