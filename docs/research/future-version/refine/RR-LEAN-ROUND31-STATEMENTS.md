# Round 31 — complete theorem statements

All statements below are model theorems. Source hashes refer to the final Lean files. The compile record preserves actual printed checks/axioms and all failed attempts. No source-to-emission refinement or RR security endpoint is claimed.

## AspisRR29SamplerBounds

Source: `docs/research/future-version/lean/refine/AspisRR29SamplerBounds.lean`. SHA256 `4703c95f2a644c014877aa22eaed0ecc0fb278942c93a6d81b08837b16b80a11`.

File context (imports, namespace, open declarations, generalized carriers):
```lean
import AspisRowStarts
import QueryScanModelFailure

/-! The selected independent-answer estimate supplied by the existing model
bounds. Selection may depend on the answer; algebraic parameters are fixed
before that answer. This is not yet an attachment of an arbitrary Prove_h
Program or of its final-adaptive transcript to these four bad sets. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.SamplerBounds
open FS AspisR1 AspisR1.ConcreteBinding
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisPool.AlgorithmicCircleDecoderV7 Polynomial
variable {A E : Type} [Fintype A] [Field E] [Fintype E] [DecidableEq E]
  [Algebra (ZMod AspisCircleGroupOrder.P) E]
attribute [local instance] Classical.propDecidable
```

### selected_opening_mass — AspisRR29SamplerBounds.lean:42

```lean
theorem selected_opening_mass (input : A ≃ Fin (2^256))
    (output : Fin (AspisCircleGroupOrder.P^8) ≃ E)
    (outputNZ : Fin (AspisCircleGroupOrder.P^8-1) ≃ {x : E // x ≠ 0})
    (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E)
    (Y : Fin 6 → Fin 29 → E) (V : FinalWord E) (c0 gamma alpha0 : E)
    (w : Fin 1024 → E) (p0 p1 : E[X])
    (degree0 : p0.natDegree ≤ 6) (degree1 : p1.natDegree ≤ 6)
    (select : A → Fin 4) :
    mean (fun a => indicator (openingEvent input output outputNZ W F F0 Y V
      c0 gamma alpha0 w p0 p1 a (select a))) ≤ OpeningSamplerBound.openingCap
```

### opening_le_capMax — AspisRR29SamplerBounds.lean:75

```lean
theorem opening_le_capMax : OpeningSamplerBound.openingCap ≤ AspisPerStep.RowStarts.capMax
```

### opening_scan_allowance — AspisRR29SamplerBounds.lean:81

```lean
theorem opening_scan_allowance :
    OpeningSamplerBound.openingCap + QueryScanModelFailure.failureProbability (2^18) <
      1 / (2:ℚ)^199 + 1 / (2:ℚ)^454
```

### selected_opening_with_scan — AspisRR29SamplerBounds.lean:93

```lean
theorem selected_opening_with_scan (input : A ≃ Fin (2^256))
    (output : Fin (AspisCircleGroupOrder.P^8) ≃ E)
    (outputNZ : Fin (AspisCircleGroupOrder.P^8-1) ≃ {x : E // x ≠ 0})
    (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E)
    (Y : Fin 6 → Fin 29 → E) (V : FinalWord E) (c0 gamma alpha0 : E)
    (w : Fin 1024 → E) (p0 p1 : E[X])
    (degree0 : p0.natDegree ≤ 6) (degree1 : p1.natDegree ≤ 6)
    (select : A → Fin 4) :
    mean (fun a => indicator (openingEvent input output outputNZ W F F0 Y V
      c0 gamma alpha0 w p0 p1 a (select a))) +
        QueryScanModelFailure.failureProbability (2^18) <
      1 / (2:ℚ)^199 + 1 / (2:ℚ)^454
```

## AspisRR29VerifierLocalization

Source: `docs/research/future-version/lean/refine/AspisRR29VerifierLocalization.lean`. SHA256 `fa927348135e74f6215c740c8bb82e716cedca6322947f810154db7ae959571d`.

File context (imports, namespace, open declarations, generalized carriers):
```lean
import AspisRR28VerifierPrefixMass

/-! Exact full-block localisation, retaining the terminal oracle decision.
The subsequent split preserves the row-start completion suffix. Neither split
asserts that an arbitrary terminal decision has no additional starts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed O R X M C Y : Type}
attribute [local instance] Classical.propDecidable
```

### hits_append_exact — AspisRR29VerifierLocalization.lean:17

```lean
theorem hits_append_exact (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (t : Table Bytes State) (pre after : List (Bytes × State)) :
    hitsChain3 dec bad t (pre ++ after) ↔
      PrefixHit dec bad t pre after ∨ hitsChain3 dec bad (advance t pre) after
```

### originHit_other_lift_seq — AspisRR29VerifierLocalization.lean:33

```lean
theorem originHit_other_lift_seq (origin actual : Origin) (different : actual ≠ origin)
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (P : Program Bytes State O) (k : O → Trace Tape R)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    OriginHit origin dec bad H (seq (lift actual P) k) t after ↔
      OriginHit origin dec bad H (k (eval H P).2) (advance t (eval H P).1) after
```

### game_no_verifier_start — AspisRR29VerifierLocalization.lean:45

```lean
theorem game_no_verifier_start
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    ¬ OriginHit .verifier dec bad H (game sample code nc pc adv j xs hs q h) t after
```

### final_verifier_block — AspisRR29VerifierLocalization.lean:78

```lean
theorem final_verifier_block
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
    let G
```

### final_verifier_rows_terminal — AspisRR29VerifierLocalization.lean:112

```lean
theorem final_verifier_rows_terminal
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
    let G
```

## AspisRR30SamplerAttachment

Source: `docs/research/future-version/lean/refine/AspisRR30SamplerAttachment.lean`. SHA256 `955724d9214eef6eba9702909605edbab8820b6950020322b064bedd2fe8f194`.

File context (imports, namespace, open declarations, generalized carriers):
```lean
import AspisRR29VerifierLocalization

/-! Exact operational sampler event attachment. This retains the complete
later oracle log; it does not supply the missing honest sampler instance or
identify its algebraic parameters with OpeningSamplerBound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed O X M C Y : Type}
attribute [local instance] Classical.propDecidable
```

### sampler_call_attachment — AspisRR30SamplerAttachment.lean:20

```lean
theorem sampler_call_attachment
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (sample : Program Bytes State Public) (h : History)
    (k : Public × History → Trace Tape O) (H : Bytes → State)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    let r
```

### final_sampler_game — AspisRR30SamplerAttachment.lean:39

```lean
theorem final_sampler_game
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
    let G
```

## AspisRR30KSInterpreterTransport

Source: `docs/research/future-version/lean/refine/AspisRR30KSInterpreterTransport.lean`. SHA256 `76ddd0bafa648661dd7a4af609e8dc2dcb10e5dac823a8507e52072fda956840`.

File context (imports, namespace, open declarations, generalized carriers):
```lean
import AspisRR30SamplerAttachment
import AspisRRRootSplit

/-! Exact complete-log failure-event law at the repaired operational
interpreter. This transports the event, not an unproved small failure mass.
In particular it does not infer a final classifier hit from KSFailure. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.HonestIdeal
open AspisR1 OraclePortStoredExperimentC4
variable {Tape : Type}
```

### observed_run_score — AspisRR30KSInterpreterTransport.lean:19

```lean
theorem observed_run_score (P : Trace Tape (Outcome × Bool))
    (score : Run → ℚ) :
    lazyMean (observe P) emptyTable (fun r => score (r.2.log,r.2.output)) =
      lazyMean (erase P) emptyTable score
```

### operational_freshKS_mass — AspisRR30KSInterpreterTransport.lean:32

```lean
theorem operational_freshKS_mass (n : Nat)
    (sample : Nat → Fin n → Program Bytes State (Public × Witness))
    (valid : ∀ i s, ValidSample (sample i s))
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (realization : OperationalRealizationFixed n code sim)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision)
    (produced : Run → List State) :
    let P
```

## AspisRR31SamplerQueryLaw

Source: `docs/research/future-version/lean/refine/AspisRR31SamplerQueryLaw.lean`. SHA256 `f17e5b80455a7ce23db12bb3f05ef912ed7942805b73688f0f691e566ff92ada`.

File context (imports, namespace, open declarations, generalized carriers):
```lean
import AspisRR30SamplerAttachment
import AspisRR28SemanticPaid

/-! Honest wallet sampling query laws. These are HW-SPEC conformance items,
not implementations of the absent production note generator. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.Operational
open AspisR1 OraclePortStoredExperimentC4
variable {Tape Seed O R X M C Y : Type}
attribute [local instance] Classical.propDecidable
```

### sampler_free_iff_cap_zero — AspisRR31SamplerQueryLaw.lean:27

```lean
theorem sampler_free_iff_cap_zero (sample : Nat → Seed → Program Bytes State O) :
    SamplerOracleFree sample ↔ SamplerQueryCap sample 0
```

### sampler_free_toy — AspisRR31SamplerQueryLaw.lean:31

```lean
theorem sampler_free_toy (o : Nat → Seed → O) :
    SamplerOracleFree (fun i s => .done (o i s))
```

### sampler_query_violates — AspisRR31SamplerQueryLaw.lean:35

```lean
theorem sampler_query_violates (a : Bytes) (o : O) :
    ¬ SamplerOracleFree (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done o))
```

### sampler_one_query_cap — AspisRR31SamplerQueryLaw.lean:41

```lean
theorem sampler_one_query_cap (a : Bytes) (o : O) :
    SamplerQueryCap (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done o)) 1
```

### sampler_public_log — AspisRR31SamplerQueryLaw.lean:45

```lean
theorem sampler_public_log (P : Program Bytes State (Public × Witness)) (H : Bytes → State) :
    (eval H (publicOnly P)).1 = (eval H P).1
```

### sampler_public_free — AspisRR31SamplerQueryLaw.lean:51

```lean
theorem sampler_public_free (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (free : SamplerOracleFree sample) :
    SamplerOracleFree (fun i s => publicOnly (sample i s))
```

### sampler_public_cap — AspisRR31SamplerQueryLaw.lean:56

```lean
theorem sampler_public_cap (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (c : Nat) (cap : SamplerQueryCap sample c) :
    SamplerQueryCap (fun i s => publicOnly (sample i s)) c
```

### sampler_zero_cap_violates — AspisRR31SamplerQueryLaw.lean:63

```lean
theorem sampler_zero_cap_violates (a : Bytes) (o : O) :
    ¬ SamplerQueryCap (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done o)) 0
```

### originWork_done — AspisRR31SamplerQueryLaw.lean:74

```lean
theorem originWork_done (origin : Origin) (H : Bytes → State) (o : O) :
    originWork origin H (.done (Tape
```

### originWork_seq — AspisRR31SamplerQueryLaw.lean:77

```lean
theorem originWork_seq (origin : Origin) (H : Bytes → State)
    (P : Trace Tape O) (k : O → Trace Tape R) :
    originWork origin H (seq P k) = originWork origin H P +
      originWork origin H (k (eval H (erase P)).2)
```

### originWork_lift — AspisRR31SamplerQueryLaw.lean:83

```lean
theorem originWork_lift (origin actual : Origin) (H : Bytes → State)
    (P : Program Bytes State O) :
    originWork origin H (lift (Tape
```

### originWork_visit — AspisRR31SamplerQueryLaw.lean:94

```lean
theorem originWork_visit (origin : Origin) (H : Bytes → State)
    (x : Public) (h : History) (r : JointCall Tape) (P : Trace Tape O) :
    originWork origin H (.visit x h r P) = originWork origin H P
```

### sampler_work_game — AspisRR31SamplerQueryLaw.lean:100

```lean
theorem sampler_work_game
    (sample : Nat → Seed → Program Bytes State Public) (c : Nat)
    (cap : SamplerQueryCap sample c)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    originWork .sampler H (game sample code nc pc adv j xs hs q h) + c*j ≤
      c * (eval H (erase (game sample code nc pc adv j xs hs q h))).2.proverCalls
```

### sampler_cap_mass — AspisRR31SamplerQueryLaw.lean:145

```lean
theorem sampler_cap_mass
    (sample : Nat → Seed → Program Bytes State Public) (c Q_P : Nat)
    (cap : SamplerQueryCap sample c)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) :
    let P
```

### originWork_total — AspisRR31SamplerQueryLaw.lean:203

```lean
theorem originWork_total (H : Bytes → State) (P : Trace Tape O) :
    (eval H (erase P)).1.length =
      originWork .adversary H P + originWork .sampler H P +
        originWork .simulator H P + originWork .verifier H P
```

### sampler_free_no_start — AspisRR31SamplerQueryLaw.lean:219

```lean
theorem sampler_free_no_start
    (sample : Nat → Seed → Program Bytes State Public)
    (free : SamplerOracleFree sample)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    ¬ OriginHit .sampler dec bad H (game sample code nc pc adv j xs hs q h) t after
```

### sampler_free_final_absent — AspisRR31SamplerQueryLaw.lean:251

```lean
theorem sampler_free_final_absent
    (sample : Nat → Seed → Program Bytes State Public) (free : SamplerOracleFree sample)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
    let P
```

### sampler_free_mass — AspisRR31SamplerQueryLaw.lean:264

```lean
theorem sampler_free_mass
    (sample : Nat → Seed → Program Bytes State Public) (free : SamplerOracleFree sample)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) :
    let P
```

## AspisRR31VerifierCharge

Source: `docs/research/future-version/lean/refine/AspisRR31VerifierCharge.lean`. SHA256 `ec5c9e8cb0a6313fb266e1bf81d2b0cfad2b321c4903691f9cc6bfd5f44acb28`.

File context (imports, namespace, open declarations, generalized carriers):
```lean
import AspisRR29VerifierLocalization
import AspisR33Experiment

/-! Complete verifier charge. Both row-prefix starts (with the entire
terminal suffix) and terminal starts are charged. This conservative reduction
uses the proved 975 issued-call terminal bound; it does not assert that the
terminal decoder charge vanishes. Model result, not emitted refinement. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.AdaptiveFirstReadLaw
open AspisRR.LazyContext
open AspisPerStep.WeightedFirstRead
open AspisR1 OraclePortStoredExperimentC4 DecodedFirstReadUnionBound
open AspisRR.Repaired AspisRR.Operational
variable {Tape Seed O X M C Y : Type}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.dV_aspisR33 AspisRowStarts40.verifierCharge40
  AspisPerStep.RowStarts.capMax
```

### verifier_full_weight — AspisRR31VerifierCharge.lean:29

```lean
theorem verifier_full_weight (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 ≤
      verifierFullCharge
```

### verifier_full_mass — AspisRR31VerifierCharge.lean:65

```lean
theorem verifier_full_mass (D : LiteralByteProtocol.Decoder) (input : Input)
    (T : Table Bytes State) :
    lazyMean (fullVerifier D input) T
      (fun r => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) T r.1)) ≤ verifierFullCharge
```

### verifier_campaign_mass — AspisRR31VerifierCharge.lean:84

```lean
theorem verifier_campaign_mass (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Input) :
    lazyMean (verifierCampaign D P) emptyTable (fun r => AspisRR.VerifierPrefix.score r.2) ≤
      verifierFullCharge
```

### hits_mono — AspisRR31VerifierCharge.lean:111

```lean
theorem hits_mono (dec : Dec X M C Bytes State Y)
    (bad good : Prefix X M C → M → Table Bytes State → C → Prop)
    (imp : ∀ p m t c, bad p m t c → good p m t c)
    (t : Table Bytes State) (log : List (Bytes × State)) :
    hitsChain3 dec bad t log → hitsChain3 dec good t log
```

### verifier_block_generic — AspisRR31VerifierCharge.lean:124

```lean
theorem verifier_block_generic
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    let G
```

### final_verifier_charged — AspisRR31VerifierCharge.lean:156

```lean
theorem final_verifier_charged
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (whole : FinalWhole) :
    let G
```

## AspisRR31ResidualClosure

Source: `docs/research/future-version/lean/refine/AspisRR31ResidualClosure.lean`. SHA256 `2dfb5e3a99050fb358c241e334802a6ad9d8701cad5f740c2ca0404a09a07d58`.

File context (imports, namespace, open declarations, generalized carriers):
```lean
import AspisRR31SamplerQueryLaw
import AspisRR31VerifierCharge

/-! Complete fresh final-classifier bound under the sampler query law,
with the conservative full verifier charge. NOT a FreshKS or RR endpoint. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4
variable {Tape : Type}
attribute [local instance] Classical.propDecidable
```

### final_classifier_mass_oracle_free — AspisRR31ResidualClosure.lean:18

```lean
theorem final_classifier_mass_oracle_free (iv : State) (Q Q_H n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (free : SamplerOracleFree sample)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (whole : FinalWhole) :
    let P
```

### final_classifier_mass_sampler_cap — AspisRR31ResidualClosure.lean:45

```lean
theorem final_classifier_mass_sampler_cap (iv : State) (Q Q_H n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (c_sample Q_P : Nat) (cap : SamplerQueryCap sample c_sample)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (whole : FinalWhole) :
    let P
```

