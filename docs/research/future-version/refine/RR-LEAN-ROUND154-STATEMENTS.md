# Round 154 full theorem statements

All declarations are MODEL results. Source references below are relative to
docs/research/future-version/lean/refine. Each statement is transcribed from
the compiled source. Data definitions remain transparent in those sources.

## AspisRR154Average.lean

```lean
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
variable {Tape : Type} [Fintype Tape] [Nonempty Tape]
```

### reused_average_composition

AspisRR154Average.lean:40.

```lean
theorem reused_average_composition (T : Tape → Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat) (coins : HonestIdeal.Coins) :
    averageMass T (fun t => reused (T t) coins) ≤
      averageMass T (fun t => Round117.acceptedResidual D iv Q (T t) coins) +
      averageMass T (fun _ => Round64.MissingLabelSHA2 D) +
      averageMass T (fun _ => Round56.Collision iv Q) +
      averageMass T (fun _ => Round67.DuplicateHonestLeaf) +
      averageMass T (fun _ => Round80.Outside2 D) +
      averageMass T (fun _ => Round56.Reuse D)
```

### RR_end_average

AspisRR154Average.lean:52.

```lean
theorem RR_end_average (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Tape → Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_collision eps_duplicate eps_outside eps_reuse : ℚ) :
    let T := fun t => VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code (nc t) (pc t) adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ t H, Round95.HonestRunsClassified code (run H (T t)).2.2.2) →
    (∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) →
    (∀ t H, (eval H (erase (T t))).2.1.hashCalls ≤ Q_H) →
    (∀ t H, Round75.samplerReads H (T t) = Q_S) →
    (∀ t (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (T t) [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    AverageMissingTarget T D eps_missing → AverageCollisionTarget T iv Q eps_collision →
    AverageDuplicateTarget T eps_duplicate → AverageOutsideTarget T D eps_outside →
    AverageReuseTarget T D eps_reuse →
    AspisV8R19.OracleResampling.mean (fun t => weakMass (erase (T t))) ≤
      AspisV8R19.OracleResampling.mean (fun t => lazyMean (erase (T t)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T t))))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse
```

## AspisRR154Bound.lean

```lean
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
```

### reused_accept_bound

AspisRR154Bound.lean:15.

```lean
theorem reused_accept_bound (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_collision eps_duplicate eps_outside eps_reuse : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    MissingTarget T D eps_missing → CollisionTarget T iv Q eps_collision →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    ReuseTarget T D eps_reuse →
    mass T (reused T coins) ≤
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse
```

### RR_end

AspisRR154Bound.lean:56.

```lean
theorem RR_end (x0 : Public) (iv : State) (n c Q K Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (eps_missing eps_collision eps_duplicate eps_outside eps_reuse : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    MissingTarget T D eps_missing → CollisionTarget T iv Q eps_collision →
    DuplicateTarget T eps_duplicate → OutsideTarget T D eps_outside →
    ReuseTarget T D eps_reuse →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + eps_collision + eps_duplicate + eps_outside + eps_reuse
```

## AspisRR154Mass.lean

```lean
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
```

### reused_mass_composition

AspisRR154Mass.lean:44.

```lean
theorem reused_mass_composition (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat) (coins : HonestIdeal.Coins) :
    mass T (reused T coins) ≤
      mass T (Round117.acceptedResidual D iv Q T coins) +
      mass T (Round64.MissingLabelSHA2 D) + mass T (Round56.Collision iv Q) +
      mass T Round67.DuplicateHonestLeaf + mass T (Round80.Outside2 D) +
      mass T (Round56.Reuse D)
```

### materialized_score

AspisRR154Mass.lean:65.

```lean
theorem materialized_score (T : Trace SRun (Outcome × Bool)) (score : Run → ℚ) :
    lazyMean (Round104.materialize T) emptyTable (fun r => score (r.2.1,r.2.2.1)) =
      lazyMean (erase T) emptyTable score
```

### reused_coinScore

AspisRR154Mass.lean:73.

```lean
theorem reused_coinScore (produced : Run → List State) (r : Run)
    (coins : HonestIdeal.Coins) :
    HonestIdeal.coinScore (RootSplit.ReusedAccept produced) r =
      if RootSplit.ReusedAccept produced r coins then (1:ℚ) else 0
```

### endpoint_reused_mass

AspisRR154Mass.lean:81.

```lean
theorem endpoint_reused_mass (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) :
    lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.ReusedAccept (Round47.own T))) =
      mass T (reused T coins)
```

## AspisRR154Toy.lean

```lean
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
namespace Toy
```

### finish_eq

AspisRR154Toy.lean:34.

```lean
theorem finish_eq (o : Outcome) (P : Program Bytes State Bool) :
    finish o P = seq (lift .verifier P) (fun b => .done (o,b))
```

### shape

AspisRR154Toy.lean:40.

```lean
theorem shape (D : LiteralByteProtocol.Decoder) (f : Input) :
    campaign D f = .visit f.statement ⟨emptyTable,[],[]⟩
      (Round47.replay f.statement ⟨emptyTable,[],[]⟩ emptyRun)
      (finish (outcome f) (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (bad f)))
```

### finish_properties

AspisRR154Toy.lean:47.

```lean
theorem finish_properties (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool) :
    (run H (finish o P)).1 = (eval H P).1 ∧
    (run H (finish o P)).2.1.1 = o ∧ (run H (finish o P)).2.2.2 = []
```

### finish_cuts

AspisRR154Toy.lean:56.

```lean
theorem finish_cuts (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    ∀ f ∈ Round72.cuts H (finish o P) log calls,
      f.beforeCalls = calls ∧ f.origin = .verifier
```

### provider

AspisRR154Toy.lean:68.

```lean
theorem provider : ChronologicalProviderFixed 1 0 code
```

### law

AspisRR154Toy.lean:74.

```lean
theorem law : ConditionalTableLawFixed (Round47.simulator runs) 1 code
```

### sourceBudget

AspisRR154Toy.lean:80.

```lean
theorem sourceBudget : Round71.SourceOpeningBudget code
```

### classified

AspisRR154Toy.lean:84.

```lean
theorem classified : Round89.HonestRunsClassified code
```

### actual_properties

AspisRR154Toy.lean:97.

```lean
theorem actual_properties (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    (run H (campaign D f)).2.1.1 = outcome f ∧
    ∃ v, (run H (campaign D f)).2.2.2 = [v] ∧
      ∀ cut ∈ Round72.cuts H (campaign D f) [] [],
        cut.beforeCalls = [v] ∧ cut.origin = .verifier
```

### honest

AspisRR154Toy.lean:113.

```lean
theorem honest (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    Round95.HonestRunsClassified code (run H (campaign D f)).2.2.2
```

### budget

AspisRR154Toy.lean:118.

```lean
theorem budget (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign D f))).1 ≤ 1111
```

### hashBudget

AspisRR154Toy.lean:126.

```lean
theorem hashBudget (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    (eval H (erase (campaign D f))).2.1.hashCalls ≤ 0
```

### samplerTotal

AspisRR154Toy.lean:132.

```lean
theorem samplerTotal (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    Round75.samplerReads H (campaign D f) = 0
```

### zero_saves

AspisRR154Toy.lean:141.

```lean
theorem zero_saves (x : Public) (h : History) (after : List (Bytes × State)) (id : CommitmentId) :
    Round71.k [⟨x,h,Round47.replay x h emptyRun,after⟩] 1 id = 0
```

### ownerBound

AspisRR154Toy.lean:147.

```lean
theorem ownerBound (D : LiteralByteProtocol.Decoder) (f : Input)
    (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection)
    (atCut : (Round72.cuts H (campaign D f) [] [])[j]? = some cut)
    (_selected : Round110.selector (Round105.prefixOfCut cut) = some s) :
    Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 0
```

### mass_le_one

AspisRR154Toy.lean:159.

```lean
theorem mass_le_one (T : Trace SRun (Outcome × Bool)) (E : Round56.Observation → Prop) :
    mass T E ≤ 1
```

### rejected

AspisRR154Toy.lean:164.

```lean
theorem rejected (D : LiteralByteProtocol.Decoder) (f : Input) (H : Bytes → State) :
    (eval H (erase (campaign D f))).2.2 ≠ true
```

### evaluated

AspisRR154Toy.lean:174.

```lean
theorem evaluated (D : LiteralByteProtocol.Decoder) (f : Input) (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign D f)) = 0 ∧
    lazyMean (erase (campaign D f)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign D f)))) = 0 ∧
    mass (campaign D f) (reused (campaign D f) coins) = 0
```

### joint_satisfier

AspisRR154Toy.lean:214.

```lean
theorem joint_satisfier (D : LiteralByteProtocol.Decoder) (f : Input) (iv : State) :
    ChronologicalProviderFixed 1 0 code ∧
    ConditionalTableLawFixed (Round47.simulator runs) 1 code ∧
    Round71.SourceOpeningBudget code ∧
    (∀ H, Round95.HonestRunsClassified code (run H (campaign D f)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (campaign D f))).1 ≤ 1111) ∧
    (∀ H, (eval H (erase (campaign D f))).2.1.hashCalls ≤ 0) ∧
    (∀ H, Round75.samplerReads H (campaign D f) = 0) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection), (Round72.cuts H (campaign D f) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 0) ∧
    MissingTarget (campaign D f) D 1 ∧ CollisionTarget (campaign D f) iv 1111 1 ∧
    DuplicateTarget (campaign D f) 1 ∧ OutsideTarget (campaign D f) D 1 ∧
    ReuseTarget (campaign D f) D 1
```

### END_numeric

AspisRR154Toy.lean:231.

```lean
theorem END_numeric (D : LiteralByteProtocol.Decoder) (f : Input) (iv : State)
    (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign D f)) ≤ (5:ℚ)
```

## AspisRR154ToyAverage.lean

```lean
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
namespace ToyAverage
open AspisV8R19.OracleResampling
```

### average_one

AspisRR154ToyAverage.lean:20.

```lean
theorem average_one (D : LiteralByteProtocol.Decoder) (f : Input) (E : Round56.Observation → Prop) :
    averageMass (campaigns D f) (fun _ => E) ≤ 1
```

### joint_satisfier

AspisRR154ToyAverage.lean:25.

```lean
theorem joint_satisfier (D : LiteralByteProtocol.Decoder) (f : Input) (iv : State) :
    ChronologicalProviderFixed 1 0 Toy.code ∧
    ConditionalTableLawFixed (Round47.simulator Toy.runs) 1 Toy.code ∧
    Round71.SourceOpeningBudget Toy.code ∧
    (∀ (t : Fin 1) H, Round95.HonestRunsClassified Toy.code (run H (campaigns D f t)).2.2.2) ∧
    (∀ (t : Fin 1) H, firstReads emptyTable (eval H (erase (campaigns D f t))).1 ≤ 1111) ∧
    (∀ (t : Fin 1) H, (eval H (erase (campaigns D f t))).2.1.hashCalls ≤ 0) ∧
    (∀ (t : Fin 1) H, Round75.samplerReads H (campaigns D f t) = 0) ∧
    (∀ (t : Fin 1) (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaigns D f t) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 0) ∧
    AverageMissingTarget (campaigns D f) D 1 ∧
    AverageCollisionTarget (campaigns D f) iv 1111 1 ∧
    AverageDuplicateTarget (campaigns D f) 1 ∧
    AverageOutsideTarget (campaigns D f) D 1 ∧ AverageReuseTarget (campaigns D f) D 1
```

### evaluated

AspisRR154ToyAverage.lean:46.

```lean
theorem evaluated (D : LiteralByteProtocol.Decoder) (f : Input) (coins : HonestIdeal.Coins) :
    mean (fun t : Fin 1 => weakMass (erase (campaigns D f t))) = 0 ∧
    mean (fun t : Fin 1 => lazyMean (erase (campaigns D f t)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaigns D f t))))) = 0 ∧
    averageMass (campaigns D f) (fun t => reused (campaigns D f t) coins) = 0
```

### END_numeric

AspisRR154ToyAverage.lean:53.

```lean
theorem END_numeric (D : LiteralByteProtocol.Decoder) (f : Input) (iv : State)
    (coins : HonestIdeal.Coins) : mean (fun t : Fin 1 => weakMass (erase (campaigns D f t))) ≤ (5:ℚ)
```

## AspisRR154Violator.lean

```lean
namespace AspisRR.Round154
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
namespace DuplicateCharge
```

### duplicate

AspisRR154Violator.lean:24.

```lean
theorem duplicate (f : Input) (l : Leaf) (H : Bytes → State) :
    Round67.DuplicateHonestLeaf (run H (trace f l))
```

### no_other_events

AspisRR154Violator.lean:37.

```lean
theorem no_other_events (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (f : Input) (l : Leaf) (H : Bytes → State) :
    ¬ Round64.MissingLabelSHA2 D (run H (trace f l)) ∧
    ¬ Round56.Collision iv Q (run H (trace f l)) ∧
    ¬ Round80.Outside2 D (run H (trace f l)) ∧
    ¬ Round56.Reuse D (run H (trace f l))
```

### reused_event

AspisRR154Violator.lean:62.

```lean
theorem reused_event (f : Input) (p : Parsed)
    (parsed : AspisOneTx.parseSummed f.stored = some p) (base : Leaf)
    (H : Bytes → State) (coins : HonestIdeal.Coins) :
    let l := {base with label := committedRoot p 0}
    reused (trace f l) coins (run H (trace f l))
```

### numerical_violator

AspisRR154Violator.lean:82.

```lean
theorem numerical_violator (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (f : Input) (p : Parsed) (parsed : AspisOneTx.parseSummed f.stored = some p)
    (base : Leaf) (coins : HonestIdeal.Coins) :
    let l := {base with label := committedRoot p 0}
    let T := trace f l
    mass T (reused T coins) = 1 ∧
    mass T (Round117.acceptedResidual D iv Q T coins) = 0 ∧
    mass T Round67.DuplicateHonestLeaf = 1 ∧
    mass T (Round64.MissingLabelSHA2 D) = 0 ∧ mass T (Round56.Collision iv Q) = 0 ∧
    mass T (Round80.Outside2 D) = 0 ∧ mass T (Round56.Reuse D) = 0
```

### dropping_duplicate_false

AspisRR154Violator.lean:116.

```lean
theorem dropping_duplicate_false (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (f : Input) (p : Parsed) (parsed : AspisOneTx.parseSummed f.stored = some p)
    (base : Leaf) (coins : HonestIdeal.Coins) :
    let T := trace f {base with label := committedRoot p 0}
    MissingTarget T D 0 ∧ CollisionTarget T iv Q 0 ∧ OutsideTarget T D 0 ∧
    ReuseTarget T D 0 ∧ ¬ DuplicateTarget T 0 ∧
    ¬ (mass T (reused T coins) ≤ mass T (Round117.acceptedResidual D iv Q T coins) +
      mass T (Round64.MissingLabelSHA2 D) + mass T (Round56.Collision iv Q) +
      mass T (Round80.Outside2 D) + mass T (Round56.Reuse D))
```

