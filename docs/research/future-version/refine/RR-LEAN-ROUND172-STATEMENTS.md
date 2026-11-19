Consumer: **Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse**.
The every-adversary terminal-arm target on the complete campaign is NOT proved.
All statements below are model theorems. No emitted Rust or Aeneas refinement is claimed.
The scope and hypotheses for each statement are audited in RR-LEAN-ROUND172-RECORD.md.

## AspisRR172LogicalReads.lean

```lean
import AspisRR171FreshLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]
```

### `logical_reads_law`

Exact full-view lazy-to-logical renewal law; does not establish hidden-label independence.
docs/research/future-version/lean/refine/AspisRR172LogicalReads.lean:27

```lean
theorem logical_reads_law (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean p t score =
      Round171.renewalMean (logicalReads t p) (fun r => score r.2)
```

### `logical_reads_fresh`

Freshness of the compressed program's oracle log; does not claim freshness of the original read log.
docs/research/future-version/lean/refine/AspisRR172LogicalReads.lean:53

```lean
theorem logical_reads_fresh (p : Program I A O) (t : Table I A) (H : I → A) :
    Round171.FreshLog t (eval H (logicalReads t p)).1
```

### `put_hit`

An existing-answer put leaves the table unchanged; no probability claim.
docs/research/future-version/lean/refine/AspisRR172LogicalReads.lean:66

```lean
theorem put_hit (t : Table I A) (input : I) (answer : A)
    (hit : t input = some answer) : put t input answer = t
```

### `logical_writes_cache`

First-write factoring preserves the final cache under ReadLog; no hidden-label law.
docs/research/future-version/lean/refine/AspisRR172LogicalReads.lean:88

```lean
theorem logical_writes_cache (t : Table I A) (tr : List (I × A))
    (valid : ReadLog t tr) :
    Round167.cacheWrites (logicalWrites t tr) t = Round167.cacheWrites tr t
```

### `eval_read_log`

Every completed-table program execution satisfies ReadLog; no campaign membership conclusion.
docs/research/future-version/lean/refine/AspisRR172LogicalReads.lean:105

```lean
theorem eval_read_log (p : Program I A O) (t : Table I A) (H : I → A) :
    ReadLog t (eval (complete t H) p).1
```

## AspisRR172Frontier.lean

```lean
import AspisRR172LogicalReads
import AspisRR171End

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {I A : Type} [DecidableEq I]
```

### `guarded_reads_valid`

The honest guard grammar implies ReadLog; no event estimate.
docs/research/future-version/lean/refine/AspisRR172Frontier.lean:24

```lean
theorem guarded_reads_valid (danger : I → Prop) (t : Table I A)
    (tr : List (I × A)) (shape : GuardedReads danger t tr) : ReadLog t tr
```

### `guarded_reads_safe`

Guarded misses and hits preserve safe cache cells; no campaign inventory attachment.
docs/research/future-version/lean/refine/AspisRR172Frontier.lean:32

```lean
theorem guarded_reads_safe (danger : I → Prop) (t : Table I A)
    (tr : List (I × A)) (shape : GuardedReads danger t tr)
    (input : I) (safe : ¬ danger input) :
    Round167.cacheWrites tr t input = t input
```

### `read_frontier_entries`

Exact pairing of the frontier's input list with its evaluated answers; no freshness claim.
docs/research/future-version/lean/refine/AspisRR172Frontier.lean:75

```lean
theorem read_frontier_entries (addresses : List Bytes) (H : Bytes → State) :
    (eval H (Round170.readFrontier addresses)).1 =
      addresses.zip ((eval H (Round170.readFrontier addresses)).1.map Prod.snd)
```

### `publication_cache_safe`

Derived safe-cell agreement for the restated frontier class; no whole-campaign membership.
docs/research/future-version/lean/refine/AspisRR172Frontier.lean:85

```lean
theorem publication_cache_safe {B S R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (labels : Fin B → State) (secret : Fin S → State) (H : Bytes → State)
    (input : Bytes) (safe : ¬ Round167.boundaryDanger labels secret decode input) :
    let v := eval H (Round170.readFrontier (List.ofFn (address labels secret)))
    Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
      (Round167.cacheWrites v.1 emptyTable) input = emptyTable input
```

### `publication_frontier_first_bad_law`

Exact first-bad law on each injective frontier branch; no original END event join.
docs/research/future-version/lean/refine/AspisRR172Frontier.lean:109

```lean
theorem publication_frontier_first_bad_law {O : Type} {B S R : Nat}
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (labels : Fin B → State) (secret : Fin S → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O) :
    let danger := Round167.boundaryDanger labels secret decode
    lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
      lazyMean (p (v.1.map Prod.snd))
        (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
          (Round167.cacheWrites v.1 emptyTable))
        (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0)) =
    mean (fun roots : Fin R → State => lazyMean (p (List.ofFn roots)) emptyTable
      (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧ danger input then (1:ℚ) else 0))
```

### `publication_frontier_bound`

Unnormalized arbitrary-suffix first-bad bound for the restated class; no B census or campaign instantiation.
docs/research/future-version/lean/refine/AspisRR172Frontier.lean:144

```lean
theorem publication_frontier_bound {O : Type} (b n r W Q : Nat)
    (left : Fin r → Fin b)
    (address : (Fin b → State) → (Fin n → State) → Fin r → Bytes)
    (right : (Fin b → State) → (Fin n → State) → Fin r → State)
    (reads : (Fin b → State) → (Fin n → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (p : List State → Program Bytes State O)
    (windows : ∀ (roots : Fin r → State) H,
      Round133.W (Round167.inputReads (eval H (p (List.ofFn roots))).1) ≤ W)
    (queries : ∀ (roots : Fin r → State) H, (eval H (p (List.ofFn roots))).1.length ≤ Q) :
    mean (fun labels : Fin b → State => mean (fun secret : Fin n → State =>
      if Function.Injective (address labels secret) then
        lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
          lazyMean (p (v.1.map Prod.snd))
            (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
              (Round167.cacheWrites v.1 emptyTable))
            (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
      else 0)) ≤ (W:ℚ)*b/(2:ℚ)^256 + (Q:ℚ)*n/(2:ℚ)^256
```

### `parent_frontier_membership`

Membership of the empty-read parent instance; no campaign membership.
docs/research/future-version/lean/refine/AspisRR172Frontier.lean:211

```lean
theorem parent_frontier_membership (B S R : Nat) (left : Fin R → Fin B)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (decode : Bytes → Bytes) :
    PublicationFrontier left
      (fun labels secret i => Fixed.nodeAddress (labels (left i)) (right labels secret i))
      right (fun _ _ _ => []) decode
```

## AspisRR172CampaignReads.lean

```lean
import AspisRR172Frontier
import AspisRR168Operational

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.indexedLog
  Round163Core.jointLog Round168.Fixed.callCode Round168.campaign
```

### `earlier_read_cached`

Consistent earlier reads are cached after the prelude; no event estimate.
docs/research/future-version/lean/refine/AspisRR172CampaignReads.lean:20

```lean
theorem earlier_read_cached (H : Bytes → State) (before : List (Bytes × State))
    (t : Table Bytes State) (input : Bytes)
    (consistent : ∀ entry ∈ before, entry.2 = H entry.1)
    (seen : (input,H input) ∈ before) :
    Round167.cacheWrites before t input = some (H input)
```

### `opening_replays_hit`

Both joint-code opening reads hit the earlier tree cache after transcript and challenge; no hidden-leaf census.
docs/research/future-version/lean/refine/AspisRR172CampaignReads.lean:29

```lean
theorem opening_replays_hit (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n : Nat) (x : Public) (t : Table Bytes State) :
    let pre := Round163Core.indexedLog σ b H (n+1) 0 ++
      Round77.buildLog H x (Round163Core.indexedValue σ b H (n+1) 0) Round87.payload 71 ++
      [(Fixed.challengeInput (Round77.buildState H x
        (Round163Core.indexedValue σ b H (n+1) 0) Round87.payload 71),
        H (Fixed.challengeInput (Round77.buildState H x
          (Round163Core.indexedValue σ b H (n+1) 0) Round87.payload 71))) ]
    let cache := Round167.cacheWrites pre t
    cache (Round163Core.indexedAddress σ b 0) = some (H (Round163Core.indexedAddress σ b 0)) ∧
    cache (Round163Core.indexedAddress σ b 1) = some (H (Round163Core.indexedAddress σ b 1))
```

### `cached_pair_no_writes`

Two existing-answer reads add no logical writes and preserve the cache; no independence claim.
docs/research/future-version/lean/refine/AspisRR172CampaignReads.lean:60

```lean
theorem cached_pair_no_writes (t : Table Bytes State) (a b : Bytes) (u v : State)
    (first : t a = some u) (second : t b = some v) :
    logicalWrites t [(a,u),(b,v)] = [] ∧
      Round167.cacheWrites [(a,u),(b,v)] t = t
```

### `round168_call_logical_law`

Exact logical-cell law for each modeled round168 call; no publication blindness conclusion.
docs/research/future-version/lean/refine/AspisRR172CampaignReads.lean:71

```lean
theorem round168_call_logical_law (coins : Fin Round168.coinCount)
    (x : Public) (h : History)
    (score : View Bytes State (JointCall SRun) → ℚ) :
    lazyMean (Round168.code coins x h) h.table score =
      Round171.renewalMean (logicalReads h.table (Round168.code coins x h))
        (fun r => score r.2)
```

### `round168_call_read_log`

Valid chronological hit discipline for each modeled call; no full frontier membership.
docs/research/future-version/lean/refine/AspisRR172CampaignReads.lean:81

```lean
theorem round168_call_read_log (coins : Fin Round168.coinCount)
    (x : Public) (h : History) (H : Bytes → State) :
    ReadLog h.table (eval (complete h.table H) (Round168.code coins x h)).1
```

### `round168_END_logical_law`

Exact complete-observation logical-cell law on the original END experiment for every adversary; no terminal bound.
docs/research/future-version/lean/refine/AspisRR172CampaignReads.lean:89

```lean
theorem round168_END_logical_law (coins : Fin Round168.coinCount)
    (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (score : View Bytes State Round56.Observation → ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game Round168.sample Round168.code (fun _ => coins) (fun _ => coins)
        adv 0 [] [] 0 Round168.Fixed.initial)
    lazyMean (Round104.materialize T) emptyTable score =
      Round171.renewalMean (logicalReads emptyTable (Round104.materialize T))
        (fun r => score r.2)
```

### `round168_END_repeat_hit`

Every actual earlier occurrence gives a cache hit at the repeated input; no new adversary premise or terminal bound.
docs/research/future-version/lean/refine/AspisRR172CampaignReads.lean:103

```lean
theorem round168_END_repeat_hit (coins : Fin Round168.coinCount)
    (adv : Adversary) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (before after : List (Bytes × State)) (input : Bytes)
    (split :
      let T := VisitTrace.experiment D AspisR33.dV_aspisR33
        (VisitTrace.game Round168.sample Round168.code (fun _ => coins) (fun _ => coins)
          adv 0 [] [] 0 Round168.Fixed.initial)
      (run H T).1 = before ++ (input,H input)::after)
    (seen : (input,H input) ∈ before) :
    Round167.cacheWrites before emptyTable input = some (H input)
```

### `logical_reads_unnormalized`

Good-branch transport followed by domination for a nonnegative score; no conditional normalization or hidden-label law.
docs/research/future-version/lean/refine/AspisRR172CampaignReads.lean:123

```lean
theorem logical_reads_unnormalized {I A O : Type} [DecidableEq I]
    [Fintype A] [Nonempty A] (p : Program I A O) (t : Table I A)
    (good : View I A O → Prop) (score : View I A O → ℚ)
    (positive : ∀ r, 0 ≤ score r) :
    lazyMean p t (fun r => if good r then score r else 0) ≤
      Round171.renewalMean (logicalReads t p) (fun r => score r.2)
```

## AspisRR172Terminal.lean

```lean
import AspisRR172CampaignReads

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round163Core.indexedLog Round163Core.indexedValue
```

### `guarded_of_read_log`

Valid honest read data with guarded addresses meets GuardedReads; no campaign inventory conclusion.
docs/research/future-version/lean/refine/AspisRR172Terminal.lean:16

```lean
theorem guarded_of_read_log {I A : Type} [DecidableEq I]
    (danger : I → Prop) (t : Table I A) (tr : List (I × A))
    (valid : ReadLog t tr) (shape : ∀ entry ∈ tr, danger entry.1) :
    GuardedReads danger t tr
```

### `guarded_logical_writes`

Every retained logical write has a guard; no count of eligible hidden labels.
docs/research/future-version/lean/refine/AspisRR172Terminal.lean:27

```lean
theorem guarded_logical_writes {I A : Type} [DecidableEq I]
    (danger : I → Prop) (t : Table I A) (tr : List (I × A))
    (shape : GuardedReads danger t tr) :
    ∀ entry ∈ logicalWrites t tr, danger entry.1
```

### `round168_tree_guarded`

All actual tree reads meet the salt/internal-child grammar; these guards are not identified with leaf-only eligibility.
docs/research/future-version/lean/refine/AspisRR172Terminal.lean:53

```lean
theorem round168_tree_guarded (tape : Nat → State) (h : History) (b : Leaf)
    (n i : Nat) (t : Table Bytes State) (H : Bytes → State) :
    let σ := Round168.Fixed.salts tape h
    let K := complete t H
    GuardedReads (fun input => ∃ label ∈ Round170.treeGuards σ b K n i,
      Round56.SuppliedLabel input label) t (Round163Core.indexedLog σ b K n i)
```

### `opening_replay_guarded`

Cached opening replay meets the hit clause for every guard predicate; no complete honest-phase factorization.
docs/research/future-version/lean/refine/AspisRR172Terminal.lean:67

```lean
theorem opening_replay_guarded (danger : Bytes → Prop) (t : Table Bytes State)
    (a b : Bytes) (u v : State) (first : t a = some u) (second : t b = some v) :
    GuardedReads danger t [(a,u),(b,v)]
```

### `publication_frontier_stopped_law`

Full stopped-observable publication law with chronological hits on an injective branch; no END event domination.
docs/research/future-version/lean/refine/AspisRR172Terminal.lean:75

```lean
theorem publication_frontier_stopped_law {O : Type} {B S R : Nat}
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (labels : Fin B → State) (secret : Fin S → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O)
    (score : List State → View Bytes State (Option O) → ℚ) :
    let danger := Round167.boundaryDanger labels secret decode
    lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
      lazyMean (Round167.stopBefore danger (p (v.1.map Prod.snd)))
        (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
          (Round167.cacheWrites v.1 emptyTable)) (score (v.1.map Prod.snd))) =
    mean (fun roots : Fin R → State =>
      lazyMean (Round167.stopBefore danger (p (List.ofFn roots))) emptyTable
        (score (List.ofFn roots)))
```

### `frontier_work_bound`

The restated class retains terminalEps with the named budgets; no campaign terminal-arm instantiation.
docs/research/future-version/lean/refine/AspisRR172Terminal.lean:107

```lean
theorem frontier_work_bound {O : Type} (B S R C_H k Q : Nat)
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right reads decode)
    (p : List State → Program Bytes State O)
    (windows : ∀ (roots : Fin R → State) H,
      Round133.W (Round167.inputReads (eval H (p (List.ofFn roots))).1) ≤
        64*(C_H+k*Round133.C_V))
    (queries : ∀ (roots : Fin R → State) H, (eval H (p (List.ofFn roots))).1.length ≤ Q) :
    mean (fun labels : Fin B → State => mean (fun secret : Fin S → State =>
      if Function.Injective (address labels secret) then
        lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
          lazyMean (p (v.1.map Prod.snd))
            (Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
              (Round167.cacheWrites v.1 emptyTable))
            (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
      else 0)) ≤ Round171.terminalEps B C_H k Q S
```

### `round168_seed_coordinate_count`

Exactly two private seed coordinates; no B census.
docs/research/future-version/lean/refine/AspisRR172Terminal.lean:132

```lean
theorem round168_seed_coordinate_count : Fintype.card (Fin 2) = 2
```

## AspisRR172Cells.lean

```lean
import AspisRR172Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
```

### `logical_writes_fresh`

The retained cell list is fresh under ReadLog; the original log may repeat.
docs/research/future-version/lean/refine/AspisRR172Cells.lean:14

```lean
theorem logical_writes_fresh {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (t : Table I A) (tr : List (I × A)) (valid : ReadLog t tr) :
    Round171.FreshLog t (logicalWrites t tr)
```

### `logical_writes_nodup`

Retained logical-cell keys are distinct; no assertion that distinct logical coordinates have distinct oracle answers.
docs/research/future-version/lean/refine/AspisRR172Cells.lean:30

```lean
theorem logical_writes_nodup {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (t : Table I A) (tr : List (I × A)) (valid : ReadLog t tr) :
    ((logicalWrites t tr).map Prod.fst).Nodup
```

### `round168_END_logical_cells`

For every adversary, complete END execution has distinct logical keys and the exact original final cache; no hidden-label law.
docs/research/future-version/lean/refine/AspisRR172Cells.lean:38

```lean
theorem round168_END_logical_cells (coins : Fin Round168.coinCount)
    (adv : Adversary) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game Round168.sample Round168.code (fun _ => coins) (fun _ => coins)
        adv 0 [] [] 0 Round168.Fixed.initial)
    let tr := (run H T).1
    ((logicalWrites emptyTable tr).map Prod.fst).Nodup ∧
      Round167.cacheWrites (logicalWrites emptyTable tr) emptyTable =
        Round167.cacheWrites tr emptyTable
```

### `one_parent_replay_membership`

The class contains a nonempty parent followed by a genuine cache-hit replay; no full campaign membership.
docs/research/future-version/lean/refine/AspisRR172Cells.lean:55

```lean
theorem one_parent_replay_membership {B S : Nat} (hidden : Fin B)
    (right : (Fin B → State) → (Fin S → State) → State)
    (decode : Bytes → Bytes) :
    PublicationFrontier (fun _ : Fin 1 => hidden)
      (fun labels secret (_ : Fin 1) => Fixed.nodeAddress (labels hidden) (right labels secret))
      (fun labels secret (_ : Fin 1) => right labels secret)
      (fun labels secret roots => frontierEntries
        (fun labels secret (_ : Fin 1) => Fixed.nodeAddress (labels hidden) (right labels secret))
        labels secret roots) decode
```
