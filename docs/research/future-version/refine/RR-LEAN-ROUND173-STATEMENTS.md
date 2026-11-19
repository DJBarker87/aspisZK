# Round 173 theorem statements

All declarations below are in `AspisRR.Round173` and are model theorems. Source definitions determine the displayed inventories and caches. The record explains the scope and hypotheses.

## AspisRR173Phases

Source sha256: `f4fab7f1e17ecfd60fa96e92dc1fc8a770be423869c1a317bec5cd2cb46742ab`.

```lean
import AspisRR172Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round173
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedLog Round163Core.indexedValue
  Round168.Fixed.inputs Round168.Fixed.sampleLog
```

### empty_safe

[AspisRR173Phases.lean:16](../lean/refine/AspisRR173Phases.lean#L16)

```lean
theorem empty_safe {B S : Nat} (labels : Fin B → State) (secret : Fin S → State) :
    ¬ Round167.boundaryDanger labels secret Round168.seedCandidate []
```

### guarded_safe_absent

[AspisRR173Phases.lean:24](../lean/refine/AspisRR173Phases.lean#L24)

```lean
theorem guarded_safe_absent {I A : Type} [DecidableEq I]
    (danger : I → Prop) (t : Table I A) (tr : List (I × A))
    (valid : Round172.GuardedReads danger t tr) (a : I) (v : A)
    (safe : ¬ danger a) (absent : t a = none) : (a,v) ∉ tr
```

### sampler_not_guarded

[AspisRR173Phases.lean:46](../lean/refine/AspisRR173Phases.lean#L46)

```lean
theorem sampler_not_guarded {B S : Nat} (labels : Fin B → State)
    (secret : Fin S → State) (tape : Nat → State) (H : Bytes → State) (a : Nat) :
    ¬ Round172.GuardedReads (Round167.boundaryDanger labels secret Round168.seedCandidate)
      emptyTable (Round168.Fixed.sampleLog tape H a)
```

### public_background_safe

[AspisRR173Phases.lean:58](../lean/refine/AspisRR173Phases.lean#L58)

```lean
theorem public_background_safe {I A : Type} [DecidableEq I]
    (danger : I → Prop) (background : Table I A) (tr : List (I × A))
    (shape : Round172.GuardedReads danger background tr)
    (a : I) (safe : ¬ danger a) :
    Round167.cacheWrites tr background a = background a
```

### public_phase_logical_law

[AspisRR173Phases.lean:67](../lean/refine/AspisRR173Phases.lean#L67)

```lean
theorem public_phase_logical_law {I A O : Type} [DecidableEq I]
    [Fintype A] [Nonempty A] (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean p t score =
      Round171.renewalMean (Round172.logicalReads t p) (fun r => score r.2)
```

### sampler_write_classification

[AspisRR173Phases.lean:76](../lean/refine/AspisRR173Phases.lean#L76)

```lean
theorem sampler_write_classification (seeds : Round168.SeedTape)
    (H : Bytes → State) (a : Nat) (entry : Bytes × State)
    (mem : entry ∈ Round168.Fixed.sampleLog (Round168.expand seeds) H a) :
    entry.1 = [] ∨ Round167.secretInput seeds Round168.seedCandidate entry.1
```

### semantic_phase_eval

[AspisRR173Phases.lean:101](../lean/refine/AspisRR173Phases.lean#L101)

```lean
theorem semantic_phase_eval (H : Bytes → State) (x : Public) (root : State) :
    eval H (semanticPhase x root) = (semanticLog H x root,())
```

### semantic_phase_reads

[AspisRR173Phases.lean:105](../lean/refine/AspisRR173Phases.lean#L105)

```lean
theorem semantic_phase_reads (H : Bytes → State) (x : Public) (root : State) :
    (semanticLog H x root).length = 73
```

### joint_phase_factorization

[AspisRR173Phases.lean:111](../lean/refine/AspisRR173Phases.lean#L111)

```lean
theorem joint_phase_factorization (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n : Nat) (x : Public) :
    Round163Core.jointLog σ b n H x =
      Round163Core.indexedLog σ b H n 0 ++
      semanticLog H x (Round163Core.indexedValue σ b H n 0) ++
      [(Round163Core.indexedAddress σ b 0,H (Round163Core.indexedAddress σ b 0)),
       (Round163Core.indexedAddress σ b 1,H (Round163Core.indexedAddress σ b 1))]
```

### joint_openings_no_writes

[AspisRR173Phases.lean:122](../lean/refine/AspisRR173Phases.lean#L122)

```lean
theorem joint_openings_no_writes (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n : Nat) (x : Public) (t : Table Bytes State) :
    let pre
```

### pack_no_reads

[AspisRR173Phases.lean:135](../lean/refine/AspisRR173Phases.lean#L135)

```lean
theorem pack_no_reads (σ : Leaf → Nat → State) (n : Nat) (x : Public)
    (c : JointCall SRun) (H : Bytes → State) :
    (eval H (.done (Round163Core.publish σ n x c) :
      Program Bytes State (JointCall SRun))).1 = []
```

### campaign_call_phases

[AspisRR173Phases.lean:142](../lean/refine/AspisRR173Phases.lean#L142)

```lean
theorem campaign_call_phases (tape : Nat → State) (H : Bytes → State) :
    (Round168.Fixed.firstTrack tape H).1 =
      Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 0))
        (Round156.base 0) H 18 0 ++
      semanticLog H Round155.fixedPublic
        (Round168.Fixed.indexedValue tape (Round156.base 0) H 18 0) ++
      [(Round168.Fixed.indexedAddress tape (Round156.base 0) H 0,
        H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 0)),
       (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1,
        H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1))] ∧
    (Round168.Fixed.secondTrack tape H).1 =
      Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 1))
        (Round156.base 1) H 18 0 ++
      semanticLog H Round155.fixedPublic
        (Round168.Fixed.indexedValue tape (Round156.base 1) H 18 0) ++
      [(Round168.Fixed.indexedAddress tape (Round156.base 1) H 0,
        H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 0)),
       (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1,
        H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1))]
```

```lean
end AspisRR.Round173
end
```

## AspisRR173Background

Source sha256: `2c5992678e72f8ae9b055c0fcb88ed444bd60fe503f4b0251967996c74d6e585`.

```lean
import AspisRR173Phases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round173
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round168.Fixed.sampleLog Round168.Fixed.inputs
  Round168.Fixed.sample Round168.Fixed.readAll
```

### background_cache_safe

[AspisRR173Background.lean:30](../lean/refine/AspisRR173Background.lean#L30)

```lean
theorem background_cache_safe {B S R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (base : List State → Table Bytes State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : BackgroundFrontier left address right base reads decode)
    (labels : Fin B → State) (secret : Fin S → State) (H : Bytes → State)
    (input : Bytes) (safe : ¬ Round167.boundaryDanger labels secret decode input) :
    let v := eval H (Round170.readFrontier (List.ofFn (address labels secret)))
    Round167.cacheWrites (reads labels secret (v.1.map Prod.snd))
      (Round167.cacheWrites v.1 (base (v.1.map Prod.snd))) input =
        base (v.1.map Prod.snd) input
```

### background_first_bad_law

[AspisRR173Background.lean:55](../lean/refine/AspisRR173Background.lean#L55)

```lean
theorem background_first_bad_law {O : Type} {B S R : Nat}
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (base : List State → Table Bytes State)
    (reads : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : BackgroundFrontier left address right base reads decode)
    (labels : Fin B → State) (secret : Fin S → State)
    (distinct : Function.Injective (address labels secret))
    (p : List State → Program Bytes State O) :
    let danger
```

### sampler_not_publication_frontier

[AspisRR173Background.lean:89](../lean/refine/AspisRR173Background.lean#L89)

```lean
theorem sampler_not_publication_frontier {B S R : Nat} (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (tape : Nat → State) (H : Bytes → State) (a : Nat) :
    ¬ Round172.PublicationFrontier left address right
      (fun _ _ _ => Round168.Fixed.sampleLog tape H a) Round168.seedCandidate
```

### guarded_public_cell

[AspisRR173Background.lean:102](../lean/refine/AspisRR173Background.lean#L102)

```lean
theorem guarded_public_cell (danger : Bytes → Prop) (publicKey : Bytes)
    (H : Bytes → State) (t : Table Bytes State) (tr : List (Bytes × State))
    (valid : Round172.ReadLog t tr)
    (consistent : ∀ e ∈ tr, e.2 = H e.1)
    (publicHit : t publicKey = some (H publicKey))
    (shape : ∀ e ∈ tr, e.1 = publicKey ∨ danger e.1) :
    Round172.GuardedReads danger t tr
```

### sampler_guarded_background

[AspisRR173Background.lean:127](../lean/refine/AspisRR173Background.lean#L127)

```lean
theorem sampler_guarded_background {B : Nat} (labels : Fin B → State)
    (seeds : Round168.SeedTape) (H : Bytes → State) (a : Nat) :
    Round172.GuardedReads (Round167.boundaryDanger labels seeds Round168.seedCandidate)
      (put emptyTable [] (H [])) (Round168.Fixed.sampleLog (Round168.expand seeds) H a)
```

```lean
end AspisRR.Round173
end
```

## AspisRR173Census

Source sha256: `f7fbaf2dbd33f5ac0c241c5f9042bdc61cdfe9138c8491331b36004f735f7363`.

```lean
import AspisRR173Phases
import AspisRR170TreeBoundary

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round173
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.indexedLog
  Round163Core.indexedBuild Round163Core.jointRun
```

### replay_visible

[AspisRR173Census.lean:18](../lean/refine/AspisRR173Census.lean#L18)

```lean
theorem replay_visible (x : Public) (h : History) (r : SRun) (after : List (Bytes × State))
    (saved : ∀ l ∈ Round71.openings r, ∃ t, Round49.Saved r t l) (l : Leaf) :
    Round56.Visible ⟨x,h,Round47.replay x h r,after⟩ l ↔ l ∈ Round71.openings r
```

### joint_visible

[AspisRR173Census.lean:37](../lean/refine/AspisRR173Census.lean#L37)

```lean
theorem joint_visible (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n : Nat) (x : Public) (h : History) (agree : TableAgrees H h.table)
    (result : Reply) (after : List (Bytes × State)) (l : Leaf) :
    Round56.Visible ⟨x,h,Round47.replay x h
      {Round163Core.jointRun σ b (n+1) H x with result := result},after⟩ l ↔
      l = callLeaf σ b H (n+1) 0 ∨ l = callLeaf σ b H (n+1) 1
```

### callAt_visible

[AspisRR173Census.lean:74](../lean/refine/AspisRR173Census.lean#L74)

```lean
theorem callAt_visible (tape : Nat → State) (H : Bytes → State) (a : Fin 2) (l : Leaf) :
    Round56.Visible (callAt tape H a) l ↔
      l = leafAt tape H a ⟨0,by decide⟩ ∨ l = leafAt tape H a ⟨1,by decide⟩
```

### pair_known

[AspisRR173Census.lean:88](../lean/refine/AspisRR173Census.lean#L88)

```lean
theorem pair_known (tape : Nat → State) (H : Bytes → State) (a : Fin 2) (label : State) :
    Round59.KnownLabel [callAt tape H 0,callAt tape H 1]
      (Round156.base a.val).instanceId label ↔
    label = (leafAt tape H a ⟨0,by decide⟩).label ∨
      label = (leafAt tape H a ⟨1,by decide⟩).label
```

### known_members

[AspisRR173Census.lean:133](../lean/refine/AspisRR173Census.lean#L133)

```lean
theorem known_members (calls : List (Invocation SRun)) (id : CommitmentId) (label : State) :
    Round59.KnownLabel calls id label ↔
      ∃ v ∈ calls, ∃ l, Round56.Visible v l ∧ l.instanceId = id ∧ l.label = label
```

### known_cut_core

[AspisRR173Census.lean:145](../lean/refine/AspisRR173Census.lean#L145)

```lean
theorem known_cut_core (calls : List (Invocation SRun)) (id : CommitmentId) (label : State) :
    Round59.KnownLabel (cutCore calls) id label ↔ Round59.KnownLabel calls id label
```

### campaign_known_cut

[AspisRR173Census.lean:157](../lean/refine/AspisRR173Census.lean#L157)

```lean
theorem campaign_known_cut (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (id : CommitmentId) (label : State) :
    Round59.KnownLabel (run H (Round168.Fixed.campaign tape f D)).2.2.2 id label ↔
      Round59.KnownLabel [callAt tape H 0,callAt tape H 1] id label
```

### eligible_exact

[AspisRR173Census.lean:177](../lean/refine/AspisRR173Census.lean#L177)

```lean
theorem eligible_exact (tape : Nat → State) (H : Bytes → State) (a : Fin 2)
    (distinct : Function.Injective (fun p => (leafAt tape H a p).label)) :
    eligible tape H a = Finset.univ \ {⟨0,by decide⟩,⟨1,by decide⟩}
```

### eligible_count

[AspisRR173Census.lean:185](../lean/refine/AspisRR173Census.lean#L185)

```lean
theorem eligible_count (tape : Nat → State) (H : Bytes → State) (a : Fin 2)
    (distinct : Function.Injective (fun p => (leafAt tape H a p).label)) :
    (eligible tape H a).card = 262142
```

```lean
end AspisRR.Round173
end
```

## AspisRR173Inventory

Source sha256: `a81cbbd76f6edbf15d6c2cf9fbcfa4f7842431945c3c1662a893b63bae44cde3`.

```lean
import AspisRR173Census

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round173
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.indexedLog
  Round163Core.indexedBuild Round163Core.jointRun Round168.Fixed.callCode
  Round168.Fixed.campaign
```

### queryCap_eq

[AspisRR173Inventory.lean:19](../lean/refine/AspisRR173Inventory.lean#L19)

```lean
theorem queryCap_eq : queryCap = Round168.Fixed.Q
```

### indexed_leaf_saved_position

[AspisRR173Inventory.lean:22](../lean/refine/AspisRR173Inventory.lean#L22)

```lean
theorem indexed_leaf_saved_position (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (root : State) (n i off j : Nat) (bound : j < 2^n) :
    ∃ event, (event,Round163Core.indexedLeaf σ b (2^n*i+j)
      (H (Round163Core.indexedAddress σ b (2^n*i+j))) root) ∈
      (Round163Core.indexedBuild σ b H root n i off).leaves
```

### callAt_saved

[AspisRR173Inventory.lean:50](../lean/refine/AspisRR173Inventory.lean#L50)

```lean
theorem callAt_saved (tape : Nat → State) (H : Bytes → State)
    (a : Fin 2) (p : Fin Round168.Fixed.L) :
    Round49.Saved (callAt tape H a).call.privateRun .C1 (leafAt tape H a p)
```

### campaign_coordinate_saved

[AspisRR173Inventory.lean:66](../lean/refine/AspisRR173Inventory.lean#L66)

```lean
theorem campaign_coordinate_saved (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (a : Fin 2) (p : Fin Round168.Fixed.L) :
    Round67.HonestSave (run H (Round168.Fixed.campaign tape f D)).2.2.2 .C1
      (leafAt tape H a p)
```

### campaign_coordinate_issued

[AspisRR173Inventory.lean:85](../lean/refine/AspisRR173Inventory.lean#L85)

```lean
theorem campaign_coordinate_issued (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (a : Fin 2) (p : Fin Round168.Fixed.L) :
    ((leafAt tape H a p).address,(leafAt tape H a p).label) ∈
      (run H (Round168.Fixed.campaign tape f D)).1
```

### campaign_labels_injective

[AspisRR173Inventory.lean:107](../lean/refine/AspisRR173Inventory.lean#L107)

```lean
theorem campaign_labels_injective (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) :
    Function.Injective (fun ap : Fin 2 × Fin Round168.Fixed.L =>
      (leafAt tape H ap.1 ap.2).label)
```

### campaign_eligible_count

[AspisRR173Inventory.lean:135](../lean/refine/AspisRR173Inventory.lean#L135)

```lean
theorem campaign_eligible_count (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) (a : Fin 2) :
    (eligible tape H a).card = 262142
```

### campaign_B

[AspisRR173Inventory.lean:149](../lean/refine/AspisRR173Inventory.lean#L149)

```lean
theorem campaign_B (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) :
    (∑ a : Fin 2, (eligible tape H a).card) = 524284
```

### campaign_B_labels

[AspisRR173Inventory.lean:161](../lean/refine/AspisRR173Inventory.lean#L161)

```lean
theorem campaign_B_labels (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) :
    (∑ a : Fin 2, (eligibleLabels tape H a).card) = 524284
```

### constant_oracle_no_eligible

[AspisRR173Inventory.lean:178](../lean/refine/AspisRR173Inventory.lean#L178)

```lean
theorem constant_oracle_no_eligible (tape : Nat → State) (a : Fin 2) :
    eligible tape (fun _ => 0) a = ∅
```

### campaign_S

[AspisRR173Inventory.lean:187](../lean/refine/AspisRR173Inventory.lean#L187)

```lean
theorem campaign_S : Fintype.card (Fin 2) = 2
```

```lean
end AspisRR.Round173
end
```

## AspisRR173Terminal

Source sha256: `fcc4af58116eb6fd79d792f38fb5cdb50cb49ff053dfabc46d45f908948cdc7f`.

```lean
import AspisRR173Inventory

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round173
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.indexedLog
  Round163Core.jointRun Round168.Fixed.callCode Round168.Fixed.campaign
```

### indexed_saved_exact

[AspisRR173Terminal.lean:17](../lean/refine/AspisRR173Terminal.lean#L17)

```lean
theorem indexed_saved_exact (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (root : State) (n i off : Nat) (t : Tree) (l : Leaf) (v : State)
    (p c : Bool) (o : State × List Bytes)
    (mem : .commit t l v p c o ∈ Round163Core.indexedEvents σ b H root n i off) :
    l = Round163Core.indexedLeaf σ b l.position
      (H (Round163Core.indexedAddress σ b l.position)) root
```

### joint_saved_exact

[AspisRR173Terminal.lean:35](../lean/refine/AspisRR173Terminal.lean#L35)

```lean
theorem joint_saved_exact (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n : Nat) (x : Public) (t : Tree) (l : Leaf)
    (saved : Round49.Saved (Round163Core.jointRun σ b n H x) t l) :
    l = callLeaf σ b H n l.position
```

### campaign_saved_exact

[AspisRR173Terminal.lean:51](../lean/refine/AspisRR173Terminal.lean#L51)

```lean
theorem campaign_saved_exact (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (Round168.Fixed.campaign tape f D)).2.2.2 t l) :
    ∃ a : Fin 2, ∃ p : Fin Round168.Fixed.L, l = leafAt tape H a p
```

### terminal_eligible_window

[AspisRR173Terminal.lean:71](../lean/refine/AspisRR173Terminal.lean#L71)

```lean
theorem terminal_eligible_window (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State)
    (arm : Round164.TerminalArm D (run H (Round168.Fixed.campaign tape f D))) :
    ∃ (a : Fin 2) (p : Fin Round168.Fixed.L) (input : Bytes) (answer : State),
      p ∈ eligible tape H a ∧
      (input,answer) ∈ (Round64.terminal D (run H (Round168.Fixed.campaign tape f D))).1 ∧
      Round56.SuppliedLabel input (leafAt tape H a p).label
```

### charged_terminal_census

[AspisRR173Terminal.lean:99](../lean/refine/AspisRR173Terminal.lean#L99)

```lean
theorem charged_terminal_census (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (charged : Round170.chargedTerminal D iv queryCap
      (run H (Round168.Fixed.campaign tape f D))) :
    (∑ a : Fin 2, (eligible tape H a).card) = 524284 ∧
    ∃ (a : Fin 2) (p : Fin Round168.Fixed.L) (input : Bytes) (answer : State),
      p ∈ eligible tape H a ∧
      (input,answer) ∈ (Round64.terminal D (run H (Round168.Fixed.campaign tape f D))).1 ∧
      Round56.SuppliedLabel input (leafAt tape H a p).label
```

```lean
end AspisRR.Round173
end
```
