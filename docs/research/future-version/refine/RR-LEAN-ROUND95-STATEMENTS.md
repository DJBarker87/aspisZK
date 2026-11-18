# Round 95 — complete theorem statements and scope

All declarations below are authored mathematical/conditional operational-model theorems. None is a source-helper refinement, a complete client refinement, a provider implementation, a law/mass attachment, a join, or the endpoint.

Every explicit argument and hypothesis is reproduced in the full signatures. Definitions used in the signatures are in the same new sources or the unchanged imported round records. No hypotheses are hidden in new structures/classes.

## candidate_witness_composition

`AspisRR95CandidateWitness.lean:19`. The round90 accepted complete-build/all22 owning-read witness holds for every fixed accepted Candidate, preserving invocation and events.

```lean
theorem candidate_witness_composition (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round89.HonestRunsClassified code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      (Round56.Collision iv Q z ∨
        ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
            l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
            Round56.LeafRead z v j t l ∧
            ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos)) ∧
          (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
          (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z))
```

## firstIdx_le_at

`AspisRR95Chronology.lean:22`. First-read index is no later than any indexed occurrence.

```lean
theorem firstIdx_le_at (log : List (Bytes × State)) (a : Bytes) (v : State)
    (i : Nat) (hit : log[i]? = some (a,v)) : firstIdx a log ≤ i
```

## firstIdx_read

`AspisRR95Chronology.lean:38`. An actually read address has a first indexed occurrence.

```lean
theorem firstIdx_read (log : List (Bytes × State)) (a : Bytes) (read : Duplex.Read log a) :
    ∃ v, log[firstIdx a log]? = some (a,v)
```

## firstIdx_fresh

`AspisRR95Chronology.lean:50`. Earlier entries do not have the first-read address.

```lean
theorem firstIdx_fresh (log : List (Bytes × State)) (a : Bytes) :
    ∀ i, i < firstIdx a log → ∀ av, log[i]? = some av → av.1 ≠ a
```

## raw_location

`AspisRR95Chronology.lean:57`. An indexed raw-prefix read belongs to an outside cell or a particular completed call log.

```lean
theorem raw_location (es : List Cell) (i : Nat) (a : Bytes) (v : State)
    (hit : (raw es)[i]? = some (a,v)) :
    (∃ pre post source, es = pre ++ .outside source a v :: post ∧ i = (raw pre).length) ∨
    (∃ (pre post : List Cell) (x : Public) (h : History) (c : JointCall SRun) (j : Nat), es = pre ++ .call x h c :: post ∧
      c.log[j]? = some (a,v))
```

## game_sources

`AspisRR95Chronology.lean:88`. Outside cells before the terminal verifier have adversary or sampler origin, derived from game syntax.

```lean
theorem game_sources {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    ∀ source a v, Cell.outside source a v ∈ scan H (VisitTrace.game sample code nc pc adv j xs hs q h) →
      Round80.NonHonest source
```

## prior_save_duplicate

`AspisRR95Chronology.lean:129`. Distinct actual calls saving equal leaf inputs imply the existing DuplicateHonestLeaf under InstancePerCall; equal save coordinates are vacuous.

```lean
theorem prior_save_duplicate (z : Round56.Observation) (fresh : InstancePerCall z.2.2.2)
    (i j : Nat) (v w : Invocation SRun) (t u : Tree) (l m : Leaf)
    (hv : z.2.2.2[i]? = some v) (hw : z.2.2.2[j]? = some w)
    (sv : Round49.Saved v.call.privateRun t l) (sw : Round49.Saved w.call.privateRun u m)
    (different : v ≠ w) (address : l.address = m.address) : Round67.DuplicateHonestLeaf z
```

## outside_ledger_at

`AspisRR95Chronology.lean:145`. Outside cells occupy their exact chronological ledger index.

```lean
theorem outside_ledger_at (x0 : Public) (pre post : List Cell)
    (source : VisitTrace.Origin) (a : Bytes) (v : State) :
    let s := drive x0 0 Provenance.empty pre
    (drive x0 0 Provenance.empty (pre ++ .outside source a v :: post)).ledger[s.ledger.length]? =
      some ⟨a,v,.outside pre.length⟩
```

## saved_carries

`AspisRR95InstancePerCall.lean:42`. A structured save is an instance occurrence.

```lean
theorem saved_carries (r : SRun) (t : Tree) (l : Leaf)
    (saved : Round49.Saved r t l) : Carries r l.instanceId
```

## same_instance_vacuous

`AspisRR95InstancePerCall.lean:47`. Distinct indexed calls carrying equal instances contradict InstancePerCall.

```lean
theorem same_instance_vacuous (calls : List (Invocation SRun))
    (fresh : InstancePerCall calls) (i j : Nat) (v w : Invocation SRun)
    (id other : CommitmentId) (hv : calls[i]? = some v) (hw : calls[j]? = some w)
    (a : Carries v.call.privateRun id) (b : Carries w.call.privateRun other)
    (distinct : i ≠ j) (same : id = other) : False
```

## singleton_satisfier

`AspisRR95InstancePerCall.lean:54`. One actual call satisfies the occurrence freshness clause.

```lean
theorem singleton_satisfier (v : Invocation SRun) : InstancePerCall [v]
```

## repeated_call_violator

`AspisRR95InstancePerCall.lean:60`. Two indexed copies of a real structured-save call violate freshness, even if the records coincide.

```lean
theorem repeated_call_violator (x : Public) (l : Leaf) :
    ¬ InstancePerCall [Round56.hidden x l,Round56.hidden x l]
```

## source_height_joint

`AspisRR95InstancePerCall.lean:72`. The round89 production-height positive witness and the strengthened actual one-call honest conjunction coexist on the same code and oracle.

```lean
theorem source_height_joint (base : Leaf) (x : Public) (pub : SourcePublic x) (iv : State) :
    Round89.JointWitness base 18 x iv ∧
    ∃ H : Bytes → State,
      let call := (eval H (Round89.jointCode base 18 () x Provenance.empty.history)).2
      HonestRunsClassified (Round89.jointCode base 18)
        [⟨x,Provenance.empty.history,call,[]⟩] ∧
      call.log = (eval H (Round89.jointCode base 18 () x Provenance.empty.history)).1 ∧
      ¬ BinCombinedMerkleCollision.Coll iv (Round89.cellCount 18+75)
        (eval H (Round89.jointCode base 18 () x Provenance.empty.history))
```

## joint_satisfier

`AspisRR95JointSatisfier.lean:16`. The whole strengthened one-call conjunction holds for one code for every public input, history and oracle, including cache hits; height is fixed to 18.

```lean
theorem joint_satisfier (base : Leaf) (height : Nat) (production : height = 18)
    (x : Public) (h : History) (H : Bytes → State) :
    HonestRunsClassified (Round89.jointCode base height)
      [⟨x,h,(eval (complete h.table H) (Round89.jointCode base height () x h)).2,[]⟩]
```

## joint_real_build

`AspisRR95JointSatisfier.lean:25`. The universal whole conjunction and the round89 positive height18 witness coexist; the positive witness requires SourcePublic.

```lean
theorem joint_real_build (base : Leaf) (x : Public) (pub : SourcePublic x) (iv : State) :
    (∀ (y : Public) (h : History) (H : Bytes → State),
      HonestRunsClassified (Round89.jointCode base 18)
        [⟨y,h,(eval (complete h.table H) (Round89.jointCode base 18 () y h)).2,[]⟩]) ∧
    Round89.JointWitness base 18 x iv
```

## accepted_leaf_width

`AspisRR95PrefixRoute.lean:18`. The accepted parse and exact leaf-address equality establish a source-width target, without assuming historical-kind equality.

```lean
theorem accepted_leaf_width (stored : Bytes) (p : Parsed)
    (parsed : AspisOneTx.parseSummed stored = some p) (kind pos : Nat)
    (kb : kind < 3) (pb : pos < 22) (l : Leaf) (addr : l.address = leaf p kind pos) :
    SourceLeaf (Round58.slotTree kind) l
```

## prefix_leaf_route

`AspisRR95PrefixRoute.lean:47`. An authenticated source-width leaf first read in a literal unmatched pre-verifier prefix routes to OutsideAt2 or DuplicateHonestLeaf. Earlier honest calls use the exhaustive read classification.

```lean
theorem prefix_leaf_route :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    ∀ (before after : List Cell) (source : VisitTrace.Origin) (frame : Bytes) (answer : State),
      scan H G = before ++ .outside source frame answer :: after →
    ∀ (k : Nat) (v : Invocation SRun) (t u : Tree) (j : Nat) (l : Leaf) (root : State),
      z.2.2.2[k]? = some v → root ∈ (Round47.drawn v.publicInput v.history v.call).roots →
      ¬ Published before root → InstancePerCall z.2.2.2 →
      Round49.Saved v.call.privateRun t l → SourceLeaf u l → Round56.LeafRead z v j t l →
      firstIdx l.address z.1 < (raw before).length →
      Round80.OutsideAt2 z v l.instanceId t l.address ∨ Round67.DuplicateHonestLeaf z
```

## unmatched_root

`AspisRR95UnmatchedRoot.lean:24`. Every fixed accepted candidate, at every actual non-honest root-bearing cut with no earlier drawn-root match, has OutsideAt2 or ReuseAt at an authenticated opening, or DuplicateHonestLeaf or Coll. The statement keeps the existing parsed-target branch condition explicit.

```lean
theorem unmatched_root (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H G [] [], Round80.NonHonest f.origin →
      (∃ target : Fin 5, BinRawByteCollisionTargets.pred target f.address = some (committedRoot p kind)) →
      (∀ w ∈ f.beforeCalls, committedRoot p kind ∉ (Round47.drawn w.publicInput w.history w.call).roots) →
      (∃ (id : CommitmentId) (t : Tree) (pos : Nat),
        Round56.Instance v id t (committedRoot p kind) ∧ pos < 22 ∧
        (Round80.OutsideAt2 z v id t (leaf p kind pos) ∨ Round56.ReuseAt z id (leaf p kind pos))) ∨
      Round67.DuplicateHonestLeaf z ∨ Round56.Collision iv Q z
```

## unmatched_root_events

`AspisRR95UnmatchedRoot.lean:122`. The exact same leaf-level result is packaged into existing Outside2, Reuse, DuplicateHonestLeaf, Collision predicates on the same observation; no new event.

```lean
theorem unmatched_root_events (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H G [] [], Round80.NonHonest f.origin →
      (∃ target : Fin 5, BinRawByteCollisionTargets.pred target f.address = some (committedRoot p kind)) →
      (∀ w ∈ f.beforeCalls, committedRoot p kind ∉ (Round47.drawn w.publicInput w.history w.call).roots) →
      Round80.Outside2 D z ∨ Round56.Reuse D z ∨
        Round67.DuplicateHonestLeaf z ∨ Round56.Collision iv Q z
```
