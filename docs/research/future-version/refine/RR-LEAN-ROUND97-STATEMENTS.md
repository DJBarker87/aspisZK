# RR-LEAN round 97 — full statements and hypothesis audit

These are conditional operational-model and byte-shape results, not source refinement, a probability-law attachment, or closure of obligation 8. Names below are in `AspisRR.Round97`. Client pin: `aee17fea8c4c1a015fe04de70cef1a283be2519e`.

The literal root-bearing input and actual non-honest game-cut antecedents in `root_cut_attachment` remain explicit. No successful-selection, prior-publication, prior-coverage, parser-adequacy or producing-chain-attachment assumption is added. The existential cut required for the GLOBAL accepted-candidate theorem is not proved.

## `run_seq` — `AspisRR97CutTransport.lean:22`

Exact run composition, extending every earlier Invocation.after by the continuation log. No Prop premises.

```lean
theorem run_seq (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R) :
    run H (VisitTrace.seq P k) =
      ((run H P).1 ++ (run H (k (run H P).2.1)).1,
       (run H (k (run H P).2.1)).2.1,
       (run H P).2.2.1 ++ (run H (k (run H P).2.1)).2.2.1,
       ((run H P).2.2.2.map (extendCall (run H (k (run H P).2.1)).1)) ++
         (run H (k (run H P).2.1)).2.2.2)
```

## `cuts_seq` — `AspisRR97CutTransport.lean:36`

Exact full cut-list composition with the same call extension. No Prop premises.

```lean
theorem cuts_seq (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    let tail := (run H (k (run H P).2.1)).1
    Round72.cuts H (VisitTrace.seq P k) log (calls.map (extendCall tail)) =
      (Round72.cuts H P log calls).map (extendCut tail) ++
      Round72.cuts H (k (run H P).2.1) (log ++ (run H P).1)
        ((calls ++ (run H P).2.2.2).map (extendCall tail))
```

## `prefix_cut` — `AspisRR97CutTransport.lean:58`

An indexed game cut transports to the same all-query index after composition. Sole Prop premise is the literal indexed cut being transported; a generic local transport lemma.

```lean
theorem prefix_cut (H : Bytes → State) (P : Trace SRun O) (k : O → Trace SRun R)
    (i : Nat) (f : Round72.QueryCut)
    (hit : (Round72.cuts H P [] [])[i]? = some f) :
    let tail := (run H (k (run H P).2.1)).1
    (Round72.cuts H (VisitTrace.seq P k) [] [])[i]? = some (extendCut tail f)
```

## `prefix_data` — `AspisRR97CutTransport.lean:72`

Equality of the data projection and of the retained selector across the extended cut. No Prop premises.

```lean
theorem prefix_data (tail : List (Bytes × State)) (f : Round72.QueryCut) :
    (extendCut tail f).beforeCalls.map Round57.invocationData =
      f.beforeCalls.map Round57.invocationData ∧
    Round96.selector ((extendCut tail f).beforeCalls.map Round57.invocationData)
      (extendCut tail f).address =
      Round96.selector (f.beforeCalls.map Round57.invocationData) f.address
```

## `available_extend` — `AspisRR97InventoryTransport.lean:15`

Exact Available’ equivalence for after-extended calls, at every supplied cut/id/position. No Prop premises.

```lean
theorem available_extend (calls : List (Invocation SRun)) (tail : List (Bytes × State))
    (cut : Nat) (id : CommitmentId) (position : Nat) :
    Round69.Available' (calls.map (extendCall tail)) cut id position ↔
      Round69.Available' calls cut id position
```

## `inventory_extend` — `AspisRR97InventoryTransport.lean:32`

Exact openedPositions equality at every supplied cut/id. No Prop premises.

```lean
theorem inventory_extend (calls : List (Invocation SRun)) (tail : List (Bytes × State))
    (cut : Nat) (id : CommitmentId) :
    Round69.openedPositions (calls.map (extendCall tail)) cut id =
      Round69.openedPositions calls cut id
```

## `opened_extend` — `AspisRR97InventoryTransport.lean:39`

Exact raw pullback inventory equality at an extended cut. No Prop premises.

```lean
theorem opened_extend (f : Round72.QueryCut) (tail : List (Bytes × State))
    (id : CommitmentId) (kind : Nat) :
    Round73.opened (extendCut tail f) (id,kind) = Round73.opened f (id,kind)
```

## `publication_extend` — `AspisRR97InventoryTransport.lean:47`

Equivalence of prefix drawn publication after call extension. No Prop premises.

```lean
theorem publication_extend (f : Round72.QueryCut) (tail : List (Bytes × State)) (root : State) :
    (∃ w ∈ (extendCut tail f).beforeCalls,
      root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ↔
    (∃ w ∈ f.beforeCalls,
      root ∈ (Round47.drawn w.publicInput w.history w.call).roots)
```

## `filter_extend` — `AspisRR97PaidTransport.lean:19`

Paid-origin filter commutes with after-extension. No Prop premises.

```lean
theorem filter_extend (xs : List Round72.QueryCut) (tail : List (Bytes × State)) :
    ((xs.map (extendCut tail)).filter paidOrigin) =
      (xs.filter paidOrigin).map (extendCut tail)
```

## `verifier_unpaid` — `AspisRR97PaidTransport.lean:28`

The appended verifier contributes no paid cut; no queries or rejection paths removed. No Prop premises.

```lean
theorem verifier_unpaid (H : Bytes → State) (P : Program Bytes State O) (k : O → R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    (Round72.cuts H (VisitTrace.seq (VisitTrace.lift .verifier P) (fun o => .done (k o)))
      log calls).filter paidOrigin = []
```

## `paid_experiment` — `AspisRR97PaidTransport.lean:41`

Full paid-list equality after appending the verifier. No Prop premises.

```lean
theorem paid_experiment (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let tail := (eval H (AspisR33.HitMass.verifier D d (run H G).2.1.forgery)).1
    Round75.paid H (VisitTrace.experiment D d G) =
      (Round75.paid H G).map (extendCut tail)
```

## `paid_index` — `AspisRR97PaidTransport.lean:63`

Preserves the same paid INDEX, including repeated identical inputs and cache hits. Sole Prop premise is literal indexed membership.

```lean
theorem paid_index (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Nat) (f : Round72.QueryCut)
    (hit : (Round75.paid H G)[i]? = some f) :
    let tail := (eval H (AspisR33.HitMass.verifier D d (run H G).2.1.forgery)).1
    (Round75.paid H (VisitTrace.experiment D d G))[i]? = some (extendCut tail f)
```

## `family_experiment` — `AspisRR97PaidTransport.lean:73`

Exact equality of the paid families; the same extra final-submission index belongs to both. No Prop premises. Membership is not final-slot selection or coverage.

```lean
theorem family_experiment (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    Round75.family H (VisitTrace.experiment D d G) = Round75.family H G ∧
    (Round75.paid H G).length ∈ Round75.family H (VisitTrace.experiment D d G)
```

## `absorb_not_initial` — `AspisRR97ParserAudit.lean:15`

A generic absorb frame cannot be a public-init prefix. Byte-shape fact; no Prop premises.

```lean
theorem absorb_not_initial (s : State) (row : Nat) (payload : Bytes) :
    (RawTranscriptFrameBytes.absorb s row payload).take 38 ≠
      RawTranscriptFrameBytes.semanticDomain
```

## `squeeze_not_root_frame` — `AspisRR97ParserAudit.lean:25`

Round96.inputRoot returns none on EVERY squeeze address. Byte-shape fact; no Prop premises. Not an accepted-context counterexample.

```lean
theorem squeeze_not_root_frame (s : State) :
    Round96.inputRoot (Fixed.challengeInput s) = none
```

## `row30_not_root_frame` — `AspisRR97ParserAudit.lean:37`

Round96.inputRoot returns none on EVERY row30 absorb frame. Byte-shape fact; no Prop premises.

```lean
theorem row30_not_root_frame (s : State) (payload : Bytes) :
    Round96.inputRoot (RawTranscriptFrameBytes.absorb s 30 payload) = none
```

## `row30_existing_target` — `AspisRR97ParserAudit.lean:45`

Existing collision target3 reads the root at offset38 in the row30 folded-root frame. Byte-shape fact; no Prop premises or new target.

```lean
theorem row30_existing_target (s root : State) (rest : Bytes) :
    BinRawByteCollisionTargets.pred 3
      (RawTranscriptFrameBytes.absorb s 30
        (RawTranscriptFrameBytes.lengthBytes 256 ++ bytes root ++ rest)) = some root
```

## `folded_root_definition` — `AspisRR97ParserAudit.lean:62`

Definitional audit in current X20 imports: kind2 root is wire offset7751; row30 contains the offset7751 payload; row28 is the offset7495 payload. No Prop premises; no axioms.

```lean
theorem folded_root_definition (p : OraclePortCompactDraft.Parsed) :
    OraclePortBatchDraft.committedRoot p 2 =
      (SemanticRecordCodec.decodeState (OraclePortCompactDraft.slice p.wire 7751 32)).getD
        (fun _ => 0) ∧
    OraclePortCompactDraft.rowBytes p 30 =
      OraclePortCompactDraft.framed (OraclePortCompactDraft.slice p.wire 7751 256) ∧
    OraclePortCompactDraft.rowBytes p 28 =
      OraclePortCompactDraft.framed (OraclePortCompactDraft.slice p.wire 7495 32)
```

## `root_cut_attachment` — `AspisRR97RootCutAttachment.lean:21`

Every supplied accepted Candidate at every actual non-honest ROOT-BEARING game cut is selected off the same charged events. Gives actual paid experiment index, count, transported data, selector equality, all22 Available’, raw-choice legality and subset at BOTH cuts. Does not establish existence of such a root-bearing cut for every accepted candidate or attachment to a Q22 first-definition query/final slot.

```lean
theorem root_cut_attachment (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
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
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (VisitTrace.erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H G [] [], Round80.NonHonest f.origin →
      Round96.inputRoot f.address = some (committedRoot p kind,kind) →
      ∃ (i : Nat) (g : Round72.QueryCut) (s : Round96.Selection),
        (Round75.paid H T)[i]? = some g ∧ i ∈ Round75.family H T ∧
        (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        g.address = f.address ∧ g.beforeLog = f.beforeLog ∧
        g.beforeCalls.map Round57.invocationData = f.beforeCalls.map Round57.invocationData ∧
        Round96.selector (g.beforeCalls.map Round57.invocationData) g.address = some (s,kind) ∧
        (∀ pos : Fin 22, Round69.Available' g.beforeCalls g.beforeCalls.length s.2.1
          (index q kind pos.val)) ∧
        Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round96.rawChoice q ⊆ Round73.opened g (s.2.1,kind) ∧
        Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind)
```

## Root-cut theorem: every retained premise

`H`, `x0`, `iv`, `n,c,Q,Q_H,Q_S`, `sample`, `runs`, `code`, `nc,pc`, `adv`, `D`, `coins`, and the supplied `p,q,kind,k,v,f` are data. The statement fixes G, its whole experiment T, and the SAME observation z.

- `ChronologicalProviderFixed n c code`: retained named chronological-provider interface, not proved client conformance.
- `ConditionalTableLawFixed (Round47.simulator runs) n code`: retained named joint-law interface, not the obligation9 Q22 law.
- `Round95.HonestRunsClassified code z.2.2.2`: SAME old Round89 honest-code clauses and InstancePerCall on this run; no new honest-code clause.
- Universal total-first-read bound Q: unchanged collision-budget interface.
- `ReusedAccept`: the event antecedent being analyzed.
- Exclusions of MissingLabelSHA2, Collision, DuplicateHonestLeaf, Outside2 and Reuse: exactly the same semantic events on z. Outside2 and Reuse are the existing existential wrappers around OutsideAt2/ReuseAt at accepted authenticated opening witnesses.
- `hashCalls ≤ Q_H`, `samplerReads H T = Q_S`: unchanged Round75 accounting; Q_S is explicit honest sampler work.
- `Candidate D z p q kind k v`: the exact accepted reused candidate being analyzed, universally quantified.
- `f ∈ cuts H G [] []`, `NonHonest f.origin`: the actual supplied pre-verifier paid-cut domain of Round95, universally quantified.
- `inputRoot f.address = some (committedRoot p kind,kind)`: literal ROOT-BEARING branch domain, universally quantified. This is NOT derived from every producing chain and is NOT an honest-code assumption. It is the reason this theorem does not close obligation8.

The proof discharges prior publication by contradiction through Round95.unmatched_root_events and discharges selector success by Round96.matched_selection. Round96.indexed_selected_coverage then supplies all22 clauses for the selected instance. Exact after-transport and inventory congruence were proved separately; records across G/T are not identified.

No hypothesis is added to a top theorem purporting to prove the global result: no such global theorem is claimed. No event/model/library/emission/Rust change. Out of scope: obligations9–13; joins(2)/(3); the endpoint. Status: target not yet established.
