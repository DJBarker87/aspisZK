# RR-LEAN round 98 — complete statements and premise audit

All names below are in `AspisRR.Round98`. Exact source signatures, with all
binders and every Prop premise, are reproduced mechanically from committed
sources. File references are relative to `docs/research/future-version/lean/refine/`.
All results are authored operational-model mathematics or byte-shape helpers;
none is emitted-source refinement, source conformance, a probability law or an
endpoint. Client pin aee17fea8c4c1a015fe04de70cef1a283be2519e.

The top theorem `obligation8` has exactly the existing retained premises:

| Premise | Justification and scope |
|---|---|
| Round95.HonestRunsClassified code z.calls | The unchanged Round89 corrected honest-code clauses and the Round95 InstancePerCall clause; the brief's conditional operational-model boundary. Source conformance remains open. |
| ChronologicalProviderFixed n c code | Named chronological provider row; unchanged. |
| ConditionalTableLawFixed (Round47.simulator runs) n code | Named joint-law row; unchanged. |
| Universal total-first-read bound Q | Existing Coll accounting; all origins remain in the actual shared log. |
| ReusedAccept ... coins | The analyzed acceptance/new-statement/reused-root event, not an honest-run restriction. |
| not MissingLabelSHA2, Collision, DuplicateHonestLeaf, Outside2, Reuse | The same charged-event complement from rounds95–97. No new event/exclusion is introduced. |
| hashCalls <= Q_H and samplerReads = Q_S | Existing Round75 accounting. Q_S is charged sampler work; no Q_S=0 or adversary-only claim. |
| Candidate D z p q kind k v | EVERY actual accepted reused-root candidate, with the same parsed p, decoded q, kind<3, owning invocation index k and drawn root. This is the universally analyzed branch. |

H, x0, iv, n/c/Q/Q_H/Q_S, sample/runs/code, nc/pc, adv/D/coins and
p/q/kind/k/v are data. No new trust/contract/source/law hypothesis is added.
The previous successful-selection, root-bearing-cut, parser-agreement and
prior-publication antecedents are absent from this global statement. The
before/after quantifier change is from Round97's EVERY supplied literal
root-bearing game cut to an EXISTENTIALLY DERIVED actual FIRST Q22 definition
for EVERY SAME accepted Candidate. The failure events, candidate carrier and
raw-choice conclusion are unchanged. The final slot is explicitly classified.

The selector is a fixed three-coordinate function (kinds0,1,2) of query bytes,
strict prior log and completed-call DATA. Neither q, acceptance, current answer
nor a future suffix is a decoder/selector argument. Fixed kind coordinates
are not a supplied root or successful-selection premise. Obligation9 still
owes the conditional raw Q22 law and epsilonCoverage attachment for this exact
interface; this theorem claims no probability law or mass bound.

Each generic helper's explicit Prop binders below are local mathematical
interfaces, not added source contracts. Their discharge is exposed in the
consumer chain described in each module section. Definitions of every new
invariant and selector are included before theorem statements, so no
conclusion-carrying field can be hidden by a name.

## AspisRR98RootParser.lean

Corrected total literal parser. Kind0 is public initialization, kind1 row2, kind2 row30. Target adequacy uses the existing targets2/3. Byte/layout model mathematics, not Rust refinement.

Definition `inputRoot` — AspisRR98RootParser.lean:14

```lean
def inputRoot (a : Bytes) : Option (State × Nat) :=
  if a.take 38 = RawTranscriptFrameBytes.semanticDomain then
    (BinRawByteCollisionTargets.trailing a).map (fun root => (root,0))
  else if (a.drop 32).take 2 = [0,RawTranscriptFrameBytes.label 2] then
    (BinRawByteCollisionTargets.trailing a).map (fun root => (root,1))
  else if (a.drop 32).take 2 = [0,RawTranscriptFrameBytes.label 30] then
    (BinRawByteCollisionTargets.fixed 38 a).map (fun root => (root,2))
  else none
```

### `inputRoot_target` — AspisRR98RootParser.lean:23

```lean
theorem inputRoot_target (a : Bytes) (root : State) (kind : Nat)
    (parsed : inputRoot a = some (root,kind)) :
    ∃ target : Fin 5, BinRawByteCollisionTargets.pred target a = some root
```

### `initial_root` — AspisRR98RootParser.lean:47

```lean
theorem initial_root (x : Public) (root : State) :
    inputRoot (Fixed.semanticStartAddress x root) = some (root,0)
```

### `row2_root` — AspisRR98RootParser.lean:56

```lean
theorem row2_root (s root : State) (pre : Bytes) :
    inputRoot (RawTranscriptFrameBytes.absorb s 2 (pre ++ bytes root)) = some (root,1)
```

### `row30_root` — AspisRR98RootParser.lean:66

```lean
theorem row30_root (s root : State) (rest : Bytes) :
    inputRoot (RawTranscriptFrameBytes.absorb s 30
      (RawTranscriptFrameBytes.lengthBytes 256 ++ bytes root ++ rest)) = some (root,2)
```

### `row_target` — AspisRR98RootParser.lean:84

```lean
theorem row_target (s : State) (payload : Bytes) (root : State) (kind : Fin 2)
    (target : BinRawByteCollisionTargets.pred (if kind.val = 0 then 2 else 3)
      (RawTranscriptFrameBytes.absorb s (if kind.val = 0 then 2 else 30) payload) = some root) :
    inputRoot (RawTranscriptFrameBytes.absorb s (if kind.val = 0 then 2 else 30) payload) =
      some (root,kind.val+1)
```

## AspisRR98ChainDecoder.lean

Inverse producer selection and symbolic backward traversal. Only query bytes, a strict prior log and a fixed kind coordinate enter decodeRoot. Generic correctness explicitly takes consistency, output injectivity, recorded-prefix membership and frame parsing; these are local helper premises discharged at accepted_decoder.

Definition `producer` — AspisRR98ChainDecoder.lean:15

```lean
def producer (log : List (Bytes × State)) (s : State) : Option Bytes :=
  if h : ∃ a, (a,s) ∈ log then some (Classical.choose h) else none
```

Definition `predecessor` — AspisRR98ChainDecoder.lean:18

```lean
def predecessor (n : Nat) (a : Bytes) : Option State :=
  if n = 55 then BinRawByteCollisionTargets.trailing a else BinRawByteCollisionTargets.fixed 0 a
```

Definition `traceBack` — AspisRR98ChainDecoder.lean:21

```lean
def traceBack (log : List (Bytes × State)) : Nat → Nat → State → Option Bytes
  | 0,_,s => producer log s
  | fuel+1,n,s => do
      let a ← producer log s
      let t ← predecessor n a
      traceBack log fuel (n-1) t
```

Definition `rootPhase` — AspisRR98ChainDecoder.lean:28

```lean
def rootPhase (kind : Nat) : Nat := if kind = 0 then 0 else if kind = 1 then 5 else 62
```

Definition `decodeRoot` — AspisRR98ChainDecoder.lean:30

```lean
def decodeRoot (log : List (Bytes × State)) (a : Bytes) (kind : Nat) : Option State := do
  let s ← BinRawByteCollisionTargets.fixed 0 a
  let frame ← traceBack log (64-rootPhase kind) 64 s
  let (root,k) ← inputRoot frame
  if k = kind then some root else none
```

Definition `buildAddress` — AspisRR98ChainDecoder.lean:36

```lean
def buildAddress (H : Bytes → State) (x : Public) (c : State) (p : Nat → Bytes) : Nat → Bytes
  | 0 => Fixed.semanticStartAddress x c
  | n+1 => producingInput x c p (n+1) (buildState H x c p n)
```

### `buildAddress_state` — AspisRR98ChainDecoder.lean:40

```lean
theorem buildAddress_state (H : Bytes → State) (x : Public) (c : State)
    (p : Nat → Bytes) (n : Nat) : H (buildAddress H x c p n) = buildState H x c p n
```

### `buildAddress_mem` — AspisRR98ChainDecoder.lean:44

```lean
theorem buildAddress_mem (H : Bytes → State) (x : Public) (c : State)
    (p : Nat → Bytes) (n : Nat) :
    (buildAddress H x c p n,buildState H x c p n) ∈ buildLog H x c p n
```

### `recorded_previous` — AspisRR98ChainDecoder.lean:51

```lean
theorem recorded_previous (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes) (n : Nat)
    (recorded : BuildRecorded H log x c p (n+1)) : BuildRecorded H log x c p n
```

### `predecessor_producing` — AspisRR98ChainDecoder.lean:56

```lean
theorem predecessor_producing (x : Public) (c s : State) (p : Nat → Bytes)
    (n : Nat) (nonzero : n ≠ 0) :
    predecessor n (producingInput x c p n s) = some s
```

### `producer_exact` — AspisRR98ChainDecoder.lean:71

```lean
theorem producer_exact (log : List (Bytes × State)) (s : State) (a : Bytes)
    (read : (a,s) ∈ log)
    (unique : ∀ b, (b,s) ∈ log → b = a) : producer log s = some a
```

### `producer_build` — AspisRR98ChainDecoder.lean:77

```lean
theorem producer_build (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes) (n : Nat)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (injective : ∀ a b, (a,H a) ∈ log → (b,H b) ∈ log → H a = H b → a = b)
    (recorded : BuildRecorded H log x c p n) : producer log (buildState H x c p n) = some (buildAddress H x c p n)
```

### `traceBack_build` — AspisRR98ChainDecoder.lean:90

```lean
theorem traceBack_build (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (injective : ∀ a b, (a,H a) ∈ log → (b,H b) ∈ log → H a = H b → a = b)
    (fuel n : Nat) (bound : fuel ≤ n) (recorded : BuildRecorded H log x c p n) :
    traceBack log fuel n (buildState H x c p n) =
      some (buildAddress H x c p (n-fuel))
```

### `decodeRoot_build` — AspisRR98ChainDecoder.lean:112

```lean
theorem decodeRoot_build (H : Bytes → State) (log : List (Bytes × State))
    (x : Public) (c : State) (p : Nat → Bytes) (kind : Nat) (root : State)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (injective : ∀ a b, (a,H a) ∈ log → (b,H b) ∈ log → H a = H b → a = b)
    (recorded : BuildRecorded H log x c p 64) (phase : rootPhase kind ≤ 64)
    (parsed : inputRoot (buildAddress H x c p (rootPhase kind)) = some (root,kind)) :
    decodeRoot log (Fixed.challengeInput (buildState H x c p 64)) kind = some root
```

### `decodeRoot_pre_answer` — AspisRR98ChainDecoder.lean:131

```lean
theorem decodeRoot_pre_answer (log log' : List (Bytes × State)) (a a' : Bytes)
    (kind : Nat) (sameLog : log = log') (sameInput : a = a') :
    decodeRoot log a kind = decodeRoot log' a' kind
```

## AspisRR98PrefixChain.lean

Derives recorded-prefix membership from whole-log consistency, existing total-first-read budget and the existing collision exclusion, using parsed-target chronology. Generic data/containing-log helper premises are not new code contracts.

### `predecessor_target` — AspisRR98PrefixChain.lean:16

```lean
theorem predecessor_target (n : Nat) (a : Bytes) (s : State)
    (parsed : predecessor n a = some s) :
    ∃ j : Fin 5, BinRawByteCollisionTargets.pred j a = some s
```

### `pair_in_prefix` — AspisRR98PrefixChain.lean:24

```lean
theorem pair_in_prefix (H : Bytes → State) (log pre tail : List (Bytes × State))
    (b : Bytes) (v : State) (whole : log = pre ++ (b,v)::tail)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (a : Bytes) (read : Read log a) (earlier : firstIdx a log < pre.length) : (a,H a) ∈ pre
```

### `recorded_prefix` — AspisRR98PrefixChain.lean:39

```lean
theorem recorded_prefix (H : Bytes → State) (iv : State) (Q : Nat)
    (log pre tail : List (Bytes × State)) (b : Bytes) (v : State)
    (whole : log = pre ++ (b,v)::tail)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (x : Public) (c : State) (p : Nat → Bytes) (n : Nat)
    (recorded : BuildRecorded H log x c p n)
    (target : ∃ j : Fin 5, BinRawByteCollisionTargets.pred j b = some (buildState H x c p n)) :
    BuildRecorded H pre x c p n
```

### `prefix_injective` — AspisRR98PrefixChain.lean:91

```lean
theorem prefix_injective (H : Bytes → State) (iv : State) (Q : Nat)
    (log pre : List (Bytes × State)) (sub : ∀ av ∈ pre, av ∈ log)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q (log,())) :
    ∀ a b, (a,H a) ∈ pre → (b,H b) ∈ pre → H a = H b → a = b
```

## AspisRR98AcceptedFrames.lean

Derives parser agreement for the SAME accepted proof from targets40, actual initial/payload shapes and canonical source-frame equations. Accepted parser/query and message-shape premises are supplied by accepted_prefix/accepted_detailsSR33 at the consumer.

### `canonical_root_frame` — AspisRR98AcceptedFrames.lean:17

```lean
theorem canonical_root_frame (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (c : State) (word : LiteralTranscript.C1Word)
    (b : Nat → SelectedTranscriptParams.Message)
    (initial : (AspisR33.Run.input P H).proof 0 = .initial c word)
    (payload : ∀ r, 0 < r → r ≤ 31 →
      LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r))
    (kind : Fin 3) :
    buildAddress H (AspisR33.Run.input P H).statement c (fun r => (b r).val) (rootPhase kind.val) =
      AspisR33.Run.frames40 D P H kind
```

### `accepted_root_parser` — AspisRR98AcceptedFrames.lean:55

```lean
theorem accepted_root_parser (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (accepted : (AspisR33.Run.run40 D P H).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
      (AspisR33.Run.reached40 D P H) = some p)
    (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
    (c : State) (word : LiteralTranscript.C1Word) (b : Nat → SelectedTranscriptParams.Message)
    (initial : (AspisR33.Run.input P H).proof 0 = .initial c word)
    (payload : ∀ r, 0 < r → r ≤ 31 →
      LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r))
    (kind : Fin 3) :
    inputRoot (buildAddress H (AspisR33.Run.input P H).statement c
      (fun r => (b r).val) (rootPhase kind.val)) = some (committedRoot p kind.val,kind.val)
```

## AspisRR98AcceptedDecoder.lean

For an accepted run40, every occurrence of its first Q22 input decodes all three committed roots from the strict prior log. Acceptance, parseReachedS, actual queries, the total-first-read budget, collision exclusion and a literal prefix decomposition are explicit; no publication/selection premise.

### `accepted_decoder` — AspisRR98AcceptedDecoder.lean:16

```lean
theorem accepted_decoder (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (AspisR33.Run.run40 D P H).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144)
    (parsed : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
      (AspisR33.Run.reached40 D P H) = some p)
    (query : queries (AspisOneTx.take33 (AspisR33.Run.reached40 D P H)) = some q)
    (budget : firstReads emptyTable (AspisR33.Run.run40 D P H).1 ≤ Q)
    (noCollision : ¬ BinCombinedMerkleCollision.Coll iv Q ((AspisR33.Run.run40 D P H).1,()))
    (pre tail : List (Bytes × State)) (value : State)
    (cut : (AspisR33.Run.run40 D P H).1 = pre ++
      (actualQueryInput D H (AspisR33.Run.input P H) 0,value)::tail) :
    ∀ kind : Fin 3,
      decodeRoot pre (actualQueryInput D H (AspisR33.Run.input P H) 0) kind.val =
        some (committedRoot p kind.val) ∧
      ∃ frame answer, (frame,answer) ∈ pre ∧
        inputRoot frame = some (committedRoot p kind.val,kind.val)
```

## AspisRR98UnmatchedQuery.lean

Round95 route extended to an existing target frame STRICTLY BEFORE the current query. The earlier frame/read/target/order premise is an explicit local interface derived by candidate_first_decoder. Same Candidate and same Outside2/Reuse/DuplicateHonestLeaf/Collision events; no event change.

### `unmatched_before_query` — AspisRR98UnmatchedQuery.lean:25

```lean
theorem unmatched_before_query (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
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
      (∃ a : Bytes, Read z.1 a ∧
        (∃ target : Fin 5, BinRawByteCollisionTargets.pred target a = some (committedRoot p kind)) ∧
        firstIdx a z.1 < firstIdx f.address z.1) →
      (∀ w ∈ f.beforeCalls, committedRoot p kind ∉ (Round47.drawn w.publicInput w.history w.call).roots) →
      (∃ (id : CommitmentId) (t : Tree) (pos : Nat),
        Round56.Instance v id t (committedRoot p kind) ∧ pos < 22 ∧
        (Round80.OutsideAt2 z v id t (leaf p kind pos) ∨ Round56.ReuseAt z id (leaf p kind pos))) ∨
      Round67.DuplicateHonestLeaf z ∨ Round56.Collision iv Q z
```

## AspisRR98ReplayCuts.lean

Exact cut equality from full interpreter run equality. Covers beforeLog, beforeCalls and Invocation.after, not only acceptance/output. The equality premise is supplied by Round37 canonical replay.

### `cuts_run_eq` — AspisRR98ReplayCuts.lean:14

```lean
theorem cuts_run_eq (H K : Bytes → State) (T : Trace SRun O)
    (same : run H T = run K T) (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    Round72.cuts H T log calls = Round72.cuts K T log calls
```

## AspisRR98SimulatorReads.lean

Derives simulator-input containment in actual completed-call DATA. SimCovered is an internal interpreter invariant PROVED from the existing provider, not an honest-code/source premise. Generic seq/invoke helper premises describe actual evaluated continuations.

Definition `simInputs` — AspisRR98SimulatorReads.lean:14

```lean
def simInputs (H : Bytes → State) : Trace SRun O → List Bytes
  | .done _ => []
  | .ask origin a next => if origin = .simulator then a :: simInputs H (next (H a)) else simInputs H (next (H a))
  | .visit _ _ _ next => simInputs H next
```

Definition `dataCalls` — AspisRR98SimulatorReads.lean:19

```lean
abbrev dataCalls (H : Bytes → State) (T : Trace SRun O) :=
  (run H T).2.2.2.map Round57.invocationData
```

Definition `SimCovered` — AspisRR98SimulatorReads.lean:22

```lean
def SimCovered (H : Bytes → State) (T : Trace SRun O) : Prop :=
  ∀ a ∈ simInputs H T, ∃ x h call, (x,h,call) ∈ dataCalls H T ∧ a ∈ call.log.map Prod.fst
```

### `simInputs_seq` — AspisRR98SimulatorReads.lean:25

```lean
theorem simInputs_seq (H : Bytes → State) (T : Trace SRun O) (k : O → Trace SRun R) :
    simInputs H (seq T k) = simInputs H T ++ simInputs H (k (run H T).2.1)
```

### `dataCalls_seq` — AspisRR98SimulatorReads.lean:32

```lean
theorem dataCalls_seq (H : Bytes → State) (T : Trace SRun O) (k : O → Trace SRun R) :
    dataCalls H (seq T k) = dataCalls H T ++ dataCalls H (k (run H T).2.1)
```

### `simCovered_seq` — AspisRR98SimulatorReads.lean:41

```lean
theorem simCovered_seq (H : Bytes → State) (T : Trace SRun O) (k : O → Trace SRun R)
    (first : SimCovered H T) (last : SimCovered H (k (run H T).2.1)) : SimCovered H (seq T k)
```

### `simInputs_lift` — AspisRR98SimulatorReads.lean:52

```lean
theorem simInputs_lift (H : Bytes → State) (origin : VisitTrace.Origin) (P : Program Bytes State O) :
    simInputs H (VisitTrace.lift (Tape := SRun) origin P) =
      if origin = .simulator then (eval H P).1.map Prod.fst else []
```

### `simCovered_other_lift` — AspisRR98SimulatorReads.lean:63

```lean
theorem simCovered_other_lift (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (different : origin ≠ .simulator) :
    SimCovered H (VisitTrace.lift (Tape := SRun) origin P)
```

### `simCovered_invoke` — AspisRR98SimulatorReads.lean:70

```lean
theorem simCovered_invoke (H : Bytes → State) (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code) (seed : Fin n) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table → SimCovered H (k reply hh)) :
    SimCovered H (VisitTrace.invoke (code seed) x h k)
```

### `simCovered_game` — AspisRR98SimulatorReads.lean:96

```lean
theorem simCovered_game (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code) (nc pc : Nat → Fin n) (adv : Adversary)
    (j : Nat) (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    SimCovered H (VisitTrace.game sample code nc pc adv j xs hs q h)
```

## AspisRR98CutOrigins.lean

Proves game has no verifier asks, simulator-cut membership in simInputs, and exact verifier suffix prior calls. NoVerifier is a recursively derived invariant, never a new protocol/source premise.

Definition `NoVerifier` — AspisRR98CutOrigins.lean:14

```lean
def NoVerifier (H : Bytes → State) : Trace SRun O → Prop
  | .done _ => True
  | .ask origin a next => origin ≠ .verifier ∧ NoVerifier H (next (H a))
  | .visit _ _ _ next => NoVerifier H next
```

### `noVerifier_seq` — AspisRR98CutOrigins.lean:19

```lean
theorem noVerifier_seq (H : Bytes → State) (T : Trace SRun O) (k : O → Trace SRun R)
    (first : NoVerifier H T) (last : NoVerifier H (k (run H T).2.1)) : NoVerifier H (seq T k)
```

### `noVerifier_lift` — AspisRR98CutOrigins.lean:26

```lean
theorem noVerifier_lift (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (different : origin ≠ .verifier) : NoVerifier H (VisitTrace.lift origin P)
```

### `noVerifier_game` — AspisRR98CutOrigins.lean:32

```lean
theorem noVerifier_game {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat) (xs hs : List Public) (q : Nat) (h : History) :
    NoVerifier H (VisitTrace.game sample code nc pc adv j xs hs q h)
```

### `cut_noVerifier` — AspisRR98CutOrigins.lean:54

```lean
theorem cut_noVerifier (H : Bytes → State) (T : Trace SRun O) (good : NoVerifier H T)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) (f : Round72.QueryCut)
    (cut : f ∈ Round72.cuts H T log calls) : f.origin ≠ .verifier
```

### `cut_simInput` — AspisRR98CutOrigins.lean:65

```lean
theorem cut_simInput (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) (f : Round72.QueryCut)
    (cut : f ∈ Round72.cuts H T log calls) (sim : f.origin = .simulator) : f.address ∈ simInputs H T
```

### `verifier_cut_calls` — AspisRR98CutOrigins.lean:79

```lean
theorem verifier_cut_calls (H : Bytes → State) (P : Program Bytes State O) (k : O → R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) (f : Round72.QueryCut)
    (cut : f ∈ Round72.cuts H (seq (VisitTrace.lift .verifier P) (fun o => .done (k o))) log calls) :
    f.origin = .verifier ∧ f.beforeCalls = calls
```

## AspisRR98CandidateDecoder.lean

Same-candidate first-definition attachment in actual H cut list, using the canonical replay oracle for the candidate queries. Derives root decoding and an earlier existing-target frame; no root-frame/selection antecedent.

### `query_squeeze_read` — AspisRR98CandidateDecoder.lean:13

```lean
theorem query_squeeze_read (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase (pf 31) = .payload b) (d : Nat) (hd : d < 8) :
    let a := Fixed.challengeInput (queryState D H x pf b d)
    (a,H a) ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf 31).toProgram).1
```

### `candidate_first_decoder` — AspisRR98CandidateDecoder.lean:41

```lean
theorem candidate_first_decoder (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    let J := Round56.oracle z
    (eval H (erase T)).2.2 = true →
    Round56.Candidate D z p q kind k v →
    firstReads emptyTable z.1 ≤ Q → ¬ Round56.Collision iv Q z →
    ∃ (i : Nat) (f : Round72.QueryCut), (Round72.cuts H T [] [])[i]? = some f ∧
      f.address = actualQueryInput D J z.2.1.1.forgery 0 ∧
      f.beforeLog.length = i ∧
      (∀ j, j < i → ∀ value, z.1[j]? ≠ some (f.address,value)) ∧
      decodeRoot f.beforeLog f.address kind = some (committedRoot p kind) ∧
      ∃ frame, Read z.1 frame ∧
        inputRoot frame = some (committedRoot p kind,kind) ∧
        firstIdx frame z.1 < firstIdx f.address z.1
```

## AspisRR98SelectedOwner.lean

Derives owner choice from a publication branch using Round95 witness composition; no literal parser agreement needed. chainSelector_pre_answer fixes its exact data dependencies. published_owner retains publication only as a local branch, discharged in obligation8.

Definition `chainSelector` — AspisRR98SelectedOwner.lean:16

```lean
def chainSelector (past : Past) (log : List (Bytes × State)) (a : Bytes) (kind : Nat) : Option Selection := do
  let root ← decodeRoot log a kind
  selectOwner past root
```

### `published_owner` — AspisRR98SelectedOwner.lean:20

```lean
theorem published_owner (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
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
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round56.Collision iv Q z →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H T [] [],
      (∃ w ∈ f.beforeCalls, committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots) →
      ∃ s, selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
        OwnerAt (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) s
```

### `verifier_tail_calls` — AspisRR98SelectedOwner.lean:62

```lean
theorem verifier_tail_calls {O R : Type} (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → R) :
    (run H (seq (VisitTrace.lift (Tape := SRun) origin P) (fun o => .done (k o)))).2.2.2 = []
```

### `chainSelector_pre_answer` — AspisRR98SelectedOwner.lean:71

```lean
theorem chainSelector_pre_answer (f g : Round72.QueryCut) (kind : Nat)
    (input : f.address = g.address) (log : f.beforeLog = g.beforeLog)
    (past : f.beforeCalls.map Round57.invocationData = g.beforeCalls.map Round57.invocationData) :
    chainSelector (f.beforeCalls.map Round57.invocationData) f.beforeLog f.address kind =
      chainSelector (g.beforeCalls.map Round57.invocationData) g.beforeLog g.address kind
```

## AspisRR98SimulatorExclusion.lean

At an accepted new-statement Q22 input, a simulator origin contradicts the corrected Round86 producing-chain binding or the existing collision exclusion. All simulator containment is derived, not assumed.

### `simulator_exclusion` — AspisRR98SimulatorExclusion.lean:14

```lean
theorem simulator_exclusion (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (honest : Round86.HonestCodeWellFormed4' code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round56.Collision iv Q z →
    ∀ f ∈ Round72.cuts H T [] [],
      f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery 0 →
      f.origin ≠ .simulator
```

## AspisRR98Obligation8.lean

EVERY reused accepted Candidate gets its actual first-Q22-definition cut, a paid index OR the extra final-submission index, count Q_H+Q_S+1, pre-answer decoder and owner selection, all22 prior Available′ clauses, rawChoice legality and exact prior opened subset. No successful selection/root-bearing-cut/publication/coverage antecedent. Conditional authored operational-model theorem, not Rust/source refinement or a probability theorem.

### `obligation8` — AspisRR98Obligation8.lean:21

```lean
theorem obligation8 (H : Bytes → State) (x0 : Public) (iv : State)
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
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      ∃ (i j : Nat) (f : Round72.QueryCut) (s : Round96.Selection),
        (Round72.cuts H T [] [])[j]? = some f ∧
        f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery 0 ∧
        f.beforeLog.length = j ∧
        (∀ b, b < j → ∀ value, z.1[b]? ≠ some (f.address,value)) ∧
        decodeRoot f.beforeLog f.address kind = some (committedRoot p kind) ∧
        i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
        ((Round75.paid H T)[i]? = some f ∨
          (i = (Round75.paid H T).length ∧ f.origin = .verifier ∧ f.beforeCalls = z.2.2.2)) ∧
        chainSelector (f.beforeCalls.map Round57.invocationData) f.beforeLog f.address kind = some s ∧
        (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
          (index q kind pos.val)) ∧
        Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind)
```
