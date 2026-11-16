# Round 20 full statement audit

All statements below are mathematical/model helper theorems. None is a
source-to-model refinement, a complete honest-run proof, or an acceptance
witness. Context: `set_option autoImplicit false`. `row31` declarations have
implicit type parameters `{M Cv : Type} {L : Nat}`. The namespace/type opens
and transparent definitions are retained in the linked sources; this audit
also includes those definition blocks below.

No statement assumes acceptance, Checks, a semantic endpoint, collision
freedom, runtime behavior, or an honest run. The generic induction invariants
in the scanner helpers are proved from the empty accumulator at their top
consumers. The only top helper preconditions are `hx : n ≤ xs.length` (actual
eight-pair sampler discharges it) and `hD : 5 ≤ p.D` (the existing generic
unified sampler framing precondition; fixed selected Params discharges it).
`p`, `H`, `P`, `m`, indices, bytes, states, `v` and `eK` are quantified data,
not behavioral contracts. `LowWide` means exactly a field value with upper
coordinate zero; this is the row-14 codec's source carrier, and no equation
about a spend or mask-sum validity is in that carrier. No external axiom or
library contract appears in any final axiom set.

The zero-block proof recurses on word-list/block-list lengths, retaining the
singleton accumulator. It does not evaluate a concrete 64-step execution or
unfold the full verifier. The few `decide` calls concern small fixed natural
bounds, framing schedule tests and singleton length inequalities only.

## AspisAcceptedQueryBlocks

[Full source](../lean/refine/AspisAcceptedQueryBlocks.lean).

[AspisAcceptedQueryBlocks.lean:26](../lean/refine/AspisAcceptedQueryBlocks.lean:26)

```lean
theorem scanOut_finish (n : Nat) (q : ScanState) (bs xs : List State) (s : State)
    (hx : n ≤ xs.length) :
    (Q22.scanOut n q bs xs s).1 = finish (collect n q bs)
```

[AspisAcceptedQueryBlocks.lean:45](../lean/refine/AspisAcceptedQueryBlocks.lean:45)

```lean
theorem scan_nodup (q : ScanState) (ws : List Nat) (hq : q.accepted.Nodup) :
    (scan q ws).1.accepted.Nodup
```

[AspisAcceptedQueryBlocks.lean:59](../lean/refine/AspisAcceptedQueryBlocks.lean:59)

```lean
theorem collect_nodup (n : Nat) (q : ScanState) (bs : List State)
    (hq : q.accepted.Nodup) : (collect n q bs).accepted.Nodup
```

[AspisAcceptedQueryBlocks.lean:74](../lean/refine/AspisAcceptedQueryBlocks.lean:74)

```lean
theorem scan_bounded (q : ScanState) (ws : List Nat) (B : Nat)
    (hq : ∀ x ∈ q.accepted, x < B) (hw : ∀ x ∈ ws, x < B) :
    ∀ x ∈ (scan q ws).1.accepted, x < B
```

[AspisAcceptedQueryBlocks.lean:94](../lean/refine/AspisAcceptedQueryBlocks.lean:94)

```lean
theorem collect_bounded (n : Nat) (q : ScanState) (bs : List State)
    (hq : ∀ x ∈ q.accepted, x < 262144) :
    ∀ x ∈ (collect n q bs).accepted, x < 262144
```

[AspisAcceptedQueryBlocks.lean:113](../lean/refine/AspisAcceptedQueryBlocks.lean:113)

```lean
theorem blocks_success_iff (bs xs : List State) (s : State) (hx : 8 ≤ xs.length) :
    (∃ is, (Q22.scanOut 8 Q22.q0 bs xs s).1 = .ok is ∧
      is.length = 22 ∧ is.Nodup ∧ (∀ x ∈ is, x < 262144)) ↔ GoodBlocks bs
```

[AspisAcceptedQueryBlocks.lean:125](../lean/refine/AspisAcceptedQueryBlocks.lean:125)

```lean
theorem scan_repeat_zero (draws n : Nat) :
    (scan ⟨[0], draws⟩ (List.replicate n 0)).1.accepted = [0]
```

[AspisAcceptedQueryBlocks.lean:135](../lean/refine/AspisAcceptedQueryBlocks.lean:135)

```lean
theorem zero_words : words 18 (fun _ => 0) = List.replicate 8 0
```

[AspisAcceptedQueryBlocks.lean:143](../lean/refine/AspisAcceptedQueryBlocks.lean:143)

```lean
theorem collect_singleton_zero (n draws : Nat) (bs : List State)
    (hb : ∀ b ∈ bs, b = fun _ => 0) :
    (collect n ⟨[0],draws⟩ bs).accepted = [0]
```

[AspisAcceptedQueryBlocks.lean:168](../lean/refine/AspisAcceptedQueryBlocks.lean:168)

```lean
theorem collect_zero_start (n : Nat) (bs : List State) (hb : ∀ b ∈ bs, b = fun _ => 0) :
    (collect (n+1) Q22.q0 ((fun _ => 0)::bs)).accepted = [0]
```

[AspisAcceptedQueryBlocks.lean:185](../lean/refine/AspisAcceptedQueryBlocks.lean:185)

```lean
theorem zero_blocks_error (xs : List State) (s : State) (hx : 8 ≤ xs.length) :
    (Q22.scanOut 8 Q22.q0 (List.replicate 8 (fun _ => 0)) xs s).1 = .error 1
```

[AspisAcceptedQueryBlocks.lean:193](../lean/refine/AspisAcceptedQueryBlocks.lean:193)

```lean
theorem zero_blocks_not_good : ¬ GoodBlocks (List.replicate 8 (fun _ => 0))
```

Transparent definition/context blocks (proof bodies omitted above):

```lean
namespace AspisRefine.AcceptedQuery
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.SamplerWords AspisV8R19.Q22WordScan
open R0C.V3

def collect : Nat → ScanState → List State → ScanState
  | 0, q, _ => q
  | _+1, q, [] => q
  | n+1, q, b::bs =>
      if q.draws < 64 then
        let r := scan q (words 18 b)
        if r.2 then r.1 else collect n r.1 bs
      else q

def GoodBlocks (bs : List State) : Prop :=
  (collect 8 Q22.q0 bs).accepted.length = 22

```

## AspisAcceptedQueryRow31

[Full source](../lean/refine/AspisAcceptedQueryRow31.lean).

[AspisAcceptedQueryRow31.lean:20](../lean/refine/AspisAcceptedQueryRow31.lean:20)

```lean
theorem row31_success_iff (p : Params M Cv L) (hD : 5 ≤ p.D)
    (H : Addr L → State) (P : UnifiedSampler.Prefix M Cv L) (m : M) :
    (∃ is s, (eval H (UnifiedSampler.samp p hD 31 P (.payload m)).toProgram).2 =
      (.queries (.ok is), s) ∧ is.length = 22 ∧ is.Nodup ∧
      (∀ x ∈ is, x < 262144)) ↔ GoodBlocks (rowBlocks p H P m)
```

[AspisAcceptedQueryRow31.lean:40](../lean/refine/AspisAcceptedQueryRow31.lean:40)

```lean
theorem row31_zero_error (p : Params M Cv L) (hD : 5 ≤ p.D)
    (P : UnifiedSampler.Prefix M Cv L) (m : M) :
    (eval (fun _ => (fun _ => 0 : State))
      (UnifiedSampler.samp p hD 31 P (.payload m)).toProgram).2.1 = .queries (.error 1)
```

Transparent definition/context blocks (proof bodies omitted above):

```lean
namespace AspisRefine.AcceptedQuery
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.TranscriptView
open R0C.V3
variable {M Cv : Type} {L : Nat}

def rowBlocks (p : Params M Cv L) (H : Addr L → State)
    (P : UnifiedSampler.Prefix M Cv L) (m : M) : List State :=
  QueryStateList.blocks p H
    (QuerySampler.state p H (H (UnifiedSampler.absorb p 31 P m))) 8

```

## AspisHonestMaskReader

[Full source](../lean/refine/AspisHonestMaskReader.lean).

[AspisHonestMaskReader.lean:25](../lean/refine/AspisHonestMaskReader.lean:25)

```lean
theorem mask_parse (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (v : LowWide) :
    LiteralSemanticPrefix.parseMessage eK 14 (maskMessage v) = some (.maskSum v.val)
```

[AspisHonestMaskReader.lean:38](../lean/refine/AspisHonestMaskReader.lean:38)

```lean
theorem mask_read_cons
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (v : LowWide) (c : AspisWideTower.WideExact) (s : State)
    (rest : List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
    LiteralSemanticPrefix.read eK 14 ((maskMessage v, (.ordinary c, s)) :: rest) =
      (LiteralSemanticPrefix.read eK 15 rest).map (fun out => (.maskSum v.val, c) :: out)
```

[AspisHonestMaskReader.lean:51](../lean/refine/AspisHonestMaskReader.lean:51)

```lean
theorem mask_read (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (v : LowWide) (c : AspisWideTower.WideExact) (s : State) :
    LiteralSemanticPrefix.read eK 14 [(maskMessage v, (.ordinary c, s))] =
      some [(.maskSum v.val, c)]
```

Transparent definition/context blocks (proof bodies omitted above):

```lean
namespace AspisRefine.HonestReader
open AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open SemanticCoefficientCodec

def maskPayload (v : LowWide) : SemanticRecordCodec.RowPayload 14 :=
  ⟨.maskSum v, rfl⟩

def maskBytes (v : LowWide) : SelectedTranscriptParams.Message :=
  ⟨SemanticRecordCodec.encode (maskPayload v), by
    change (RecordFrameCodec.frame 3 (encodeLow v)).length ≤ SelectedTranscriptParams.D
    rw [RecordFrameCodec.frame_length, encodeLow_length]
    decide⟩

def maskMessage (v : LowWide) : LiteralTranscript.Message := .payload (maskBytes v)

```

