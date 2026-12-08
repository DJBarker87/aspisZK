import RSupQClassBase

/-!
# RSupQClassGrammar — Exact Syntactic Byte Classification for Post-Processing Oracle Queries

Family-free (imports ONLY `RSupQClassBase` and below). Does NOT import any soundness-lane
module; restates `nodeAddress`, `saltedLeafAddress`, `challengeInput`, `advanceInput`,
`openingAbsorbAddress`, `absorb`, and `reseed` literally so every equality to
`AspisRR.Fixed.*` / `AspisR1.RawTranscriptFrameBytes.*` holds by `rfl`.

## Key Soundness Finding on `one_tx` Duplex Labels
`one_tx::final_sumcheck_rounds` (`one_tx.rs:3216,3236`) and `one_tx::final_sumcheck_checks` /
`final_rounds` (`one_tx.rs:627,658`) do **NOT** use label bytes outside `160..199`:
they call `Transcript::resume(hash, p.state)` (zero start frame) and then `Transcript::scalar_k`
with `ROW_CLAIMS = 33` (label byte `0xa0 + 33 = 193`) and `ROW_ROUND + b = 34..39`
(label bytes `194..199`). Thus every `one_tx` final-sumcheck duplex absorb has label byte in
`193..199` — **INSIDE `160..199`**, strictly above the 33-row core range `160..192`.
Moreover, both the 32-byte state prefix and the 64-byte absorbed payload of rows `33..39`
depend on earlier oracle answers (the squeezed challenges of rows `0..32`, and in `pack`
the squeezed final-sumcheck challenges `lambda` at row 33 and `r_0..r_{b-1}` at rows `34..34+b-1`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Fix32Core

open Aeneas Aeneas.Std Result ProverAspis Classical
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.R2L PTOP.R2L.Asm

/-! ## 1. Literal Byte-Form Constructors (`rfl`-Equal to Soundness-Lane Grammar) -/

/-- Binary Merkle parent node input (`multiproof.rs:21-24,413,420,422`):
`0x12 || left32 || 0xFF || right32` (66 bytes).
Literally identical to `AspisRR.Fixed.nodeAddress` by `rfl`. -/
def qNodeAddress (left right : State) : Bytes :=
  [0x12] ++ bytes left ++ [0xFF] ++ bytes right

/-- Salted private Merkle leaf input (`state_only_private_merkle.rs:10,46`):
`0x10 || tag || payload || salt32`.
Literally identical to `AspisRR.Fixed.saltedLeafAddress` and
`AspisR1.BinMerkle32Leaf.leafInput tag payload (bytes salt)` by `rfl`. -/
def qSaltedLeafAddress (tag : QByte) (payload : Bytes) (salt : State) : Bytes :=
  0x10 :: tag :: (payload ++ bytes salt)

/-- Duplex row label byte `0xa0 + row = 160 + row` (`r1_wire.rs:335`, `transcript.rs:20`).
Literally identical to `AspisR1.RawTranscriptFrameBytes.label` by `rfl`. -/
def qRowLabel (row : Nat) : QByte :=
  ⟨(160 + row) % 256, Nat.mod_lt _ (by decide)⟩

/-- Frozen-pin (`141b8f6681f`) semantic transcript domain separator (`r1_wire.rs:12`):
ASCII `b"UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2"` (42 bytes). -/
def qSemanticDomainV2 : Bytes :=
  [85, 78, 80, 82, 79, 86, 69, 68, 58, 82, 49, 58, 80, 82, 73,
   86, 65, 84, 69, 45, 83, 65, 76, 84, 69, 68, 58, 83, 69, 77,
   65, 78, 84, 73, 67, 58, 70, 69, 69, 58, 86, 50]

/-- Opening transcript domain separator (`transcript.rs:11`):
ASCII `b"UNPROVED:R1:PRIVATE-SALTED:P3"` (29 bytes).
Literally identical to `AspisR1.RawTranscriptFrameBytes.openingDomain` by `rfl`. -/
def qOpeningDomainP3 : Bytes :=
  [85, 78, 80, 82, 79, 86, 69, 68, 58, 82, 49, 58, 80, 82, 73,
   86, 65, 84, 69, 45, 83, 65, 76, 84, 69, 68, 58, 80, 51]

/-- Semantic transcript initial hash (`r1_wire.rs:314`):
`qSemanticDomainV2 || [0x00] || le32(pubBytes.len) || pubBytes || c1Root32`. -/
def qSemanticInitAddress (pubBytes : Bytes) (c1Root : State) : Bytes :=
  (qSemanticDomainV2 ++ [0] ++ qLengthBytes pubBytes.length ++ pubBytes) ++ bytes c1Root

/-- Opening transcript reseed hash (`transcript.rs:12`):
`qOpeningDomainP3 || [variantTag] || semState32`.
Literally identical to `AspisR1.RawTranscriptFrameBytes.reseed` by `rfl`. -/
def qOpeningReseedAddress (variantTag : QByte) (semState : State) : Bytes :=
  qOpeningDomainP3 ++ [variantTag] ++ bytes semState

/-- Semantic duplex absorb (`r1_wire.rs:335`):
`state32 || [0x00, 160 + row] || framed`.
Literally identical to `AspisR1.RawTranscriptFrameBytes.absorb` by `rfl`. -/
def qSemanticAbsorbAddress (state : State) (row : Nat) (framed : Bytes) : Bytes :=
  bytes state ++ [0, qRowLabel row] ++ framed

/-- Opening / final-sumcheck duplex absorb (`transcript.rs:20`):
`state32 || [0x00, 160 + row] || le32(payload.len) || payload`.
Literally identical to `AspisRR.Fixed.openingAbsorbAddress` by `rfl`. -/
def qOpeningAbsorbAddress (state : State) (row : Nat) (payload : Bytes) : Bytes :=
  bytes state ++ [0, qRowLabel row] ++ (qLengthBytes payload.length ++ payload)

/-- Duplex challenge squeeze (`r1_wire.rs:336`, `transcript.rs:24,43..57`):
`state32 || [0x01]` (33 bytes).
Literally identical to `AspisRR.Fixed.challengeInput` by `rfl`. -/
def qChallengeInput (state : State) : Bytes :=
  bytes state ++ [1]

/-- Duplex state advance (`r1_wire.rs:337`, `transcript.rs:25,44..58`):
`state32 || [0x02]` (33 bytes).
Literally identical to `AspisRR.Fixed.advanceInput` by `rfl`. -/
def qAdvanceInput (state : State) : Bytes :=
  bytes state ++ [2]

/-! ## 2. Pure `(pub, w)` Core-Transcript Query Extractors -/

/-- Exact serialized public bytes produced by `pub.public_bytes()` (pure function of `pub`). -/
def corePublicBytes
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) : Option Bytes :=
  match (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub).match with
  | .ok (.Ok vec) => some ((alloc.vec.Vec.deref vec).val.map Asm.sourceByte)
  | _ => none

/-- Pure `(pub, w)`-determined core transcript query at index `i`.
At `i = 0`, returns the semantic transcript start hash `qSemanticInitAddress pubBytes c1Root`
obtained by running the exact pure prefix expansion + `Prefix.parse` on `w` and `pub.public_bytes()` on `pub`.
(Every subsequent transcript query `i ≥ 1` embeds an earlier oracle answer `H(q_prev)` as its
32-byte state prefix and is therefore classified under the explicit answer-dependent constructors.) -/
def coreTranscriptQuery
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8) (i : Nat) : Option Bytes :=
  match i with
  | 0 =>
    let r : Result (Option Bytes) := do
      let logSem ← compact.LOGICAL_SEMANTIC
      let logY1 ← compact.LOGICAL_Y1
      let total ← lift (Std.Usize.wrapping_add logSem logY1)
      let filledRes ← aspis_core.r0.heap.filled core.marker.CopyU8 total 0#u8
      match filledRes with
      | .Err _ => ok none
      | .Ok vec =>
        let (s, _) ← lift (alloc.vec.Vec.deref_mut vec)
        let ((semantic, _), _) ← core.slice.Slice.split_at_mut s logSem
        let offY1 ← compact.OFF_Y1
        let semSlice ←
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) w
            { start := compact.OFF_SEMANTIC, «end» := offY1 }
        let (expRes, semOut) ← compact.expand_semantic semSlice semantic
        match expRes with
        | .Err _ => ok none
        | .Ok () =>
          let prefRes ← r1_wire.Prefix.parse semOut
          match prefRes with
          | .Err _ => ok none
          | .Ok pref =>
            match corePublicBytes pub with
            | none => ok none
            | some pubBytes => ok (some (qSemanticInitAddress pubBytes (toState pref.c1_root)))
    match r.match with
    | .ok opt => opt
    | _ => none
  | _ => none

/-! ## 3. Earlier-Answer Dependence Provenance & `PostQueryClass` -/

/-- Explicit provenance of which earlier oracle answer(s) feed an answer-dependent query. -/
inductive AnswerDepOrigin : Type
  /-- Semantic absorb row `row ∈ 0..26`: 32-byte `state` is `H(sem_init)` (if `row = 0`)
  or `H(advance_{row-1})` (if `1 ≤ row ≤ 26`). Payload `framed` is pure from `w`. -/
  | prevSemanticInitOrAdvance (row : Nat)
  /-- Opening reseed (`Transcript::new`): 32-byte `semState` is `H(advance_26)`. -/
  | prevRow26Advance
  /-- Opening absorb row `row ∈ 27..32`: 32-byte `state` is `H(reseed)` (if `row = 27`),
  `H(advance_{row-1})` (if `28 ≤ row ≤ 31`), or the selected `H(advance_{31,k})` (if `row = 32`).
  Payload is pure from `w`. -/
  | prevReseedOrOpeningAdvance (row : Nat)
  /-- `one_tx` final-sumcheck row 33 (`ROW_CLAIMS = 33`, label `193`):
  32-byte `state` is `H(advance_32)` (`p.state`), AND the 64-byte payload `claims_bytes(claim, rhs2)`
  is computed from earlier squeezed challenges `(alpha, gamma, kappa, rho, queries)` of rows `0..32`. -/
  | prevCoreStateAndChallenges
  /-- `one_tx` final-sumcheck round `b ∈ 0..5` (`ROW_ROUND + b = 34 + b`, labels `194..199`):
  32-byte `state` is `H(advance_{33+b})`, AND the 64-byte payload `(s0_b || c2_b)` is computed in
  `one_tx::pack` from earlier squeezed challenges `lambda` (row 33) and `r_0..r_{b-1}`
  (rows `34..34+b-1`) (and re-read from the packed proof's certificate in `verify_unobserved`). -/
  | prevFinalRoundStateAndChallenges (b : Nat)
  /-- Duplex squeeze (`state || [0x01]`) or advance (`state || [0x02]`):
  32-byte `state` is `H(absorb)` of the immediately preceding absorb query (or in
  `Transcript::queries`, `H(advance_{31,k-1})` of the preceding advance query). -/
  | prevAbsorbOrQueryAdvance
deriving DecidableEq

/-- Complete syntactic classification of every oracle query input `x : Bytes` asked by
`one_tx::pack`, `one_tx::verify_unobserved`, and `WrapD` post-processing (`clientQuickPostFinish`).
Contains NO catch-all `other` constructor: every query in `PostQueryClass` has a proved exact
byte layout and provenance; class `O` ("anything else") is `isClassO pub w x := ¬ PostQueryClass pub w x`. -/
inductive PostQueryClass
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8) : Bytes → Prop
  /-- **(N) Binary Merkle parent node** (`multiproof.rs:413,420,422`):
  `[0x12] ++ bytes l ++ [0xFF] ++ bytes r` (66 bytes; `rfl`-equal to `AspisRR.Fixed.nodeAddress`). -/
  | node (l r : State) :
      PostQueryClass pub w (qNodeAddress l r)
  /-- **(L) Salted private Merkle leaf** (`state_only_private_merkle.rs:46` via `candidate.rs:192-206`):
  `0x10 :: tag :: (payload ++ bytes salt)` (`rfl`-equal to `AspisRR.Fixed.saltedLeafAddress`),
  with tree tag/length `(0x71, 480)` [C1], `(0xf1, 128)` [C2], or `(0x72, 128)` [folded]. -/
  | saltedLeaf (tag : QByte) (payload : Bytes) (salt : State)
      (htag : (tag = ⟨0x71, by decide⟩ ∧ payload.length = 480) ∨
              (tag = ⟨0xf1, by decide⟩ ∧ payload.length = 128) ∨
              (tag = ⟨0x72, by decide⟩ ∧ payload.length = 128)) :
      PostQueryClass pub w (qSaltedLeafAddress tag payload salt)
  /-- **(D, answer-dependent) `one_tx` final-sumcheck duplex absorb frame**
  (`one_tx.rs:627,658,3216,3236` via `transcript.rs:20`):
  `bytes st ++ [0x00, qRowLabel row] ++ [64, 0, 0, 0] ++ payload` (102 bytes).
  Explicit label byte `qRowLabel row = 160 + row ∈ 193..199` (**INSIDE `160..199`**!). -/
  | oneTxDuplexAbsorb (st : State) (row : Nat) (hrow : 33 ≤ row ∧ row ≤ 39)
      (payload : Bytes) (hlen : payload.length = 64)
      (dep : AnswerDepOrigin)
      (hdep : (row = 33 ∧ dep = .prevCoreStateAndChallenges) ∨
              (34 ≤ row ∧ dep = .prevFinalRoundStateAndChallenges (row - 34))) :
      PostQueryClass pub w (qOpeningAbsorbAddress st row payload)
  /-- **(T, pure `(pub, w)`) Core semantic transcript start hash** (`r1_wire.rs:314`):
  `qSemanticDomainV2 ++ [0x00] ++ qLengthBytes pubBytes.length ++ pubBytes ++ bytes c1Root`,
  with `pubBytes` equal to `pub.public_bytes()` (zero oracle-answer dependence). -/
  | coreTranscriptInit (pubBytes : Bytes) (c1Root : State)
      (hpub : corePublicBytes pub = some pubBytes) :
      PostQueryClass pub w (qSemanticInitAddress pubBytes c1Root)
  /-- **(T, answer-dependent state prefix) Core semantic transcript absorb** (`r1_wire.rs:335`):
  `bytes st ++ [0x00, qRowLabel row] ++ framed` with `row ≤ 26` (label bytes `160..186`).
  Depends on earlier oracle answer via `AnswerDepOrigin.prevSemanticInitOrAdvance row`. -/
  | coreSemanticAbsorb (st : State) (row : Nat) (hrow : row ≤ 26) (framed : Bytes)
      (dep : AnswerDepOrigin) (hdep : dep = .prevSemanticInitOrAdvance row) :
      PostQueryClass pub w (qSemanticAbsorbAddress st row framed)
  /-- **(T, answer-dependent state prefix) Core opening transcript reseed** (`transcript.rs:12`):
  `qOpeningDomainP3 ++ [variantTag] ++ bytes semState` with `variantTag ∈ {1, 2, 3}`.
  Depends on earlier oracle answer via `AnswerDepOrigin.prevRow26Advance`. -/
  | coreOpeningReseed (variantTag : QByte)
      (htag : variantTag = ⟨1, by decide⟩ ∨ variantTag = ⟨2, by decide⟩ ∨ variantTag = ⟨3, by decide⟩)
      (semState : State)
      (dep : AnswerDepOrigin) (hdep : dep = .prevRow26Advance) :
      PostQueryClass pub w (qOpeningReseedAddress variantTag semState)
  /-- **(T, answer-dependent state prefix) Core opening transcript absorb**
  (`verifier.rs:91-97` via `transcript.rs:20`):
  `bytes st ++ [0x00, qRowLabel row] ++ qLengthBytes payload.length ++ payload`
  with `27 ≤ row ≤ 32` (label bytes `187..192`).
  Depends on earlier oracle answer via `AnswerDepOrigin.prevReseedOrOpeningAdvance row`. -/
  | coreOpeningAbsorb (st : State) (row : Nat) (hrow : 27 ≤ row ∧ row ≤ 32) (payload : Bytes)
      (dep : AnswerDepOrigin) (hdep : dep = .prevReseedOrOpeningAdvance row) :
      PostQueryClass pub w (qOpeningAbsorbAddress st row payload)
  /-- **(Answer-dependent) Duplex challenge squeeze** (`r1_wire.rs:336`, `transcript.rs:24,43..57`):
  `bytes st ++ [0x01]` (33 bytes; `rfl`-equal to `AspisRR.Fixed.challengeInput`).
  Depends on earlier oracle answer via `AnswerDepOrigin.prevAbsorbOrQueryAdvance`. -/
  | duplexSqueeze (st : State)
      (dep : AnswerDepOrigin) (hdep : dep = .prevAbsorbOrQueryAdvance) :
      PostQueryClass pub w (qChallengeInput st)
  /-- **(Answer-dependent) Duplex state advance** (`r1_wire.rs:337`, `transcript.rs:25,44..58`):
  `bytes st ++ [0x02]` (33 bytes; `rfl`-equal to `AspisRR.Fixed.advanceInput`).
  Depends on earlier oracle answer via `AnswerDepOrigin.prevAbsorbOrQueryAdvance`. -/
  | duplexAdvance (st : State)
      (dep : AnswerDepOrigin) (hdep : dep = .prevAbsorbOrQueryAdvance) :
      PostQueryClass pub w (qAdvanceInput st)

/-- Tighter predicate for `one_tx::pack`: contains NO Merkle node (N) or salted leaf (L) queries. -/
inductive PackQueryClass
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8) : Bytes → Prop
  | oneTxDuplexAbsorb (st : State) (row : Nat) (hrow : 33 ≤ row ∧ row ≤ 39)
      (payload : Bytes) (hlen : payload.length = 64)
      (dep : AnswerDepOrigin)
      (hdep : (row = 33 ∧ dep = .prevCoreStateAndChallenges) ∨
              (34 ≤ row ∧ dep = .prevFinalRoundStateAndChallenges (row - 34))) :
      PackQueryClass pub w (qOpeningAbsorbAddress st row payload)
  | coreTranscriptInit (pubBytes : Bytes) (c1Root : State)
      (hpub : corePublicBytes pub = some pubBytes) :
      PackQueryClass pub w (qSemanticInitAddress pubBytes c1Root)
  | coreSemanticAbsorb (st : State) (row : Nat) (hrow : row ≤ 26) (framed : Bytes)
      (dep : AnswerDepOrigin) (hdep : dep = .prevSemanticInitOrAdvance row) :
      PackQueryClass pub w (qSemanticAbsorbAddress st row framed)
  | coreOpeningReseed (variantTag : QByte)
      (htag : variantTag = ⟨1, by decide⟩ ∨ variantTag = ⟨2, by decide⟩ ∨ variantTag = ⟨3, by decide⟩)
      (semState : State)
      (dep : AnswerDepOrigin) (hdep : dep = .prevRow26Advance) :
      PackQueryClass pub w (qOpeningReseedAddress variantTag semState)
  | coreOpeningAbsorb (st : State) (row : Nat) (hrow : 27 ≤ row ∧ row ≤ 32) (payload : Bytes)
      (dep : AnswerDepOrigin) (hdep : dep = .prevReseedOrOpeningAdvance row) :
      PackQueryClass pub w (qOpeningAbsorbAddress st row payload)
  | duplexSqueeze (st : State)
      (dep : AnswerDepOrigin) (hdep : dep = .prevAbsorbOrQueryAdvance) :
      PackQueryClass pub w (qChallengeInput st)
  | duplexAdvance (st : State)
      (dep : AnswerDepOrigin) (hdep : dep = .prevAbsorbOrQueryAdvance) :
      PackQueryClass pub w (qAdvanceInput st)

theorem packQueryClass_to_postQueryClass
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {w : Slice U8} {x : Bytes} (h : PackQueryClass pub w x) :
    PostQueryClass pub w x := by
  cases h with
  | oneTxDuplexAbsorb st row hrow payload hlen dep hdep =>
    exact .oneTxDuplexAbsorb st row hrow payload hlen dep hdep
  | coreTranscriptInit pubBytes c1Root hpub =>
    exact .coreTranscriptInit pubBytes c1Root hpub
  | coreSemanticAbsorb st row hrow framed dep hdep =>
    exact .coreSemanticAbsorb st row hrow framed dep hdep
  | coreOpeningReseed variantTag htag semState dep hdep =>
    exact .coreOpeningReseed variantTag htag semState dep hdep
  | coreOpeningAbsorb st row hrow payload dep hdep =>
    exact .coreOpeningAbsorb st row hrow payload dep hdep
  | duplexSqueeze st dep hdep =>
    exact .duplexSqueeze st dep hdep
  | duplexAdvance st dep hdep =>
    exact .duplexAdvance st dep hdep

theorem postQueryClass_change_w
    {pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public}
    {w1 w2 : Slice U8} {x : Bytes} (h : PostQueryClass pub w1 x) :
    PostQueryClass pub w2 x := by
  cases h with
  | node l r => exact .node l r
  | saltedLeaf tag payload salt htag => exact .saltedLeaf tag payload salt htag
  | oneTxDuplexAbsorb st row hrow payload hlen dep hdep =>
    exact .oneTxDuplexAbsorb st row hrow payload hlen dep hdep
  | coreTranscriptInit pubBytes c1Root hpub =>
    exact .coreTranscriptInit pubBytes c1Root hpub
  | coreSemanticAbsorb st row hrow framed dep hdep =>
    exact .coreSemanticAbsorb st row hrow framed dep hdep
  | coreOpeningReseed variantTag htag semState dep hdep =>
    exact .coreOpeningReseed variantTag htag semState dep hdep
  | coreOpeningAbsorb st row hrow payload dep hdep =>
    exact .coreOpeningAbsorb st row hrow payload dep hdep
  | duplexSqueeze st dep hdep => exact .duplexSqueeze st dep hdep
  | duplexAdvance st dep hdep => exact .duplexAdvance st dep hdep

/-! ## 4. Individual Class Predicates (including Class `O`) & Syntactic Facts -/

/-- Class (N): binary Merkle node input. -/
def isClassN (x : Bytes) : Prop :=
  ∃ l r : State, x = qNodeAddress l r

/-- Class (L): salted private Merkle leaf input (tags `0x71`, `0xf1`, `0x72`). -/
def isClassL (x : Bytes) : Prop :=
  ∃ (tag : QByte) (payload : Bytes) (salt : State),
    ((tag = ⟨0x71, by decide⟩ ∧ payload.length = 480) ∨
     (tag = ⟨0xf1, by decide⟩ ∧ payload.length = 128) ∨
     (tag = ⟨0x72, by decide⟩ ∧ payload.length = 128)) ∧
    x = qSaltedLeafAddress tag payload salt

/-- Class (D): `one_tx` final-sumcheck duplex absorb (rows `33..39`, labels `193..199`, len 64). -/
def isClassD (x : Bytes) : Prop :=
  ∃ (st : State) (row : Nat) (payload : Bytes),
    (33 ≤ row ∧ row ≤ 39) ∧ payload.length = 64 ∧ x = qOpeningAbsorbAddress st row payload

/-- Class (T-pure): pure `(pub, w)` semantic transcript init (`r1_wire.DOMAIN`). -/
def isClassTInit (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (x : Bytes) : Prop :=
  ∃ (pubBytes : Bytes) (c1Root : State),
    corePublicBytes pub = some pubBytes ∧ x = qSemanticInitAddress pubBytes c1Root

/-- Class (T-chained): core semantic absorb (0..26), opening reseed, or opening absorb (27..32). -/
def isClassTCoreChained (x : Bytes) : Prop :=
  (∃ (st : State) (row : Nat) (framed : Bytes),
    row ≤ 26 ∧ x = qSemanticAbsorbAddress st row framed) ∨
  (∃ (tag : QByte) (semState : State),
    (tag = ⟨1, by decide⟩ ∨ tag = ⟨2, by decide⟩ ∨ tag = ⟨3, by decide⟩) ∧
    x = qOpeningReseedAddress tag semState) ∨
  (∃ (st : State) (row : Nat) (payload : Bytes),
    (27 ≤ row ∧ row ≤ 32) ∧ x = qOpeningAbsorbAddress st row payload)

/-- Answer-dependent duplex squeeze (`state || [1]`) or advance (`state || [2]`). -/
def isClassSqueezeAdvance (x : Bytes) : Prop :=
  (∃ st : State, x = qChallengeInput st) ∨ (∃ st : State, x = qAdvanceInput st)

/-- Class (O): anything outside the named syntactic classes of `PostQueryClass pub w`. -/
def isClassO
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8) (x : Bytes) : Prop :=
  ¬ PostQueryClass pub w x

theorem isClassO_disjoint_postQueryClass
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (w : Slice U8) :
    ∀ x, PostQueryClass pub w x → ¬ isClassO pub w x :=
  fun _ h hno => hno h

/-! ### Label-range & length facts (explicitly documenting `193..199 ⊆ 160..199`) -/

theorem qRowLabel_val (row : Nat) (h : row < 96) :
    (qRowLabel row).val = 160 + row := by
  change (160 + row) % 256 = 160 + row
  exact Nat.mod_eq_of_lt (by omega)

/-- Every `one_tx` final-sumcheck duplex absorb has label byte in `193..199`
(**INSIDE `160..199`**, strictly above the core 33-row range `160..192`). -/
theorem oneTxDuplexAbsorb_label_range (row : Nat) (hrow : 33 ≤ row ∧ row ≤ 39) :
    193 ≤ (qRowLabel row).val ∧ (qRowLabel row).val ≤ 199 := by
  rw [qRowLabel_val row (by omega)]
  omega

/-- Every core semantic absorb has label byte in `160..186`. -/
theorem coreSemanticAbsorb_label_range (row : Nat) (hrow : row ≤ 26) :
    160 ≤ (qRowLabel row).val ∧ (qRowLabel row).val ≤ 186 := by
  rw [qRowLabel_val row (by omega)]
  omega

/-- Every core opening absorb has label byte in `187..192`. -/
theorem coreOpeningAbsorb_label_range (row : Nat) (hrow : 27 ≤ row ∧ row ≤ 32) :
    187 ≤ (qRowLabel row).val ∧ (qRowLabel row).val ≤ 192 := by
  rw [qRowLabel_val row (by omega)]
  omega

theorem qNodeAddress_length (l r : State) : (qNodeAddress l r).length = 66 := by
  simp [qNodeAddress, bytes_length]

theorem qSaltedLeafAddress_length (tag : QByte) (payload : Bytes) (salt : State) :
    (qSaltedLeafAddress tag payload salt).length = payload.length + 34 := by
  simp [qSaltedLeafAddress, bytes_length]

theorem qChallengeInput_length (st : State) : (qChallengeInput st).length = 33 := by
  simp [qChallengeInput, bytes_length]

theorem qAdvanceInput_length (st : State) : (qAdvanceInput st).length = 33 := by
  simp [qAdvanceInput, bytes_length]

theorem qOpeningAbsorbAddress_length (st : State) (row : Nat) (payload : Bytes) :
    (qOpeningAbsorbAddress st row payload).length = 38 + payload.length := by
  simp [qOpeningAbsorbAddress, qLengthBytes, bytes_length]
  omega

theorem qOpeningReseedAddress_length (tag : QByte) (st : State) :
    (qOpeningReseedAddress tag st).length = 62 := by
  simp [qOpeningReseedAddress, qOpeningDomainP3, bytes_length]

/-- Exact equality between the frozen-pin emitted `ProverAspis.r1_wire.DOMAIN` and `qSemanticDomainV2`. -/
theorem r1_wire_domain_map_sourceByte :
    r1_wire.DOMAIN.val.map Asm.sourceByte = qSemanticDomainV2 := by
  unfold r1_wire.DOMAIN qSemanticDomainV2
  decide

/-- `qOpeningDomainP3` matches the 29-byte literal inside emitted `transcript.Transcript.new`. -/
theorem opening_domain_map_sourceByte :
    (Array.to_slice (Array.make 29#usize [
      85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 82#u8,
      49#u8, 58#u8, 80#u8, 82#u8, 73#u8, 86#u8, 65#u8, 84#u8, 69#u8, 45#u8,
      83#u8, 65#u8, 76#u8, 84#u8, 69#u8, 68#u8, 58#u8, 80#u8, 51#u8
    ])).val.map Asm.sourceByte = qOpeningDomainP3 := by
  unfold qOpeningDomainP3
  decide

theorem sourceByte_wrapping_add_160 (row : U8) :
    Asm.sourceByte (Std.U8.wrapping_add 160#u8 row) = qRowLabel row.val := by
  apply Fin.ext
  rw [sourceByte_val]
  change (160 + row.val) % 256 = (160 + row.val) % 256
  rfl

/-! ### Exact Byte-Layout Disjointness Lemmas (Useful for the Redirect Join) -/

theorem qNodeAddress_ne_qChallengeInput (l r st : State) :
    qNodeAddress l r ≠ qChallengeInput st := by
  intro h
  have hl := congrArg List.length h
  rw [qNodeAddress_length, qChallengeInput_length] at hl
  omega

theorem qNodeAddress_ne_qAdvanceInput (l r st : State) :
    qNodeAddress l r ≠ qAdvanceInput st := by
  intro h
  have hl := congrArg List.length h
  rw [qNodeAddress_length, qAdvanceInput_length] at hl
  omega

theorem qNodeAddress_ne_qSaltedLeafAddress (l r salt : State) (tag : QByte) (payload : Bytes) :
    qNodeAddress l r ≠ qSaltedLeafAddress tag payload salt := by
  intro h
  have h0 := congrArg List.head? h
  simp [qNodeAddress, qSaltedLeafAddress] at h0

theorem qSaltedLeafAddress_ne_qChallengeInput (tag : QByte) (payload : Bytes) (salt st : State) :
    qSaltedLeafAddress tag payload salt ≠ qChallengeInput st := by
  intro h
  have hl := congrArg List.length h
  rw [qSaltedLeafAddress_length, qChallengeInput_length] at hl
  omega

theorem qSaltedLeafAddress_ne_qAdvanceInput (tag : QByte) (payload : Bytes) (salt st : State) :
    qSaltedLeafAddress tag payload salt ≠ qAdvanceInput st := by
  intro h
  have hl := congrArg List.length h
  rw [qSaltedLeafAddress_length, qAdvanceInput_length] at hl
  omega

theorem qChallengeInput_ne_qAdvanceInput (st1 st2 : State) :
    qChallengeInput st1 ≠ qAdvanceInput st2 := by
  intro h
  have h32 := congrArg (fun l => l[32]?) h
  simp [qChallengeInput, qAdvanceInput, bytes_length] at h32

end PTOP.R2L.Fix32Core
end
