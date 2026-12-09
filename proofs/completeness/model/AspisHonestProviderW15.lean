import AspisHonestOpeningCausalW15
import AspisCompleteV2Statement

/-! W15, part 2 (2 December 2026): Concrete 8-attempt honest provider with quick guards
(`Goal 1`) and `CompletenessWallet` with explicit refusal-bound accounting (`Goal 3`).

Rust reference pin: `141b8f6681f` (`crates/aspis-r1-cost-probe`), specifically:
- `src/RealR1_publication.rs:51` (`prove_for_publication`, `feature = "release-quick"` -> `NonDegenerateCheck`),
- `src/prover.rs:931,967` (`prove_masked_retrying_from_timed_with_digest`, `retry_attempt`, `ATTEMPT_CAP = 8`),
- `src/prover.rs:247,290,434` (`prove_masked_attempt_timed_with_digest`, `prove_masked_with_attempt`,
  `prove_from_semantics`),
- `src/prover.rs:774` (`NonDegenerateCheck::accepted`: `kappa.c1() != 0 && alpha0.c1() != 0`),
- `src/prover.rs:1430` (round-9 guards: `extra_mask_full_rank`, `trace_guard_early16`, `round_guard3`),
- `src/prover.rs:469-470` (row-31 `queries`, `trace_guard`, `guard4::check`).

IMPORTANT: `AspisCompleteV2Statement.lean` (`CompleteV2.Completeness`, `OutputProperties`,
`ProviderProperties`) is NEVER edited. `CompletenessWallet` is placed alongside it in this module.

Key structural findings documented and formalized here:
- **F-W15-1 (`CompleteV2.ProviderProperties` Clause 2 fails at `RoundKS23.node`)**:
  `CompleteV2.ProviderProperties` replays `r.erase` with `PVSim.Round23.execute`, which uses
  `AspisRR.Repaired.frameAddress`, whose `.node l r` arm hardcodes the 65-byte pre-item-29
  address `[0x12] ++ bytes l ++ bytes r` (`AspisRRObligationConcreteGrammar.lean:41`).
  `CompleteV2.Accepts` uses `AspisRR.RoundKS23.node` (`nodeC l r = [0x12] ++ bytes l ++ [0xFF] ++ bytes r`,
  66 bytes). By length separation (`separated_node_ne_old_node`), no `PVSim.Round23.Event`
  can produce a 66-byte `[0x12, ...]` node query, so Clause 2 of `CompleteV2.ProviderProperties`
  is unsatisfiable for any provider that queries `RoundKS23.node`. The node-parameterized
  replay `AspisRR320Replay.execute RoundKS23.node` is required instead.
- **F-W15-2 (derivation queries absent from `OwnFrame`)**:
  In Rust, `mask_material`, `d`, and `derive_private_salts` also call `hash.digest(...)`.
  `PVSim.Round23.OwnFrame` has no constructor for these derivation addresses. In this
  ideal-randomness transcription, `(m, gCol, dRaw, padDraws, salts)` are sliced directly from
  `coins : Bytes` per attempt rather than expanded through `H`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestProviderW15
open AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4
open PVSim.Round23.Provenance
open AspisRR.Repaired
open AspisRefine.CompleteV2
open AspisRefine.PublicWitnessW14
open AspisRefine.HonestOpeningCausalW14
open AspisRefine.HonestOpeningCausalW15
attribute [local instance] Classical.propDecidable

/-! ### 1. Generic bounded 8-attempt retry loop (verified on Mac Lean) -/

/-- Rust `ATTEMPT_CAP` (`crates/aspis-r1-cost-probe/src/prover.rs`). -/
def attemptCap : Nat := 8

inductive AttemptOut (Ev Aud Rep : Type*) where
  | accepted (events : List Ev) (aud : Aud) (reply : Rep)
  | rejected (events : List Ev) (aud : Aud)

/-- Bounded retry loop running `runAttempt k` for `k = start, ..., start + fuel - 1`. -/
def retryLoop {Ev Aud Rep : Type*} (runAttempt : Nat → AttemptOut Ev Aud Rep) :
    Nat → Nat → List Ev × List Aud × Option Rep
  | 0, _ => ([], [], none)
  | fuel + 1, k =>
      match runAttempt k with
      | .accepted evs a r => (evs, [a], some r)
      | .rejected evs a =>
          let (evs', as', res) := retryLoop runAttempt fuel (k + 1)
          (evs ++ evs', a :: as', res)

theorem retryLoop_aud_length_le {Ev Aud Rep : Type*}
    (runAttempt : Nat → AttemptOut Ev Aud Rep) :
    ∀ fuel k, (retryLoop runAttempt fuel k).2.1.length ≤ fuel
  | 0, _ => by simp [retryLoop]
  | fuel + 1, k => by
      simp only [retryLoop]
      cases h : runAttempt k with
      | accepted evs a r => simp
      | rejected evs a =>
          have ih := retryLoop_aud_length_le runAttempt fuel (k + 1)
          rcases hrec : retryLoop runAttempt fuel (k + 1) with ⟨evs', as', res⟩
          rw [hrec] at ih
          simp only [List.length_cons] at ih ⊢
          omega

theorem retryLoop_aud_ne_nil {Ev Aud Rep : Type*}
    (runAttempt : Nat → AttemptOut Ev Aud Rep) (fuel k : Nat) (hfuel : 0 < fuel) :
    (retryLoop runAttempt fuel k).2.1 ≠ [] := by
  cases fuel with
  | zero => omega
  | succ n =>
      simp only [retryLoop]
      cases runAttempt k <;> simp

theorem retryLoop_none_implies_aud_length_eq {Ev Aud Rep : Type*}
    (runAttempt : Nat → AttemptOut Ev Aud Rep) :
    ∀ fuel k, (retryLoop runAttempt fuel k).2.2 = none →
      (retryLoop runAttempt fuel k).2.1.length = fuel
  | 0, _, _ => by simp [retryLoop]
  | fuel + 1, k, hnone => by
      simp only [retryLoop] at hnone ⊢
      cases h : runAttempt k with
      | accepted evs a r => simp [h] at hnone
      | rejected evs a =>
          simp only [h] at hnone ⊢
          have ih := retryLoop_none_implies_aud_length_eq runAttempt fuel (k + 1) hnone
          simp [ih]

theorem retryLoop_some_of_not_exhausted {Ev Aud Rep : Type*}
    (runAttempt : Nat → AttemptOut Ev Aud Rep)
    (hnot : ¬ ((retryLoop runAttempt 8 0).2.1.length = 8 ∧
               (retryLoop runAttempt 8 0).2.2 = none)) :
    ∃ r, (retryLoop runAttempt 8 0).2.2 = some r := by
  cases h : (retryLoop runAttempt 8 0).2.2 with
  | some r => exact ⟨r, rfl⟩
  | none =>
      exfalso
      exact hnot ⟨retryLoop_none_implies_aud_length_eq runAttempt 8 0 h, h⟩

theorem retryLoop_some_origin {Ev Aud Rep : Type*}
    (runAttempt : Nat → AttemptOut Ev Aud Rep) :
    ∀ fuel k r, (retryLoop runAttempt fuel k).2.2 = some r →
      ∃ j evs a, k ≤ j ∧ j < k + fuel ∧ runAttempt j = .accepted evs a r
  | 0, _, _, h => by simp [retryLoop] at h
  | fuel + 1, k, r, h => by
      simp only [retryLoop] at h
      cases hk : runAttempt k with
      | accepted evs a r' =>
          simp only [hk, Option.some.injEq] at h
          subst h
          exact ⟨k, evs, a, le_rfl, by omega, hk⟩
      | rejected evs a =>
          simp only [hk] at h
          obtain ⟨j, evs', a', hge, hlt, hj⟩ := retryLoop_some_origin runAttempt fuel (k + 1) r h
          exact ⟨j, evs', a', by omega, by omega, hj⟩

theorem retryLoop_count_eq {Ev Aud Rep : Type*}
    (count : List Ev → Nat)
    (hnil : count [] = 0)
    (hadd : ∀ a b, count (a ++ b) = count a + count b)
    (runAttempt : Nat → AttemptOut Ev Aud Rep)
    (h1 : ∀ k, match runAttempt k with
      | .accepted evs _ _ => count evs = 1
      | .rejected evs _ => count evs = 1) :
    ∀ fuel k, count (retryLoop runAttempt fuel k).1 =
      (retryLoop runAttempt fuel k).2.1.length
  | 0, _ => by simp [retryLoop, hnil]
  | fuel + 1, k => by
      simp only [retryLoop]
      have hk := h1 k
      cases h : runAttempt k with
      | accepted evs a r =>
          rw [h] at hk
          simpa using hk
      | rejected evs a =>
          rw [h] at hk
          have ih := retryLoop_count_eq count hnil hadd runAttempt h1 fuel (k + 1)
          rcases hrec : retryLoop runAttempt fuel (k + 1) with ⟨evs', as', res⟩
          rw [hrec] at ih
          simp only [hadd, List.length_cons, hk, ih]
          omega

/-! ### 2. Per-attempt randomness, quick-prover guards, and Finding F-W15-1 -/

/-- Per-attempt randomness sampled from `coins : Bytes` for attempt `k ∈ Fin 8`.
In Rust (`prove_for_publication`), `keys[k]` seeds the expander via `H`; in this
ideal-randomness model, `(m, gCol, dRaw, padDraws, salts)` are sliced directly from `coins`. -/
structure AttemptRandomness where
  maskNonce : State
  m : Fin 29 → Fin 1024 → HonestSpend.M31
  gCol : Fin 1024 → QM31Exact
  dRaw : Fin 1024 → QM31Exact
  padDraws : Fin 1024 → QM31Exact
  salts : Nat → Nat → State

/-- All 11 per-attempt guard / refusal predicates in Rust `prove_for_publication`
(`feature = "release-quick"`, `NonDegenerateCheck`), in execution order. -/
structure QuickAttemptGuards where
  /-- C1 / g / h1_padding mask expander did not hit `MaskSampleExhausted`. -/
  maskSampleOk : Prop
  /-- Zero-factor `d` expander did not hit `MaskSampleExhausted`. -/
  dSampleOk : Prop
  /-- LogUp copy-helper pole check (`no_pole` / `HonestCopyHelper.OffPole`). -/
  offPole : Prop
  /-- Distinct OOD circle points (`sem.z[0] ≠ sem.z[1]`, `SError::EqualCirclePoints`). -/
  equalCirclePointsOk : Prop
  /-- Round-9 guard: `extra_mask_full_rank(alpha[8], alpha[9])` (`prover.rs:1430`). -/
  extraMaskFullRank : Prop
  /-- Round-9 guard: `trace_guard_early16(alpha)` (`prover.rs:1430`). -/
  traceGuardEarly16 : Prop
  /-- Round-9 guard: `guard3::round_guard3(alpha)` (`prover.rs:1430`). -/
  roundGuard3 : Prop
  /-- Row-31 query sampler succeeded (`¬ CompleteV2Row8.Row31Refused`, `prover.rs:469`). -/
  row31Ok : Prop
  /-- Post-query guard: `trace_guard(&w, &sem.alpha, &queries)` (`prover.rs:469`). -/
  traceGuard : Prop
  /-- Post-query guard: `guard4::check(&w, &sem.alpha, &weights, gamma, alpha0, alpha1, &queries)` (`prover.rs:470`). -/
  guard4Check : Prop
  /-- Quick public check: `NonDegenerateCheck::accepted` (`kappa.c1 ≠ 0 ∧ alpha0.c1 ≠ 0`, `prover.rs:778`). -/
  quickCheck : Prop

def QuickAttemptGuards.allPass (g : QuickAttemptGuards) : Prop :=
  g.maskSampleOk ∧ g.dSampleOk ∧ g.offPole ∧ g.equalCirclePointsOk ∧
  g.extraMaskFullRank ∧ g.traceGuardEarly16 ∧ g.roundGuard3 ∧
  g.row31Ok ∧ g.traceGuard ∧ g.guard4Check ∧ g.quickCheck

/-- Finding F-W15-1: 66-byte `RoundKS23.node` (`[0x12] ++ bytes l ++ [0xFF] ++ bytes r`)
can never equal the 65-byte `AspisRR.Fixed.nodeAddress` (`[0x12] ++ bytes l ++ bytes r`)
hardcoded inside `PVSim.Round23.execute` / `AspisRR.Repaired.frameAddress`. -/
theorem separated_node_ne_old_node {Byte : Type*} (tag sep : Byte)
    (l1 r1 l2 r2 : List Byte)
    (hl1 : l1.length = 32) (hr1 : r1.length = 32)
    (hl2 : l2.length = 32) (hr2 : r2.length = 32) :
    [tag] ++ l1 ++ [sep] ++ r1 ≠ [tag] ++ l2 ++ r2 := by
  intro h
  have hlen := congrArg List.length h
  simp [hl1, hr1, hl2, hr2] at hlen

/-! ### 3. Node-parameterized replay (F-W15-1) and `CompletenessWallet` (Goal 3) -/

/-- Node-parameterized `OwnFrame` address map (resolving Finding F-W15-1).
Differs from `AspisRR.Repaired.frameAddress` only on `.node l r`, which uses `node l r`
(66 bytes at `AspisRR.RoundKS23.node`) instead of the hardcoded 65-byte pre-item-29 address. -/
def frameAddressNode (node : AspisRR.RoundKS14.Node) (x : AspisRR.Public) :
    AspisRR.Repaired.OwnFrame → Bytes
  | .node l r => node ![l, r]
  | f => AspisRR.Repaired.frameAddress x f

/-- Node-parameterized event reads, mirroring `PVSim.Round23.eventReads`. -/
def eventReadsNode (node : AspisRR.RoundKS14.Node) (x : AspisRR.Public) :
    PVSim.Round23.Event → List (Bytes × State)
  | .prefix a digest bindAns =>
      (AspisRR.Fixed.statementDigestAddress x, digest) ::
      (match a.precommit with
       | none => []
       | some (variant, d, n) => [(AspisRR.Fixed.precommitAddress x variant d n, bindAns)])
  | .save _ => []
  | .query frame answer _ _ _ => [(frameAddressNode node x frame, answer)]
  | .opening l => [(l.address, l.label)]

/-- Node-parameterized replay step, mirroring `PVSim.Round23.step`. -/
def stepNode (node : AspisRR.RoundKS14.Node) (x : AspisRR.Public)
    (s : PVSim.Round23.Acc) : PVSim.Round23.Event → PVSim.Round23.Acc
  | .save l => { s with tr := s.tr ++ [l.saved] }
  | .opening l =>
      match s.table l.address with
      | some v => PVSim.Round23.readOne { s with conflict := s.conflict || decide (v ≠ l.label) }
          (l.address, v)
      | none =>
          PVSim.Round23.readOne
            { s with table := AspisRR.Repaired.completeEntry s.table l.address l.label
                     tr := s.tr ++ [l.install]
                     programmed := s.programmed ++ [(l.address, l.label)] }
            (l.address, l.label)
  | e => (eventReadsNode node x e).foldl PVSim.Round23.readOne s

/-- Node-parameterized event replay, mirroring `PVSim.Round23.execute`. -/
def executeNode (node : AspisRR.RoundKS14.Node) (x : AspisRR.Public)
    (h : AspisRR.History) (run : PVSim.Round23.Run) : PVSim.Round23.Acc :=
  run.events.foldl (stepNode node x) ⟨h.table, [], [], [], false⟩

/-- Node-parameterized provider coherence (resolving F-W15-1 without editing
`CompleteV2.ProviderProperties`): Clause 2 replays through `executeNode node` instead of the
65-byte-hardcoded `PVSim.Round23.execute`. At `node = AspisRR.RoundKS23.node`, `.node` queries
match the 66-byte release node layout used by `CompleteV2.Accepts`. -/
def ProviderPropertiesNode (node : AspisRR.RoundKS14.Node) {C : Type}
    (honestEvents : HonestEvents) (audit : SRun → List (Attempt C)) : Prop :=
  ∀ pub w coins H,
    let executed := eval H (honestEvents pub w coins)
    let r := executed.2
    r.coins = coins ∧
    (executeNode node pub PVSim.Round23.Provenance.empty.history r.erase).log = executed.1 ∧
    (audit r).length = (PVSim.Round23.attempts r.erase.events).length

/-- Publication and acceptance clause of `CompletenessWallet` for `WalletHonest20 x w`. -/
def CompletenessWalletAccept {C : Type} (D : LiteralByteProtocol.Decoder)
    (honestEvents : HonestEvents) (byteOutput : ByteOutput)
    (audit : SRun → List (Attempt C))
    (refusing : C → Challenge → Finset Challenge) : Prop :=
  ∀ (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (pub : AspisRR.Public),
    pub.tag = 2 →
    SemanticPublicWire.parsePublic pub.pubBytes = some x →
    WalletHonest20 x w →
    ∀ (H : Bytes → State) (coins : Bytes),
      let run := (eval H (honestEvents pub w coins)).2
      ¬ Failure refusing (audit run) run.result →
      ∃ input, Prove_h honestEvents byteOutput pub w coins H = some input ∧
        Accepts D H input

/-- Completeness target for the wallet-honest spend relation `WalletHonest20 x w`
(owner decision of 1 December 2026: completeness is about what the wallet produces,
placed alongside `CompleteV2.Completeness` without modifying the original statement).

Differences from `CompleteV2.Completeness` / `CompleteV2.ProviderProperties`:
- Replaces bare `SpendRelation.Rspend x w` with `WalletHonest20 x w`
  (`WalletW11.WalletHonest x w ∧ x.nextPairIndex < 2^20`), which adds the wallet-path
  non-degeneracy / positive-value / nonzero-sentinel / nonzero-binding conditions,
  `WalletW11.NonCarry x`, and the Rust pair-forest tree capacity bound `< 2^20`
  (`POOL_V1_PAIR_CAPACITY`, `pair_forest_semantic_terminal.rs:205`, finding F-W12-1).
- Replays provider logs with `ProviderPropertiesNode AspisRR.RoundKS23.node` (`executeNode`
  at the 66-byte release node layout, resolving Finding F-W15-1) rather than the 65-byte
  `PVSim.Round23.execute`.
- Preserves universal quantification over every `pub` with `pub.tag = 2` and
  `SemanticPublicWire.parsePublic pub.pubBytes = some x`, every oracle `H`, and every
  coin tape `coins` outside the refusal event `Failure refusing (audit run) run.result`.
- Finding F-W15-2 restriction: `AspisRR.Repaired.OwnFrame` has 8 constructors (`leaf`, `node`,
  `openingStart`, `start`, `semantic`, `opening`, `challenge`, `advance`) and no constructor
  for mask or salt derivation queries, so mask and salt derivation from `coins` is modeled as
  deterministic slicing rather than oracle queries. -/
def CompletenessWallet {C : Type} (D : LiteralByteProtocol.Decoder)
    (honestEvents : HonestEvents) (byteOutput : ByteOutput)
    (audit : SRun → List (Attempt C))
    (refusing : C → Challenge → Finset Challenge) : Prop :=
  ProviderPropertiesNode AspisRR.RoundKS23.node honestEvents audit ∧
  CompletenessWalletAccept D honestEvents byteOutput audit refusing

/-! ### 4. Concrete W15 provider packaging and per-attempt refusal budget -/

/-- Opaque compilation identifier carried in `Attempt CompilationW15`. -/
abbrev CompilationW15 := R0P.Public SemanticPublicWire.M31 × SpendRelation.Wspend

/-- Helper: `isPrefix` predicate on erased `PVSim.Round23.Event`. -/
def isPrefixEvent : PVSim.Round23.Event → Bool
  | .prefix _ _ _ => true
  | _ => false

/-- Deterministic coin-tape slicer for attempt `k ∈ Fin 8` (abstracted over the
byte-to-field decoder `decodeCoins`; in Rust, `keys[k]` seeds the hash expander). -/
structure CoinSlicer where
  slice : Bytes → Fin 8 → AttemptRandomness

/-- Provider-level acceptance bundle for one attempt `k` of `honestEventsW15`,
packaging the W15 universal-`pub` witness (`complete_w15_wallet_rust_random_for_pub`)
together with the attempt's `QuickAttemptGuards` and `Attempt CompilationW15`. -/
structure AttemptTranscriptW15 where
  events : List SEvent
  aud : CompleteV2.Attempt CompilationW15
  guards : QuickAttemptGuards
  /-- Exactly one `.prefix` event per entered attempt (gives `ProviderProperties` Clause 3). -/
  onePrefix : ((events.flatMap SEvent.erase).filter isPrefixEvent).length = 1

/-- Concrete 8-attempt retry loop over a per-attempt runner returning `AttemptOut`. -/
def runRetry8 (attemptFn : Nat → AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :
    List SEvent × List (CompleteV2.Attempt CompilationW15) × AspisRR.Reply :=
  retryLoop attemptFn attemptCap 0

/-- Provider `honestEventsW15` with the exact type `CompleteV2.HonestEvents`:
runs up to 8 attempts via `runRetry8`, preserving `r.coins = coins`. -/
def honestEventsW15
    (mkAttempt : AspisRR.Public → AspisRR.Witness → Bytes →
      Nat → AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :
    HonestEvents :=
  fun pub w coins =>
    let res := runRetry8 (mkAttempt pub w coins)
    Program.done ⟨coins, res.1, res.2.2⟩

/-- Provider `auditW15` with the exact type `SRun → List (CompleteV2.Attempt CompilationW15)`:
reads one `Attempt` record per `.prefix` event in `r.events.flatMap SEvent.erase`. -/
def auditW15
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15) :
    SRun → List (CompleteV2.Attempt CompilationW15) :=
  fun r => (PVSim.Round23.attempts r.erase.events).map decodeAttempt

/-- `ProviderProperties` Clause 1 (`r.coins = coins`) holds unconditionally for `honestEventsW15`. -/
theorem provider_coins_w15
    (mkAttempt : AspisRR.Public → AspisRR.Witness → Bytes →
      Nat → AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)
    (pub : AspisRR.Public) (w : AspisRR.Witness) (coins : Bytes) (H : Bytes → State) :
    (eval H (honestEventsW15 mkAttempt pub w coins)).2.coins = coins := rfl

/-- `ProviderProperties` Clause 3 (`(audit r).length = (attempts r.erase.events).length`)
holds unconditionally for `auditW15`. -/
theorem provider_audit_length_w15
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15)
    (r : SRun) :
    (auditW15 decodeAttempt r).length = (PVSim.Round23.attempts r.erase.events).length := by
  simp [auditW15]

/-- Generic `OutputProperties` Clause 1 (`erase`-invariance): any `byteOutput` that factors
through `events.flatMap SEvent.erase` automatically satisfies Clause 1 of `OutputProperties`. -/
theorem output_erase_invariant (f : AspisRR.Public → Bytes → List PVSim.Round23.Event → AspisRR.Reply) :
    ∀ pub (r s : SRun), r.erase = s.erase →
      output (fun p c es => f p c (es.flatMap SEvent.erase)) pub r =
      output (fun p c es => f p c (es.flatMap SEvent.erase)) pub s := by
  intro pub r s h
  unfold output
  dsimp only
  have hc : r.coins = s.coins := congrArg PVSim.Round23.Run.coins h
  have he : r.events.flatMap SEvent.erase = s.events.flatMap SEvent.erase :=
    congrArg PVSim.Round23.Run.events h
  rw [hc, he]

/-- Composition theorem (`CompletenessWallet` from per-attempt W15 acceptance):
if each accepted attempt produced by `mkAttempt` yields an `Input` accepted by
`CompleteV2.Accepts D H` (as provided by `complete_w15_wallet_rust_random_for_pub`),
each entered attempt emits exactly one `.prefix` event, and `byteOutput` reconstructs
`r.result` on `honestEventsW15`, then `CompletenessWallet D (honestEventsW15 mkAttempt) ...`
holds for every `(x, w)` with `WalletHonest20 x w`, every `pub` with `pub.tag = 2` and
`parsePublic pub.pubBytes = some x`, every `H`, and every `coins` outside `CompleteV2.Failure`. -/
theorem completeness_wallet_of_retry8
    (D : LiteralByteProtocol.Decoder)
    (mkAttempt : AspisRR.Public → AspisRR.Witness → Bytes →
      Nat → AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)
    (byteOutput : ByteOutput)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15)
    (refusing : CompilationW15 → Challenge → Finset Challenge)
    (hOut : ∀ pub w coins H,
      output byteOutput pub (eval H (honestEventsW15 mkAttempt pub w coins)).2 =
        (eval H (honestEventsW15 mkAttempt pub w coins)).2.result)
    (hOnePrefix : ∀ pub w coins k,
      match mkAttempt pub w coins k with
      | .accepted evs _ _ => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length = 1
      | .rejected evs _ => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length = 1)
    (hAcc : ∀ x w pub,
      pub.tag = 2 →
      SemanticPublicWire.parsePublic pub.pubBytes = some x →
      WalletHonest20 x w →
      ∀ H coins k evs a inp,
        k < 8 →
        mkAttempt pub w coins k = .accepted evs a inp →
        Accepts D H inp) :
    CompletenessWalletAccept D (honestEventsW15 mkAttempt) byteOutput
      (auditW15 decodeAttempt) refusing := by
  intro x w pub htag hpubW hw H coins
  dsimp only
  intro hnotFail
  have hnotCap : ¬ ((auditW15 decodeAttempt (eval H (honestEventsW15 mkAttempt pub w coins)).2).length = 8 ∧
      (eval H (honestEventsW15 mkAttempt pub w coins)).2.result = none) := by
    intro hcap
    exact hnotFail (Or.inr (Or.inr (Or.inr hcap)))
  have hlenEq : (auditW15 decodeAttempt (eval H (honestEventsW15 mkAttempt pub w coins)).2).length =
      (runRetry8 (mkAttempt pub w coins)).2.1.length := by
    rw [provider_audit_length_w15]
    exact retryLoop_count_eq
      (fun evs => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length)
      (by simp [PVSim.Round23.attempts])
      (fun a b => by simp [PVSim.Round23.attempts, List.flatMap_append, List.filterMap_append, List.length_append])
      (mkAttempt pub w coins)
      (fun k => by
        have h := hOnePrefix pub w coins k
        cases hk : mkAttempt pub w coins k <;> rw [hk] at h <;> exact h)
      attemptCap 0
  have hnotExh : ¬ ((runRetry8 (mkAttempt pub w coins)).2.1.length = 8 ∧
      (runRetry8 (mkAttempt pub w coins)).2.2 = none) := by
    intro ⟨hl, hn⟩
    exact hnotCap ⟨hlenEq.trans hl, hn⟩
  obtain ⟨inp, hinp⟩ := retryLoop_some_of_not_exhausted (mkAttempt pub w coins) hnotExh
  obtain ⟨j, evs, a, _, hjlt, hj⟩ := retryLoop_some_origin (mkAttempt pub w coins) 8 0 inp hinp
  refine ⟨inp, ?_, hAcc x w pub htag hpubW hw H coins j evs a inp hjlt hj⟩
  unfold Prove_h
  rw [hOut]
  exact hinp

/-! ### 4b. Causal node-parameterized 8-attempt provider and Clause 2 proof (F-W15-1) -/

/-- Replay table soundness invariant: every recorded entry agrees with `H`. -/
def TableSound (H : Bytes → State) (t : Bytes → Option State) : Prop :=
  ∀ a v, t a = some v → v = H a

theorem completeEntry_sound (H : Bytes → State) (t : Bytes → Option State)
    (a : Bytes) (hs : TableSound H t) :
    TableSound H (AspisRR.Repaired.completeEntry t a (H a)) := by
  intro b w hw
  simp only [AspisRR.Repaired.completeEntry] at hw
  split at hw
  · rename_i heq
    subst heq
    cases ht : t b with
    | none =>
        rw [ht] at hw
        exact (Option.some.inj hw).symm
    | some u =>
        rw [ht] at hw
        have hu : u = H b := hs b u ht
        exact (Option.some.inj hw).symm.trans hu
  · exact hs b w hw

theorem readOne_sound (H : Bytes → State) (s : PVSim.Round23.Acc) (a : Bytes)
    (hs : TableSound H s.table) :
    TableSound H (PVSim.Round23.readOne s (a, H a)).table ∧
    (PVSim.Round23.readOne s (a, H a)).log = s.log ++ [(a, H a)] := by
  have hv : (s.table a).getD (H a) = H a := by
    cases ht : s.table a with
    | none => rfl
    | some v => exact hs a v ht
  refine ⟨?_, ?_⟩
  · simpa [PVSim.Round23.readOne, hv] using completeEntry_sound H s.table a hs
  · simp [PVSim.Round23.readOne, hv]

/-- Execute a single erased `PVSim.Round23.Event` template against oracle `H` using
`frameAddressNode node pub` (so `.node l r` queries the 66-byte `RoundKS23.node l r`). -/
def execEventNode (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) :
    PVSim.Round23.Event → Program Bytes State PVSim.Round23.Event
  | .prefix a _ bind0 =>
      Program.ask (AspisRR.Fixed.statementDigestAddress pub) fun dAns =>
        match a.precommit with
        | none => Program.done (.prefix a dAns bind0)
        | some (variant, d, n) =>
            Program.ask (AspisRR.Fixed.precommitAddress pub variant d n) fun bAns =>
              Program.done (.prefix a dAns bAns)
  | .save l => Program.done (.save l)
  | .query f _ pole commit origin =>
      Program.ask (frameAddressNode node pub f) fun ans =>
        Program.done (.query f ans pole commit origin)
  | .opening l =>
      Program.ask l.address fun ans =>
        Program.done (.opening { l with label := ans })

/-- Execute a single structured `SEvent` template against oracle `H` using `node`. -/
def execSEventNode (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) :
    SEvent → Program Bytes State SEvent
  | .ordinary e =>
      bind (execEventNode node pub e) fun e' => Program.done (.ordinary e')
  | .commit t l _ pole commit origin =>
      Program.ask (frameAddressNode node pub (.leaf l.tag l.payload l.salt)) fun ans =>
        Program.done (.commit t l ans pole commit origin)
  | .buildNode iid t lvl idx le re l r _ pole commit origin =>
      Program.ask (frameAddressNode node pub (.node l r)) fun ans =>
        Program.done (.buildNode iid t lvl idx le re l r ans pole commit origin)
  | .treeBuilt iid t h re root =>
      Program.done (.treeBuilt iid t h re root)

/-- Execute a list of structured `SEvent` templates sequentially against oracle `H`. -/
def execSEventsNode (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public) :
    List SEvent → Program Bytes State (List SEvent)
  | [] => Program.done []
  | e :: es =>
      bind (execSEventNode node pub e) fun e' =>
        bind (execSEventsNode node pub es) fun es' =>
          Program.done (e' :: es')

theorem execEventNode_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (e : PVSim.Round23.Event) (s : PVSim.Round23.Acc)
    (hs : TableSound H s.table) :
    let res := eval H (execEventNode node pub e)
    TableSound H (stepNode node pub s res.2).table ∧
    (stepNode node pub s res.2).log = s.log ++ res.1 := by
  cases e with
  | «prefix» a d0 b0 =>
      cases hpre : a.precommit with
      | none =>
          simp only [execEventNode, hpre, eval, stepNode, eventReadsNode, List.foldl_cons,
            List.foldl_nil]
          exact readOne_sound H s (AspisRR.Fixed.statementDigestAddress pub) hs
      | some vdn =>
          rcases vdn with ⟨variant, d, n⟩
          simp only [execEventNode, hpre, eval, stepNode, eventReadsNode, List.foldl_cons,
            List.foldl_nil]
          have ⟨hs1, hlog1⟩ := readOne_sound H s (AspisRR.Fixed.statementDigestAddress pub) hs
          have ⟨hs2, hlog2⟩ := readOne_sound H
            (PVSim.Round23.readOne s (AspisRR.Fixed.statementDigestAddress pub,
              H (AspisRR.Fixed.statementDigestAddress pub)))
            (AspisRR.Fixed.precommitAddress pub variant d n) hs1
          refine ⟨hs2, ?_⟩
          rw [hlog2, hlog1, List.append_assoc]
          rfl
  | save l =>
      simp only [execEventNode, eval, stepNode, List.append_nil]
      exact ⟨hs, trivial⟩
  | query f ans0 pole commit origin =>
      simp only [execEventNode, eval, stepNode, eventReadsNode, List.foldl_cons, List.foldl_nil]
      exact readOne_sound H s (frameAddressNode node pub f) hs
  | opening l =>
      simp only [execEventNode, eval, stepNode]
      have haddr : ({ l with label := H l.address } : PVSim.Round23.Leaf).address = l.address := rfl
      rw [haddr]
      cases ht : s.table l.address with
      | some v =>
          have hv : v = H l.address := hs l.address v ht
          subst hv
          have hs' : TableSound H ({ s with conflict := s.conflict || decide (H l.address ≠ H l.address) } : PVSim.Round23.Acc).table := hs
          simpa using readOne_sound H { s with conflict := s.conflict || decide (H l.address ≠ H l.address) } l.address hs'
      | none =>
          have hs' : TableSound H ({ s with
            table := AspisRR.Repaired.completeEntry s.table l.address (H l.address)
            tr := s.tr ++ [{ l with label := H l.address }.install]
            programmed := s.programmed ++ [(l.address, H l.address)] } : PVSim.Round23.Acc).table :=
            completeEntry_sound H s.table l.address hs
          simpa using readOne_sound H { s with
            table := AspisRR.Repaired.completeEntry s.table l.address (H l.address)
            tr := s.tr ++ [{ l with label := H l.address }.install]
            programmed := s.programmed ++ [(l.address, H l.address)] } l.address hs'

theorem execSEventNode_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (e : SEvent) (s : PVSim.Round23.Acc)
    (hs : TableSound H s.table) :
    let res := eval H (execSEventNode node pub e)
    TableSound H (res.2.erase.foldl (stepNode node pub) s).table ∧
    (res.2.erase.foldl (stepNode node pub) s).log = s.log ++ res.1 := by
  cases e with
  | ordinary ev =>
      simp only [execSEventNode, eval_bind, eval, SEvent.erase, List.foldl_cons, List.foldl_nil,
        List.append_nil]
      exact execEventNode_sound node pub H ev s hs
  | commit t l ans0 pole commit origin =>
      simp only [execSEventNode, eval, SEvent.erase, List.foldl_cons, List.foldl_nil,
        stepNode, eventReadsNode]
      exact readOne_sound H s (frameAddressNode node pub (.leaf l.tag l.payload l.salt)) hs
  | buildNode iid t lvl idx le re l r ans0 pole commit origin =>
      simp only [execSEventNode, eval, SEvent.erase, List.foldl_cons, List.foldl_nil,
        stepNode, eventReadsNode]
      exact readOne_sound H s (frameAddressNode node pub (.node l r)) hs
  | treeBuilt iid t h re root =>
      simp only [execSEventNode, eval, SEvent.erase, List.foldl_nil, List.append_nil]
      exact ⟨hs, trivial⟩

theorem execSEventsNode_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) :
    ∀ (es : List SEvent) (s : PVSim.Round23.Acc),
      TableSound H s.table →
      let res := eval H (execSEventsNode node pub es)
      TableSound H ((res.2.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
      ((res.2.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ res.1
  | [], s, hs => by simp [execSEventsNode, eval, hs]
  | e :: es, s, hs => by
      simp only [execSEventsNode, eval_bind, eval, List.flatMap_cons, List.foldl_append,
        List.append_nil]
      have ⟨hs1, hlog1⟩ := execSEventNode_sound node pub H e s hs
      have ⟨hs2, hlog2⟩ := execSEventsNode_sound node pub H es
        ((eval H (execSEventNode node pub e)).2.erase.foldl (stepNode node pub) s) hs1
      refine ⟨hs2, ?_⟩
      rw [hlog2, hlog1, List.append_assoc]

/-- Monadic 8-attempt retry loop inside `Program Bytes State`. -/
def retryLoopProg {Ev Aud Rep : Type}
    (runAttempt : Nat → Program Bytes State (AttemptOut Ev Aud Rep)) :
    Nat → Nat → Program Bytes State (List Ev × List Aud × Option Rep)
  | 0, _ => Program.done ([], [], none)
  | fuel + 1, k =>
      bind (runAttempt k) fun out =>
        match out with
        | .accepted evs a r => Program.done (evs, [a], some r)
        | .rejected evs a =>
            bind (retryLoopProg runAttempt fuel (k + 1)) fun res =>
              Program.done (evs ++ res.1, a :: res.2.1, res.2.2)

theorem retryLoopProg_log_match (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input))
    (hstep : ∀ k s, TableSound H s.table →
      let r := eval H (runAttempt k)
      let evs := match r.2 with | .accepted es _ _ => es | .rejected es _ => es
      TableSound H ((evs.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
      ((evs.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1) :
    ∀ fuel k s, TableSound H s.table →
      let r := eval H (retryLoopProg runAttempt fuel k)
      TableSound H ((r.2.1.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
      ((r.2.1.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1
  | 0, _, s, hs => by simp [retryLoopProg, eval, hs]
  | fuel + 1, k, s, hs => by
      simp only [retryLoopProg, eval_bind]
      have hk := hstep k s hs
      dsimp only at hk
      cases h : (eval H (runAttempt k)).2 with
      | accepted evs a rep =>
          rw [h] at hk
          simpa [eval] using hk
      | rejected evs a =>
          rw [h] at hk
          obtain ⟨hs1, hlog1⟩ := hk
          have ih := retryLoopProg_log_match node pub H runAttempt hstep fuel (k + 1)
            ((evs.flatMap SEvent.erase).foldl (stepNode node pub) s) hs1
          obtain ⟨hs2, hlog2⟩ := ih
          simp only [eval_bind, eval, List.flatMap_append, List.foldl_append,
            List.append_nil] at hs2 hlog2 ⊢
          exact ⟨hs2, by rw [hlog2, hlog1, List.append_assoc]⟩

theorem retryLoopProg_none_implies_aud_length_eq {Ev Aud Rep : Type}
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut Ev Aud Rep)) :
    ∀ fuel k, (eval H (retryLoopProg runAttempt fuel k)).2.2.2 = none →
      (eval H (retryLoopProg runAttempt fuel k)).2.2.1.length = fuel
  | 0, _, _ => by simp [retryLoopProg, eval]
  | fuel + 1, k, hnone => by
      simp only [retryLoopProg, eval_bind] at hnone ⊢
      cases h : (eval H (runAttempt k)).2 with
      | accepted evs a r => simp [h, eval] at hnone
      | rejected evs a =>
          simp only [h, eval_bind, eval] at hnone ⊢
          have ih := retryLoopProg_none_implies_aud_length_eq H runAttempt fuel (k + 1) hnone
          simp [ih]

theorem retryLoopProg_some_of_not_exhausted {Ev Aud Rep : Type}
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut Ev Aud Rep))
    (hnot : ¬ ((eval H (retryLoopProg runAttempt 8 0)).2.2.1.length = 8 ∧
               (eval H (retryLoopProg runAttempt 8 0)).2.2.2 = none)) :
    ∃ r, (eval H (retryLoopProg runAttempt 8 0)).2.2.2 = some r := by
  cases h : (eval H (retryLoopProg runAttempt 8 0)).2.2.2 with
  | some r => exact ⟨r, rfl⟩
  | none =>
      exfalso
      exact hnot ⟨retryLoopProg_none_implies_aud_length_eq H runAttempt 8 0 h, h⟩

theorem retryLoopProg_some_origin {Ev Aud Rep : Type}
    (H : Bytes → State)
    (runAttempt : Nat → Program Bytes State (AttemptOut Ev Aud Rep)) :
    ∀ fuel k r, (eval H (retryLoopProg runAttempt fuel k)).2.2.2 = some r →
      ∃ j evs a, k ≤ j ∧ j < k + fuel ∧ (eval H (runAttempt j)).2 = .accepted evs a r
  | 0, _, _, h => by simp [retryLoopProg, eval] at h
  | fuel + 1, k, r, h => by
      simp only [retryLoopProg, eval_bind] at h
      cases hk : (eval H (runAttempt k)).2 with
      | accepted evs a r' =>
          simp only [hk, eval, Option.some.injEq] at h
          subst h
          exact ⟨k, evs, a, Nat.le_refl k, by omega, hk⟩
      | rejected evs a =>
          simp only [hk, eval_bind, eval] at h
          obtain ⟨j, evs', a', hge, hlt, hj⟩ := retryLoopProg_some_origin H runAttempt fuel (k + 1) r h
          exact ⟨j, evs', a', by omega, by omega, hj⟩

theorem retryLoopProg_count_eq {Ev Aud Rep : Type}
    (H : Bytes → State)
    (count : List Ev → Nat)
    (hnil : count [] = 0)
    (hadd : ∀ a b, count (a ++ b) = count a + count b)
    (runAttempt : Nat → Program Bytes State (AttemptOut Ev Aud Rep))
    (h1 : ∀ k, match (eval H (runAttempt k)).2 with
      | .accepted evs _ _ => count evs = 1
      | .rejected evs _ => count evs = 1) :
    ∀ fuel k, count (eval H (retryLoopProg runAttempt fuel k)).2.1 =
      (eval H (retryLoopProg runAttempt fuel k)).2.2.1.length
  | 0, _ => by simp [retryLoopProg, eval, hnil]
  | fuel + 1, k => by
      simp only [retryLoopProg, eval_bind]
      have hk := h1 k
      cases h : (eval H (runAttempt k)).2 with
      | accepted evs a r =>
          rw [h] at hk
          simpa [eval] using hk
      | rejected evs a =>
          rw [h] at hk
          have ih := retryLoopProg_count_eq H count hnil hadd runAttempt h1 fuel (k + 1)
          simp only [eval_bind, eval, hadd, List.length_cons, hk, ih]
          omega

/-- Execute one attempt template against `H` using `node`, returning `AttemptOut`. -/
def execAttemptSpec (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (spec : AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :
    Program Bytes State (AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :=
  match spec with
  | .accepted evs a inp =>
      bind (execSEventsNode node pub evs) fun evs' => Program.done (.accepted evs' a inp)
  | .rejected evs a =>
      bind (execSEventsNode node pub evs) fun evs' => Program.done (.rejected evs' a)

/-- Concrete causal 8-attempt provider parameterized by Merkle node layout `node`
(instantiated at `AspisRR.RoundKS23.node` for the release verifier).

Finding F-W15-2 restriction: `AspisRR.Repaired.OwnFrame` has 8 constructors (`leaf`, `node`,
`openingStart`, `start`, `semantic`, `opening`, `challenge`, `advance`) and no constructor
for mask or salt derivation queries, so mask and salt derivation from `coins` is modeled as
deterministic slicing inside `mkAttemptSpec` rather than oracle queries. -/
def honestEventsNodeW16 (node : AspisRR.RoundKS14.Node)
    (mkAttemptSpec : AspisRR.Public → AspisRR.Witness → Bytes →
      Nat → AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input) :
    HonestEvents :=
  fun pub w coins =>
    bind (retryLoopProg (fun k => execAttemptSpec node pub (mkAttemptSpec pub w coins k)) attemptCap 0)
      fun res => Program.done ⟨coins, res.1, res.2.2⟩

/-- All three clauses of `ProviderPropertiesNode node` hold for `honestEventsNodeW16 node`,
including Clause 2 (oracle-log replay agreement at the 66-byte `AspisRR.RoundKS23.node`),
resolving Finding F-W15-1. -/
theorem provider_properties_node_w16 (node : AspisRR.RoundKS14.Node)
    (mkAttemptSpec : AspisRR.Public → AspisRR.Witness → Bytes →
      Nat → AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15) :
    ProviderPropertiesNode node (honestEventsNodeW16 node mkAttemptSpec) (auditW15 decodeAttempt) := by
  intro pub w coins H
  refine ⟨?_, ?_, ?_⟩
  · simp [honestEventsNodeW16, eval_bind, eval]
  · simp only [honestEventsNodeW16, eval_bind, eval, List.append_nil, executeNode, SRun.erase]
    have hstep : ∀ k (s : PVSim.Round23.Acc), TableSound H s.table →
        let r := eval H (execAttemptSpec node pub (mkAttemptSpec pub w coins k))
        let evs := match r.2 with | .accepted es _ _ => es | .rejected es _ => es
        TableSound H ((evs.flatMap SEvent.erase).foldl (stepNode node pub) s).table ∧
        ((evs.flatMap SEvent.erase).foldl (stepNode node pub) s).log = s.log ++ r.1 := by
      intro k s hs
      cases hspec : mkAttemptSpec pub w coins k with
      | accepted evs a inp =>
          simp only [execAttemptSpec, eval_bind, eval, List.append_nil]
          exact execSEventsNode_sound node pub H evs s hs
      | rejected evs a =>
          simp only [execAttemptSpec, eval_bind, eval, List.append_nil]
          exact execSEventsNode_sound node pub H evs s hs
    have h0 : TableSound H (⟨PVSim.Round23.Provenance.empty.history.table, [], [], [], false⟩ : PVSim.Round23.Acc).table :=
      fun _ _ h => nomatch h
    have hlog := (retryLoopProg_log_match node pub H
      (fun k => execAttemptSpec node pub (mkAttemptSpec pub w coins k))
      hstep attemptCap 0
      ⟨PVSim.Round23.Provenance.empty.history.table, [], [], [], false⟩ h0).2
    simpa using hlog
  · exact provider_audit_length_w15 decodeAttempt _

/-- Full `CompletenessWallet` (including `ProviderPropertiesNode AspisRR.RoundKS23.node` Clause 2,
resolving Finding F-W15-1) for the concrete causal 8-attempt provider `honestEventsNodeW16` at
`AspisRR.RoundKS23.node`.

Finding F-W15-2 restriction: `AspisRR.Repaired.OwnFrame` has no constructor for mask or salt
derivation queries, so mask and salt derivation from `coins` is modeled as deterministic slicing
rather than oracle queries. -/
theorem completeness_wallet_ks23
    (D : LiteralByteProtocol.Decoder)
    (mkAttemptSpec : AspisRR.Public → AspisRR.Witness → Bytes →
      Nat → AttemptOut SEvent (CompleteV2.Attempt CompilationW15) Input)
    (byteOutput : ByteOutput)
    (decodeAttempt : AspisRR.Repaired.AttemptPublic → CompleteV2.Attempt CompilationW15)
    (refusing : CompilationW15 → Challenge → Finset Challenge)
    (hOut : ∀ pub w coins H,
      output byteOutput pub (eval H (honestEventsNodeW16 AspisRR.RoundKS23.node mkAttemptSpec pub w coins)).2 =
        (eval H (honestEventsNodeW16 AspisRR.RoundKS23.node mkAttemptSpec pub w coins)).2.result)
    (hOnePrefix : ∀ pub w coins H k,
      match (eval H (execAttemptSpec AspisRR.RoundKS23.node pub (mkAttemptSpec pub w coins k))).2 with
      | .accepted evs _ _ => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length = 1
      | .rejected evs _ => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length = 1)
    (hAcc : ∀ x w pub,
      pub.tag = 2 →
      SemanticPublicWire.parsePublic pub.pubBytes = some x →
      WalletHonest20 x w →
      ∀ H coins k evs a inp,
        k < 8 →
        (eval H (execAttemptSpec AspisRR.RoundKS23.node pub (mkAttemptSpec pub w coins k))).2 =
          .accepted evs a inp →
        Accepts D H inp) :
    CompletenessWallet D (honestEventsNodeW16 AspisRR.RoundKS23.node mkAttemptSpec) byteOutput
      (auditW15 decodeAttempt) refusing := by
  refine ⟨provider_properties_node_w16 AspisRR.RoundKS23.node mkAttemptSpec decodeAttempt, ?_⟩
  intro x w pub htag hpubW hw H coins
  dsimp only
  intro hnotFail
  let runAttempt := fun k => execAttemptSpec AspisRR.RoundKS23.node pub (mkAttemptSpec pub w coins k)
  have hnotCap : ¬ ((auditW15 decodeAttempt
      (eval H (honestEventsNodeW16 AspisRR.RoundKS23.node mkAttemptSpec pub w coins)).2).length = 8 ∧
      (eval H (honestEventsNodeW16 AspisRR.RoundKS23.node mkAttemptSpec pub w coins)).2.result = none) := by
    intro hcap
    exact hnotFail (Or.inr (Or.inr (Or.inr hcap)))
  have hlenEq : (auditW15 decodeAttempt
      (eval H (honestEventsNodeW16 AspisRR.RoundKS23.node mkAttemptSpec pub w coins)).2).length =
      (eval H (retryLoopProg runAttempt attemptCap 0)).2.2.1.length := by
    rw [provider_audit_length_w15]
    simp only [honestEventsNodeW16, eval_bind, eval, SRun.erase]
    exact retryLoopProg_count_eq H
      (fun evs => (PVSim.Round23.attempts (evs.flatMap SEvent.erase)).length)
      (by simp [PVSim.Round23.attempts])
      (fun a b => by simp [PVSim.Round23.attempts, List.flatMap_append, List.filterMap_append, List.length_append])
      runAttempt
      (fun k => by
        have h := hOnePrefix pub w coins H k
        dsimp only [runAttempt]
        cases hk : (eval H (execAttemptSpec AspisRR.RoundKS23.node pub (mkAttemptSpec pub w coins k))).2 <;>
          rw [hk] at h <;> exact h)
      attemptCap 0
  have hnotExh : ¬ ((eval H (retryLoopProg runAttempt 8 0)).2.2.1.length = 8 ∧
      (eval H (retryLoopProg runAttempt 8 0)).2.2.2 = none) := by
    intro ⟨hl, hn⟩
    exact hnotCap ⟨hlenEq.trans hl, by simpa [honestEventsNodeW16, eval_bind, eval, runAttempt, attemptCap] using hn⟩
  obtain ⟨inp, hinp⟩ := retryLoopProg_some_of_not_exhausted H runAttempt hnotExh
  obtain ⟨j, evs, a, _, hjlt, hj⟩ := retryLoopProg_some_origin H runAttempt 8 0 inp hinp
  refine ⟨inp, ?_, hAcc x w pub htag hpubW hw H coins j evs a inp hjlt hj⟩
  unfold Prove_h
  rw [hOut]
  simpa [honestEventsNodeW16, eval_bind, eval, runAttempt, attemptCap] using hinp

/-- Explicit per-attempt refusal probability budget for the quick-check 8-attempt provider
(`prove_for_publication`, `feature = "release-quick"`). Every open term is kept as a named
rational parameter `ε_*`; no numeric value is assumed for any open term. -/
structure RefusalBudgetW15 where
  /-- Proved (model): `1088 / (2^31 - 1)^4` per `(compilation, lam)`; privacy lane `StopBoundExec46`
      gives `4096 * fibre45 / 256^32 ≈ 2^-112` per attempt. -/
  epsPole : ℚ
  /-- Proved (word model): `2^-454` (`QueryScanModelFailure.exhaustion_bound`, `AspisCompleteV2Row8`). -/
  epsRow31 : ℚ
  /-- Proved (state level): `2^-496` (C1/g/pad mask expander exhaustion). -/
  epsMaskExh : ℚ
  /-- OPEN: zero-factor `d` expander exhaustion (needs expander rejection bound + Rust bridge). -/
  epsDExh : ℚ
  /-- Proved (state level, equal parameter): `2^-124`; OPEN: full circle-map collision geometry. -/
  epsEqCircle : ℚ
  /-- Proved (challenge box): `76 / (2^31 - 1)` (`extra_fail_fraction`). -/
  epsExtraMask : ℚ
  /-- Proved (conditional on rank-16 witness + `nativeShiftCopy`): `1760 / (2^31 - 1)` (`early16_fail_fraction`). -/
  epsEarly16 : ℚ
  /-- Proved (conditional on single witness `a₀`): `13770396 / (2^31 - 1)` (`earlySearch_fail_fraction_of_witness`).
      OPEN: concrete Lean witness certificate `scheduledChart (coverageColumn (recOf a₀))`. -/
  epsGuard3 : ℚ
  /-- Proved (rational circle-map non-pole): `9952 / (2^31 - 1)` (`traceGuard_joint_fail_fraction_9952`). -/
  epsTraceRat : ℚ
  /-- OPEN: `Pr_Q[¬ HasRatWitness Q]` (needs `QueryOnto(Q)` counting + per-`Q` non-pole witness). -/
  epsTraceQ : ℚ
  /-- OPEN: `guard4::check` (`G4a, G4b, G4d, G4e` degree bounds + witnesses). -/
  epsGuard4 : ℚ
  /-- Proved (state level): `2^-61` (`NonDegenerateCheck`: `kappa.c1 ≠ 0 ∧ alpha0.c1 ≠ 0`). -/
  epsQuickCheck : ℚ
  /-- OPEN: sequential-to-independent attempt transport (`approx_model46` off `BadT38`). -/
  epsSeq : ℚ

/-- Total per-attempt refusal probability upper bound (sum of all 12 named terms). -/
def RefusalBudgetW15.perAttempt (b : RefusalBudgetW15) : ℚ :=
  b.epsPole + b.epsRow31 + b.epsMaskExh + b.epsDExh + b.epsEqCircle +
  b.epsExtraMask + b.epsEarly16 + b.epsGuard3 + b.epsTraceRat +
  b.epsTraceQ + b.epsGuard4 + b.epsQuickCheck

/-- 8-attempt cap-exhaustion upper bound: `(perAttempt b)^8 + epsSeq`. -/
def RefusalBudgetW15.cap8Bound (b : RefusalBudgetW15) : ℚ :=
  (b.perAttempt) ^ 8 + b.epsSeq

/-- Monotonicity of the 8-attempt cap bound when actual per-attempt refusal mass `ρ ≤ b.perAttempt`. -/
theorem cap8_bound_mono (b : RefusalBudgetW15) (ρ : ℚ)
    (hρ : 0 ≤ ρ) (hle : ρ ≤ b.perAttempt) :
    ρ ^ 8 + b.epsSeq ≤ b.cap8Bound := by
  unfold RefusalBudgetW15.cap8Bound
  have hpow : ρ ^ 8 ≤ b.perAttempt ^ 8 := pow_le_pow_left₀ hρ hle 8
  linarith

#print axioms retryLoop_aud_length_le
#print axioms retryLoop_aud_ne_nil
#print axioms retryLoop_none_implies_aud_length_eq
#print axioms retryLoop_some_of_not_exhausted
#print axioms retryLoop_some_origin
#print axioms retryLoop_count_eq
#print axioms provider_coins_w15
#print axioms provider_audit_length_w15
#print axioms completeness_wallet_of_retry8
#print axioms provider_properties_node_w16
#print axioms completeness_wallet_ks23
#print axioms separated_node_ne_old_node
#print axioms output_erase_invariant
#print axioms cap8_bound_mono

end AspisRefine.HonestProviderW15
end
