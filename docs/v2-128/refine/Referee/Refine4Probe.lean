import fwd8.Withdrawal8
import fwd8.Interleave8
import GeomDec.NonVacuity

/-!
Independent referee probes for the V2 forward verifier refinement repair
(`docs/v2-128/REFINE8.md` and `docs/v2-128/refine/fwd8/*`, answering `REFEREE-REFINE-3.md`).

Probes verified in a clean Lean 4.36.0-rc2 environment against the pinned `V2-PIN-1`
`AspisV2/Funs.lean` (`d43f8547...`) and 9-definition `library4.py` `FunsExternal.lean`:

1. **Dependency-cone audit (Check 1)**:
   - Programmatically traverses all constants reachable from `adaptive_failure_bound`,
     `interleaved_failure_bound`, `forward_failure_bound`, `emitted_accepts_v8_library4`,
     `v2_ordered_scaled_online_byteOracle`, and `withdrawal_failure_bound`.
   - Verifies that `v2Geometry`, `v2Codes`, `v2ScaledLayout`, `v2EquivFDec`, and `v2PackingDec`
     are used, that `QueryOrderAligned`, `GeometryLineMatch`, `LayoutOpeningMatch`,
     `TraceConditions`, `emitted_accepts_v2`, `Geom.v2_online_byteOracle`, `Geom.v2EquivF`,
     `Geom.v2Packing`, and `RO.fill` are absent, and prints every direct parent of
     `Geom.v2Layout` in the cone (confirming it enters solely through `v2ScaledLayout`'s
     path-length/injectivity proof fields, never through `c1`/`c2`/`fold`/`RO.fill`).
   - Verifies strict canonical leaf decoding (`decodeC1LeafStrict`, `decodeC2LeafStrict`,
     `decodeFoldLeafStrict`) and non-canonical/tag/length rejection, plus strict separation
     between `v2ScaledLayout` and unscaled `Geom.v2Layout` on real V2 data.
2. **Ordered model equivalence & `QueryOrderAligned` elimination (Check 2)**:
   - `probe_orderedAccept_iff_accept_at_index`: proves `OrderedAccept D A m T w (IOP.index D m w) ↔ Accept D A m T w`.
   - `probe_ordered_accepts_unsorted_realOrd`: confirms `realOrd` is injective and unsorted
     (`realOrd 1 = 1910237 > 357376 = realOrd 2`), and that `scanTupleOf` retains exact draw order.
   - `probe_ordered_bound_matches_refereed`: confirms identical bound shape and constants
     `Q * (RO.factor * readLimit) + J Q` against `GeomDec.v2_scaled_online_byteOracle`.
3. **Adaptive `byteRun` schedules without trace cleanliness or leaf injectivity (Check 3)**:
   - Constructs an explicit stateful adversarial caller `advScheduleUser` combining pre-queries,
     interleaved junk queries, repeated identical keys, and trailing rejected/malformed suffixes.
   - `probe_adv_schedule_consistent_and_cached`: proves `byteRun` preserves key consistency and
     caches repeated keys on `advScheduleUser`, and that trailing rejected suffixes preserve both
     `Sublist` and `recordedHandler` lookup values.
   - `probe_cached_out_of_order_adaptive_vs_interleaved`: proves a concrete separation where a
     pre-queried key reused out of chronological order breaks `InterleavedFailure`'s `Sublist`
     requirement while remaining covered by `AdaptiveFailure` (`recordedHandler z`).
   - `probe_dirty_colliding_trace_in_domain`: demonstrates that a colliding tape `y` where two
     distinct leaves receive the same 256-bit digest falsifies `LeafInjective` yet lies inside
     the probability space of `adaptive_failure_bound` and `interleaved_failure_bound` (no
     `TraceConditions`, `LeafInjective`, or `Clean` hypothesis).
4. **Full statements, hypotheses, non-vacuity, and `Q = 2^96` bound (Check 4)**:
   - Prints and echoes the exact full signatures of `adaptive_failure_bound` and
     `interleaved_failure_bound` (only `ExactReservations` and `BCH25_Theorem_4_6 G` as
     propositional premises).
   - `probe_caller_hypotheses_jointly_sat`: witnesses `Payment.validate`, `publicBytes` length
     `2037`, and `StatementMatch` jointly on realistic non-zero V2 withdrawal data.
   - `probe_adaptive_and_interleaved_at_2_96`: proves
     `2^(-38) < 2^96 * (RO.factor * readLimit) + J (2^96) < 2^(-37)` and instantiates both
     `adaptive_failure_bound` and `interleaved_failure_bound` at `Q = 2^96`.
5. **Fixture theorem audit (Check 5)**:
   - `probe_withdrawal_order_unconditional`: verifies that `withdrawal_order` forces
     `lines = realOrd` unconditionally from the 65,372-byte fixture and its 420-byte hint tail,
     without assuming verifier acceptance.
6. **Axiom audit (Check 6)**:
   - Prints axioms of every headline theorem in `fwd8/*` and every probe in this file.
-/

open Lean Finset Polynomial
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Refine.Referee4

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec V2.Sound.GeomDec.NonVacuity
open V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8

local notation "m" => Record.excluded

/-! ### Check 1: Dependency-cone audit, `v2ScaledLayout`, and strict decoders -/

private partial def collectCone (n : Name) : StateT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let env ← getEnv
  if let some ci := env.find? n then
    for c in ci.type.getUsedConstants do
      collectCone c
    if let some v := ci.value? true then
      for c in v.getUsedConstants do
        collectCone c

-- Audit the full transitive constant dependency cone of every headline theorem in `fwd8/*`.
run_cmd do
  let soundnessTargets : List Name := [
    ``V2.Refine.Fwd8.adaptive_failure_bound,
    ``V2.Refine.Fwd8.interleaved_failure_bound,
    ``V2.Refine.Fwd8.forward_failure_bound,
    ``V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle,
    ``V2.Refine.Fwd8.withdrawal_failure_bound
  ]
  let acceptTargets : List Name := [
    ``V2.Refine.Fwd8.emitted_accepts_v8_library4
  ]
  let reqBase : List Name := [
    ``V2.Sound.Geom.v2Geometry,
    ``V2.Sound.GeomDec.v2ScaledLayout,
    ``V2.Sound.GeomDec.v2EquivFDec,
    ``V2.Sound.GeomDec.v2PackingDec
  ]
  let reqSound : List Name := ``V2.Sound.Geom.v2Codes :: reqBase
  let forbidden : List Name := [
    ``V2.Refine.OnlineProof.QueryOrderAligned,
    ``V2.Refine.OnlineProof.GeometryLineMatch,
    ``V2.Refine.OnlineProof.LayoutOpeningMatch,
    ``V2.Refine.OnlineProof.TraceConditions,
    ``V2.Refine.OnlineProof.emitted_accepts_v2,
    ``V2.Sound.Geom.v2_online_byteOracle,
    ``V2.Sound.Geom.v2EquivF,
    ``V2.Sound.Geom.v2Packing,
    ``V2.Sound.RO.fill
  ]
  let env ← getEnv
  let auditTarget (t : Name) (reqs : List Name) : Elab.Command.CommandElabM Unit := do
    let (_, cone) ← Lean.Elab.Command.liftCoreM <| (collectCone t).run {}
    for req in reqs do
      if !cone.contains req then
        throwError "CONE AUDIT FAIL: {t} missing required constant {req}"
    for bad in forbidden do
      if cone.contains bad then
        throwError "CONE AUDIT FAIL: {t} unexpectedly depends on forbidden constant {bad}"
    let mut v2LayoutParents : List Name := []
    for n in cone.toList do
      if let some ci := env.find? n then
        let mut uses := ci.type.getUsedConstants.contains ``V2.Sound.Geom.v2Layout
        if let some v := ci.value? true then
          uses := uses || v.getUsedConstants.contains ``V2.Sound.Geom.v2Layout
        if uses then
          v2LayoutParents := n :: v2LayoutParents
    logInfo m!"CONE OK {t} (total={cone.size}): direct parents of Geom.v2Layout = {v2LayoutParents}"
  for t in soundnessTargets do auditTarget t reqSound
  for t in acceptTargets do auditTarget t reqBase

/-- Verify that `v2ScaledLayout` strictly differs from unscaled `Geom.v2Layout` on a real
canonical C1 leaf, cancels `(1 + t^2)^512` against `v2Geometry.inv₀`, and that `parseProof`
(inside `orderedScaledOnlineAccepted` / `ExtractsAt`) enforces strict canonical leaf decoding
on all 21 openings while rejecting non-canonical limbs, wrong lengths, and wrong tags. -/
theorem probe_scaled_layout_and_strict_decoders :
    (v2ScaledLayout.c1 (0, 0) realC1Leaf 0).1 0 ≠ (Geom.v2Layout.c1 realC1Leaf 0).1 0 ∧
    (decodeC1LeafStrict realC1Leaf).isSome = true ∧
    decodeC1LeafStrict [] = none ∧
    decodeC2LeafStrict [] = none ∧
    decodeFoldLeafStrict [] = none ∧
    decodeM31Strict (le32Nat V2.Sound.p) 0 = none ∧
    (∀ (T : Messages M F G) (leaves : Leaves Bytes) (w : Coins v2Geometry m) (k : Lane) (u : Line₁),
      IOP.U v2Geometry m (scaledFill v2ScaledLayout T leaves) w k u =
        circleInvMap u (fun s => rawBword leaves w (u, s)) k) ∧
    (∀ {Q : ℕ} {t : Exchange.Trace} {b : Script Q} {x claims pubBytes : Bytes}
        {stops : Stops} {z : Digest},
      parseProof t b x claims stops pubBytes = some z →
      ∀ j : Fin 21,
        (decodeC1LeafStrict (openingsAt x j).1).isSome ∧
        (decodeC2LeafStrict (openingsAt x j).2.1).isSome ∧
        (decodeFoldLeafStrict (openingsAt x j).2.2).isSome) := by
  refine ⟨nonvacuity_scaled_wire_leaves.2.2.2.2, nonvacuity_scaled_wire_leaves.1,
    decodeC1LeafStrict_reject_len (by decide),
    decodeC2LeafStrict_reject_len (by decide),
    decodeFoldLeafStrict_reject_len (by decide),
    decodeM31Strict_reject_noncanonical (le32Nat V2.Sound.p) 0
      (by rw [u32Le_le32Nat (by unfold V2.Sound.p; norm_num)]),
    v2ScaledLayout_U_eq_circleInvMap,
    fun ok j => parseProof_strict_openings ok j⟩

/-! ### Check 2: `QueryOrderAligned` elimination and ordered-model equivalence -/

/-- When `ord` happens to equal the noncomputable `enumSet` ordering `IOP.index D m w`,
`OrderedAccept` is logically equivalent to `IOP.Accept` field-for-field. -/
theorem probe_orderedAccept_iff_accept_at_index
    {B E K : Type} [Field B] [Field E] [Field K] [Fintype E] [Fintype K]
    (D : Geometry B E K) (A : Air E K) (m' : Finset E) [Nonempty (Outside m')]
    (T : Messages B E K) (w : Coins D m') :
    OrderedAccept D A m' T w (IOP.index D m' w) ↔ IOP.Accept D A m' T w := by
  constructor
  · intro h
    exact ⟨h.semantic, h.distinct, h.first, h.second, h.check, h.final⟩
  · intro h
    exact ⟨h.semantic, h.distinct, h.first, h.second, h.check, h.final⟩

/-- `realOrd` (the real pinned `SPL-withdrawal-fee37` scan order) is injective and strictly
unsorted (`1910237 > 357376`), and `scanTupleOf` preserves it without applying `enumSet`. -/
theorem probe_ordered_accepts_unsorted_realOrd :
    Function.Injective realOrd ∧
    ¬ StrictMono (fun i : Fin 21 => (Exchange.line (realOrd i)).val) ∧
    (Exchange.line (realOrd 1)).val = 1910237 ∧
    (Exchange.line (realOrd 2)).val = 357376 ∧
    (∀ y : Fin 64 → Line₁, (∀ i : Fin 21, y ⟨i.val, by omega⟩ = realOrd i) →
      scanTupleOf y = realOrd) := by
  refine ⟨realOrd_injective, realOrd_not_sorted, ?_, ?_, scanTupleOf_real⟩
  · simp [realOrd, realIndex, realList]
  · simp [realOrd, realIndex, realList]

/-- The ordered scaled model has the exact same bound shape and constants as the refereed
`GeomDec.v2_scaled_online_byteOracle` theorem. -/
theorem probe_ordered_bound_matches_refereed
    (p : Payment.Public) (env : Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y => orderedScaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan Q (byteRun u Q [] y)) ≤ Q * (RO.factor * readLimit) + J Q ∧
    prob (V2.Sound.event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan Q (byteRun u Q [] y)) ≤ Q * (RO.factor * readLimit) + J Q ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  have h1 := v2_ordered_scaled_online_byteOracle p env u bch Q
  have h2 := v2_scaled_online_byteOracle p env u bch Q
  exact ⟨h1.1, h2.1, h1.2.1, h1.2.2⟩

/-! ### Check 3: Adversarial `byteRun` schedules (interleaving, duplicates, suffixes, collisions) -/

/-- Explicit adversarial byte-oracle caller executing:
- step 0: pre-interleaved query `advKeyA`
- step 1: adaptive interleaving junk query depending on the first oracle digest `d`
- step 2: second target key `advKeyB`
- step 3: repeated duplicate query of `advKeyA` (tests caching of repeated keys)
- step 4: malformed / rejected suffix query (`advKeyRej`) appended after accepted calls
- step 5+: further adaptive trailing rejected-attempt queries depending on the trace head. -/
def advKeyA : Bytes := [0x10, 0x71, 0x01, 0x02]
def advKeyB : Bytes := [0x10, 0xf1, 0x03, 0x04]
def advKeyRej : Bytes := [0xff, 0x00, 0x01]

def advScheduleUser : Exchange.User := fun _ tr =>
  match tr.length with
  | 0 => advKeyA
  | 1 => match tr with
         | (_, d) :: _ => [0xaa] ++ octets d
         | [] => [0xaa]
  | 2 => advKeyB
  | 3 => advKeyA
  | 4 => advKeyRej
  | n => match tr with
         | (_, d) :: _ => [0xee, n.toUInt8] ++ octets d
         | [] => [0xee, n.toUInt8]

/-- On `advScheduleUser` with `Q = 6` queries (pre-query, adaptive interleaving junk, target,
repeated duplicate key, and two trailing rejected-suffix queries):
1. `byteRun` has length 6 and is key-consistent.
2. The repeated query `advKeyA` at step 3 receives the exact cached digest `y 0` from step 0,
   ignoring the fresh tape word `y 3`.
3. `recordedHandler z` returns `fromDigest (y 0)` for `advKeyA` and `fromDigest (y 2)` for `advKeyB`,
   completely unaffected by the trailing rejected suffix at steps 4–5.
4. `[(advKeyB, y 2), (advKeyA, y 0)]` embeds as a chronological `Sublist` of `z` (newest-first). -/
theorem probe_adv_schedule_consistent_and_cached (y : Words 6) :
    let z := byteRun advScheduleUser 6 [] y
    z.length = 6 ∧
    TraceConsistent z ∧
    (advKeyA, y 0) ∈ z ∧
    (advKeyB, y 2) ∈ z ∧
    (∀ d, (advKeyA, d) ∈ z → d = y 0) ∧
    (∀ (k : Bytes), k ∉ z.map Prod.fst → z.lookup k = none) ∧
    z.lookup advKeyA = some (y 0) ∧
    z.lookup advKeyB = some (y 2) ∧
    ([(advKeyB, y 2), (advKeyA, y 0)]).Sublist z := by
  intro z
  have hlen : z.length = 6 := byteRun_length advScheduleUser 6 y
  have hcons : TraceConsistent z := byteRun_consistent advScheduleUser 6 y
  let k1 : Bytes := [0xaa] ++ octets (y 0)
  have hk1_len : k1.length = 33 := by simp [k1, octets]
  have hk1_ne_A : k1 ≠ advKeyA := fun h => by
    have hl := congrArg List.length h; rw [hk1_len] at hl; simp [advKeyA] at hl
  have hkB_ne_1 : advKeyB ≠ k1 := fun h => by
    have hl := congrArg List.length h; rw [hk1_len] at hl; simp [advKeyB] at hl
  have hkB_ne_A : advKeyB ≠ advKeyA := by decide
  let t1 : Exchange.Trace := [(advKeyA, y 0)]
  let t2 : Exchange.Trace := (k1, y 1) :: t1
  let t3 : Exchange.Trace := (advKeyB, y 2) :: t2
  let t4 : Exchange.Trace := (advKeyA, y 0) :: t3
  let d4 : Digest := (t4.lookup advKeyRej).getD (y 4)
  let t5 : Exchange.Trace := (advKeyRej, d4) :: t4
  let k5 : Bytes := [0xee, (5 : ℕ).toUInt8] ++ octets d4
  let d5 : Digest := (t5.lookup k5).getD (y 5)
  let t6 : Exchange.Trace := (k5, d5) :: t5
  have hlu1 : t1.lookup k1 = none := by
    simp [t1, List.lookup_cons, beq_false_of_ne hk1_ne_A]
  have hlu2 : t2.lookup advKeyB = none := by
    simp [t2, t1, List.lookup_cons, beq_false_of_ne hkB_ne_1, beq_false_of_ne hkB_ne_A]
  have hlu3 : t3.lookup advKeyA = some (y 0) := by
    simp [t3, t2, t1, List.lookup_cons, beq_false_of_ne hkB_ne_A.symm,
      beq_false_of_ne hk1_ne_A.symm]
  have hstep0 : advScheduleUser 5 [] = advKeyA := rfl
  have hstep1 : advScheduleUser 4 t1 = k1 := rfl
  have hstep2 : advScheduleUser 3 t2 = advKeyB := rfl
  have hstep3 : advScheduleUser 2 t3 = advKeyA := rfl
  have hstep4 : advScheduleUser 1 t4 = advKeyRej := rfl
  have hstep5 : advScheduleUser 0 t5 = k5 := rfl
  have hz : z = t6 := by
    change byteRun advScheduleUser 6 [] y = t6
    rw [byteRun, hstep0, List.lookup_nil, Option.getD_none]
    change byteRun advScheduleUser 5 t1 (Fin.tail y) = t6
    rw [byteRun, hstep1, hlu1, Option.getD_none]
    change byteRun advScheduleUser 4 t2 (Fin.tail (Fin.tail y)) = t6
    rw [byteRun, hstep2, hlu2, Option.getD_none]
    change byteRun advScheduleUser 3 t3 (Fin.tail (Fin.tail (Fin.tail y))) = t6
    rw [byteRun, hstep3, hlu3, Option.getD_some]
    change byteRun advScheduleUser 2 t4 (Fin.tail (Fin.tail (Fin.tail (Fin.tail y)))) = t6
    rw [byteRun, hstep4]
    change byteRun advScheduleUser 1 t5 (Fin.tail (Fin.tail (Fin.tail (Fin.tail (Fin.tail y))))) = t6
    rw [byteRun, hstep5]
    rfl
  have hmemA : (advKeyA, y 0) ∈ z := by rw [hz]; simp [t6, t5, t4]
  have hmemB : (advKeyB, y 2) ∈ z := by rw [hz]; simp [t6, t5, t4, t3]
  have hsub : ([(advKeyB, y 2), (advKeyA, y 0)]).Sublist z := by
    rw [hz]
    refine List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ ?_))
    refine List.Sublist.cons_cons _ (List.Sublist.cons _ ?_)
    exact List.Sublist.cons_cons _ List.Sublist.slnil
  refine ⟨hlen, hcons, hmemA, hmemB, fun d hd => hcons hd hmemA, ?_,
    lookup_eq_some_of_mem_consistent hcons hmemA,
    lookup_eq_some_of_mem_consistent hcons hmemB, hsub⟩
  · intro k hk
    rw [List.lookup_eq_none_iff]
    intro p hp
    exact bne_iff_ne.mpr fun heq => hk (List.mem_map.mpr ⟨p, hp, heq.symm⟩)

/-- Separation between `AdaptiveFailure` (`recordedHandler z`) and `InterleavedFailure`
(`Sublist`): if the attacker pre-queries `advKeyB` at step 0 and `advKeyA` at step 1, then
`[(advKeyB, dB), (advKeyA, dA)]` (newest-first for a verifier calling `advKeyA` then `advKeyB`)
is NOT a `Sublist` of `z = [(advKeyA, dA), (advKeyB, dB)]`, yet `recordedHandler z` still serves
both cached answers identically (and `AdaptiveFailure` covers this out-of-order cache reuse). -/
theorem probe_cached_out_of_order_adaptive_vs_interleaved (dA dB : Digest) :
    let z : Exchange.Trace := [(advKeyA, dA), (advKeyB, dB)]
    ¬ ([(advKeyB, dB), (advKeyA, dA)]).Sublist z ∧
    z.lookup advKeyA = some dA ∧
    z.lookup advKeyB = some dB := by
  intro z
  have hne : advKeyA ≠ advKeyB := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro hsub
    have hsub' : ([(advKeyB, dB), (advKeyA, dA)]).Sublist [(advKeyA, dA), (advKeyB, dB)] := hsub
    cases hsub' with
    | cons _ h1 =>
      have hle := h1.length_le
      simp at hle
  · simp [z]
  · change List.lookup advKeyB [(advKeyA, dA), (advKeyB, dB)] = some dB
    rw [List.lookup_cons, beq_false_of_ne hne.symm, List.lookup_cons, beq_self_eq_true]

/-- A concrete colliding tape `y` where two distinct C1 leaves hash to the exact same digest
falsifies `LeafInjective` on `byteRun`, yet `adaptive_failure_bound` and
`interleaved_failure_bound` apply to this caller with NO `TraceConditions`, `LeafInjective`,
or `Clean` hypothesis (collision mass is accounted for inside `J Q`). -/
def collidingLeafUser : Exchange.User := fun _ tr =>
  if tr.length = 0 then realC1Leaf
  else [0x10, 0x71] ++ List.replicate 544 0

theorem probe_dirty_colliding_trace_in_domain (d : Digest) (pay : Payment.Public)
    (hRes : ExactReservations) (bch : BCH25_Theorem_4_6 G) :
    let y : Words 2 := fun _ => d
    let z := byteRun collidingLeafUser 2 [] y
    ¬ LeafInjective z ∧
    prob (V2.Sound.event fun w => AdaptiveFailure pay 2 (byteRun collidingLeafUser 2 [] w)) ≤
      2 * (RO.factor * readLimit) + J 2 ∧
    prob (V2.Sound.event fun w => InterleavedFailure pay 2 (byteRun collidingLeafUser 2 [] w)) ≤
      2 * (RO.factor * readLimit) + J 2 := by
  intro y z
  let zeroC1 : Bytes := [0x10, 0x71] ++ List.replicate 544 0
  have hne : zeroC1 ≠ realC1Leaf := by
    intro h
    have hval := congrArg (fun bs : Bytes => (v2ScaledLayout.c1 (0, 0) bs 0).1 0) h
    have hz0 : (v2ScaledLayout.c1 (0, 0) zeroC1 0).1 0 = 0 := by
      change dFactor (0, 0) 0 * (Exchange.Payload.word zeroC1 2 : M) = 0
      have hw : Exchange.Payload.word zeroC1 2 = 0 := by
        unfold Exchange.Payload.word zeroC1
        simp
      rw [hw, Nat.cast_zero, mul_zero]
    have hr0 : (v2ScaledLayout.c1 (0, 0) realC1Leaf 0).1 0 ≠ 0 := by
      intro hzero
      have hdiff := nonvacuity_scaled_wire_leaves.2.2.2.2
      have hfac := dFactor_ne_zero (0, 0) 0
      have hraw : (Geom.v2Layout.c1 realC1Leaf 0).1 0 = 0 := by
        have hmul : dFactor (0, 0) 0 * (Geom.v2Layout.c1 realC1Leaf 0).1 0 = 0 := hzero
        exact (mul_eq_zero.mp hmul).resolve_left hfac
      exact hdiff (hzero.trans hraw.symm)
    exact hr0 (hval.symm.trans hz0)
  have hleaf1 : Exchange.leaf realC1Leaf := by
    left
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp nonvacuity_scaled_wire_leaves.1
    unfold decodeC1LeafStrict at hv
    split at hv
    · rename_i hc; exact ⟨hc.1, hc.2.1⟩
    · cases hv
  have hleaf2 : Exchange.leaf zeroC1 := by
    left; exact ⟨by simp [zeroC1], rfl⟩
  have hnot_inj : ¬ LeafInjective z := by
    intro hinj
    have hz : z = [(zeroC1, d), (realC1Leaf, d)] := by
      change byteRun collidingLeafUser 2 [] y = _
      rw [byteRun]
      have hs0 : collidingLeafUser 1 [] = realC1Leaf := rfl
      rw [hs0, List.lookup_nil, Option.getD_none]
      change byteRun collidingLeafUser 1 [(realC1Leaf, d)] (Fin.tail y) = _
      rw [byteRun]
      have hs1 : collidingLeafUser 0 [(realC1Leaf, d)] = zeroC1 := rfl
      rw [hs1, List.lookup_cons, beq_false_of_ne hne, List.lookup_nil, Option.getD_none]
      rfl
    have hm1 : (realC1Leaf, d) ∈ z := by rw [hz]; simp
    have hm2 : (zeroC1, d) ∈ z := by rw [hz]; simp
    exact hne (hinj hm2 hm1 hleaf2 hleaf1)
  exact ⟨hnot_inj,
    adaptive_failure_bound pay hRes collidingLeafUser bch 2,
    interleaved_failure_bound pay hRes collidingLeafUser bch 2⟩

/-! ### Check 4: Full statements, hypotheses, non-vacuity, and `Q = 2^96` numerics -/

#check @V2.Refine.Fwd8.adaptive_failure_bound
#check @V2.Refine.Fwd8.interleaved_failure_bound
#check @V2.Refine.Fwd8.forward_failure_bound
#check @V2.Refine.Fwd8.emitted_accepts_v8_library4

/-- Exact full signature echo of `adaptive_failure_bound`. -/
theorem probe_adaptive_failure_bound_sig :
    ∀ (pay : Payment.Public),
      ExactReservations →
      ∀ (u : Exchange.User),
        BCH25_Theorem_4_6 G →
        ∀ (Q : ℕ),
          prob (V2.Sound.event fun y => AdaptiveFailure pay Q (byteRun u Q [] y)) ≤
            Q * (RO.factor * readLimit) + J Q :=
  @adaptive_failure_bound

/-- Exact full signature echo of `interleaved_failure_bound`. -/
theorem probe_interleaved_failure_bound_sig :
    ∀ (pay : Payment.Public),
      ExactReservations →
      ∀ (u : Exchange.User),
        BCH25_Theorem_4_6 G →
        ∀ (Q : ℕ),
          prob (V2.Sound.event fun y => InterleavedFailure pay Q (byteRun u Q [] y)) ≤
            Q * (RO.factor * readLimit) + J Q :=
  @interleaved_failure_bound

/-- Concrete `Q = 2^96` specialisation of both `adaptive_failure_bound` and
`interleaved_failure_bound`, plus a tight proved rational bracket
`1 / 2^38 < 2^96 * (RO.factor * readLimit) + J (2^96) < 1 / 2^37`. -/
theorem probe_adaptive_and_interleaved_at_2_96
    (pay : Payment.Public) (hRes : ExactReservations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y => AdaptiveFailure pay (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 ∧
    prob (V2.Sound.event fun y => InterleavedFailure pay (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 ∧
    1 / (2 : ℚ) ^ 38 < ((2 ^ 96 : ℕ) : ℚ) * (RO.factor * readLimit) + J (2 ^ 96) ∧
    ((2 ^ 96 : ℕ) : ℚ) * (RO.factor * readLimit) + J (2 ^ 96) < 1 / (2 : ℚ) ^ 37 := by
  have hup : ((2 ^ 96 : ℕ) : ℚ) * (RO.factor * readLimit) + J (2 ^ 96) < 1 / (2 : ℚ) ^ 37 :=
    v2_bound_at_2_96
  have hfac1 : (1 : ℚ) ≤ RO.factor := by
    unfold RO.factor
    exact le_trans (le_max_left 1 _) (le_max_left _ _)
  have hJnn : (0 : ℚ) ≤ J (2 ^ 96) := by
    unfold J; positivity
  have hlo : 1 / (2 : ℚ) ^ 38 < ((2 ^ 96 : ℕ) : ℚ) * (RO.factor * readLimit) + J (2 ^ 96) := by
    have hrl : 1 / (2 : ℚ) ^ 38 < ((2 ^ 96 : ℕ) : ℚ) * readLimit := by
      unfold readLimit unit133
      norm_num
    have hmul : ((2 ^ 96 : ℕ) : ℚ) * readLimit ≤ ((2 ^ 96 : ℕ) : ℚ) * (RO.factor * readLimit) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by unfold readLimit unit133; positivity) hfac1)
        (Nat.cast_nonneg _)
    exact lt_of_lt_of_le hrl (le_trans hmul (le_add_of_nonneg_right hJnn))
  exact ⟨(adaptive_failure_bound pay hRes u bch (2 ^ 96)).trans_lt hup,
    (interleaved_failure_bound pay hRes u bch (2 ^ 96)).trans_lt hup, hlo, hup⟩

/-- Joint satisfiability of the real caller-input predicates (`Payment.validate`, `publicBytes`
length = 2037, and `StatementMatch`) on non-trivial V2 withdrawal data (`realWithdrawal`). -/
theorem probe_caller_hypotheses_jointly_sat :
    Payment.validate realWithdrawal = some realWithdrawal.toStatement ∧
    (publicBytes realWithdrawal realEnvelope).length = 2037 ∧
    (∃ (pub : PairForestTerminalStatement24),
      StatementMatch pub realWithdrawal.toStatement) := by
  refine ⟨realWithdrawal_valid, realPublicBytes_length, ?_⟩
  have hp_lt : V2.Sound.p < 2 ^ 32 := by decide
  have toU32 : ∀ (d : Payment.Digest),
      ∃ a : Array aspis_core.field.M31 10#usize, DigestM31Match a d := fun d => by
    refine ⟨Array.make 10#usize (List.ofFn fun k : Fin 10 =>
        UScalar.ofNatCore (d k).val (lt_trans (ZMod.val_lt (d k)) hp_lt))
      (by simp), fun k => ?_⟩
    refine ⟨UScalar.ofNatCore (d k).val (lt_trans (ZMod.val_lt (d k)) hp_lt), ?_, ?_, ?_⟩
    · rw [Array.make_val, List.getElem?_ofFn, dite_eq_left k.isLt]
    · exact ZMod.val_lt (d k)
    · simp [absM31]
  let st := realWithdrawal.toStatement
  obtain ⟨rAnc, hrAnc⟩ := toU32 st.anchor
  obtain ⟨rNull, hrNull⟩ := toU32 st.nullifier
  obtain ⟨rChg, hrChg⟩ := toU32 st.change
  obtain ⟨rNxt, hrNxt⟩ := toU32 st.nextRoot
  have toFront : ∀ (f : ℕ → Payment.Digest),
      ∃ a : Array (Array aspis_core.field.M31 10#usize) 20#usize,
        ∀ j : Fin 20, ∃ dj, a.val[j.val]? = some dj ∧ DigestM31Match dj (f j.val) := fun f => by
    choose g hg using fun j : Fin 20 => toU32 (f j.val)
    refine ⟨Array.make 20#usize (List.ofFn g) (by simp), fun j => ?_⟩
    exact ⟨g j, by rw [Array.make_val, List.getElem?_ofFn, dite_eq_left j.isLt], hg j⟩
  obtain ⟨fCur, hfCur⟩ := toFront st.frontier
  obtain ⟨fNxt, hfNxt⟩ := toFront st.after
  let z32 : Array U8 32#usize := Array.repeat 32#usize 0#u8
  let snap : PairLiveSnapshot24 := {
    pool := z32, deployment_domain := z32, sequence := 0#u64, next_pair_index := 0#u64,
    current_root := rAnc, frontier := fCur
  }
  let after : PairVerifiedAfterstate24 := {
    next_pair_index := 1#u64, next_root := rNxt, next_frontier := fNxt
  }
  let tr : PairLatePublicStatement24 := {
    live_snapshot := snap, candidate_afterstate := after, output_lane := 0#u8, checkpoint_sequence := 0#u64
  }
  let wd : WithdrawalPublic24 := {
    pool := z32, deployment_domain := z32, anchor_sequence := 42#u64,
    anchor_root := rAnc, nullifier := rNull, asset_id := 1#u32,
    amount := 1000000#u32, destination_token_account := z32,
    change_commitment := rChg, fee_amount := 37#u32,
    fee_payout_token_account := z32, delivery_digest := z32
  }
  let pub : PairForestTerminalStatement24 := { payment := .Withdrawal wd, transition := tr }
  refine ⟨pub, ?_⟩
  exact {
    payment_variant := ⟨rfl,
      by change (1#u32).val < V2.Sound.p; unfold V2.Sound.p; norm_num, by simp [absM31, wd, realWithdrawal],
      by change (37#u32).val < V2.Sound.p; unfold V2.Sound.p; norm_num, by simp [absM31, wd, realWithdrawal],
      by change (1000000#u32).val < V2.Sound.p; unfold V2.Sound.p; norm_num, by simp [absM31, wd, realWithdrawal],
      hrAnc, hrNull, hrChg⟩
    append_index := rfl
    next_root := hrNxt
    frontier := hfCur
    after := hfNxt
  }

/-! ### Check 5: Fixture theorem audit (`Withdrawal8.lean`) -/

#check @V2.Refine.Fwd8.withdrawal_order
#check @V2.Refine.Fwd8.forward_extracts_real
#check @V2.Refine.Fwd8.withdrawal_failure_bound

/-- `withdrawal_order` forces the exact unsorted scan order `realOrd` directly from the 65,372
bytes of `SPL-withdrawal-fee37.bin` (and its 420-byte inverse-hint tail), without assuming
verifier acceptance. -/
theorem probe_withdrawal_order_unconditional :
    proofBytes37.length = 65372 ∧
    proofHints.length = 420 ∧
    (∀ j : Fin 21, checkRow j = true) ∧
    (∀ lines : Fin 21 → Line₁, hints (bytes withdrawal37.val) lines → lines = realOrd) :=
  ⟨withdrawal_size, tail_size, check_rows, fun _ h => withdrawal_order h⟩

/-! ### Check 6: Comprehensive `#print axioms` audit -/

#print axioms V2.Refine.Fwd8.adaptive_failure_bound
#print axioms V2.Refine.Fwd8.interleaved_failure_bound
#print axioms V2.Refine.Fwd8.forward_failure_bound
#print axioms V2.Refine.Fwd8.emitted_accepts_v8_library4
#print axioms Fwd8Param.V2.Refine.Fwd8.forward_extracts
#print axioms V2.Refine.Fwd8.v2_ordered_scaled_online_byteOracle
#print axioms V2.Refine.Fwd8.withdrawal_failure_bound
#print axioms V2.Refine.Fwd8.forward_extracts_real
#print axioms V2.Refine.Fwd8.withdrawal_order

#print axioms probe_scaled_layout_and_strict_decoders
#print axioms probe_orderedAccept_iff_accept_at_index
#print axioms probe_ordered_accepts_unsorted_realOrd
#print axioms probe_ordered_bound_matches_refereed
#print axioms probe_adv_schedule_consistent_and_cached
#print axioms probe_cached_out_of_order_adaptive_vs_interleaved
#print axioms probe_dirty_colliding_trace_in_domain
#print axioms probe_adaptive_failure_bound_sig
#print axioms probe_interleaved_failure_bound_sig
#print axioms probe_adaptive_and_interleaved_at_2_96
#print axioms probe_caller_hypotheses_jointly_sat
#print axioms probe_withdrawal_order_unconditional

end V2.Refine.Referee4
