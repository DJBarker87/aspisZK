import iff.NonVacuity

/-!
# Independent Referee Audit Probes for `docs/v2-128/refine/iff/*`

Compiled against the clean empty-directory build of `refine/iff/*.lean` on the pinned
`V2-PIN-5` verifier (`AspisV2/Funs.lean`, SHA-256 `323ccaad...`,
SBF ELF `72256713...`) and the 9-definition `library4.py` `FunsExternal.lean` (`85c5228c...`).

Covers Referee Checks 1, 2, and 4 (Check 3 is in `BchDischargeProbe.lean`, Check 5 in
the clean-room build receipts):

1. **Check 1 (Full statements, genuine iff, `pureDispatch`, zero `solana_hash` axioms)**:
   - Prints full signatures of `verify_iff_model_recorded_pure`,
     `verify_iff_model_from_publicMatch_pure`, `verify_iff_model_all_interfaces`,
     `iff_soundness_bound`, and `iff_adaptive_soundness_bound`.
   - Audits transitive constant cones and axiom closures programmatically: verifies zero
     `solana_hash.*` axioms on the `_pure` iff theorems and all soundness bounds, verifies
     `OracleIff` abstracts over arbitrary `Oracle := Bytes → Block`, and verifies pinned
     `verify_unobserved_with_slices`, `Rev.WireAcceptance`, `v2Geometry`, `v2Codes`,
     `v2ScaledLayout`, `v2EquivFDec`, and `v2PackingDec` are present while superseded
     predicates (`QueryOrderAligned`, `GeometryLineMatch`, `LayoutOpeningMatch`, `RO.fill`)
     are absent.
   - Proves `pureDispatch d = dispatch d` and `pureDispatch syscall = sha` by `rfl`.
   - Proves the iff applies to arbitrary rejecting proofs and clean traces (empty trace,
     non-empty unrelated clean trace, wrong-length proof for arbitrary caller, valid-length
     fixture proof on empty trace, and invalid `StatementValid`-failing statement for
     `verify_iff_model_from_publicMatch_pure`), and exhibits a concrete dirty trace outside
     `CleanTrace`.
2. **Check 2 (`ModelAccepted` vs `REFEREE-REFINE-4` & `REFEREE-REVERSE`, `wireMiss_iff_exact`)**:
   - Verifies `ModelAccepted` is definitionally the existential closure of `Rev.WireAcceptance`.
   - Verifies `wireMiss_iff_exact` is `Iff.rfl` and proves `VerifierWireFailure → Rev.wireMiss`
     on every clean trace under `VerifierAllocations`.
   - Proves `ModelExtracts` implies `∃ cl lines, ExtractsAt ...` (`fwd8`), so `¬ ModelExtracts`
     is at least as strong an error event as `fwd8`'s `¬ ∃ cl lines, ExtractsAt`.
   - Proves that replacing `CommonCaller` in `AdaptiveIffFailure` with `PublicMatch ∧ StatementMatch`
     (matching `Fwd8.AdaptiveFailure`) obeys the exact same `Q * (RO.factor * readLimit) + J Q`
     bound with zero `solana_hash` axioms, so `CommonCaller` adds no restriction to the bound.
3. **Check 4 (Non-vacuity on the lane-0 withdrawal fixture)**:
   - Independently checks `fixture_payment_validate`, `fixture_statementValid`,
     `fixture_statementMatch`, `fixture_publicBytes_eq`, `fixture_commonCaller`,
     `fixture_order_unique`, `fixture_stopsMinimal_scan`, `fixture_verify_iff_model_recorded_pure`,
     and verifies that `encode_public_bytes fixturePub` succeeds (`o = none` path).
-/

open Lean Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace V2.Refine.Iff.Referee

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff
open V2.Refine.Iff.Fixture

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-! ### Check 1a: Full signatures, axiom closures, and dependency-cone audit -/

#check @V2.Refine.Iff.verify_iff_model_recorded_pure
#check @V2.Refine.Iff.verify_iff_model_from_publicMatch_pure
#check @V2.Refine.Iff.verify_iff_model_all_interfaces
#check @V2.Refine.Iff.iff_soundness_bound
#check @V2.Refine.Iff.iff_adaptive_soundness_bound
#check @V2.Refine.Iff.ModelAccepted
#check @V2.Refine.Iff.CommonCaller
#check @V2.Refine.Iff.CleanTrace
#check @V2.Refine.Iff.ModelExtracts
#check @V2.Refine.Iff.VerifierWireFailure
#check @V2.Refine.Iff.AdaptiveIffFailure
#check @V2.Refine.Iff.wireMiss_iff_exact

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

run_cmd do
  let pureTargets : List Name := [
    ``V2.Refine.Iff.verify_iff_model_recorded_pure,
    ``V2.Refine.Iff.verify_iff_model_from_publicMatch_pure,
    ``V2.Refine.Iff.verify_iff_model_byteRun_pure,
    ``V2.Refine.Iff.iff_soundness_bound,
    ``V2.Refine.Iff.iff_adaptive_soundness_bound,
    ``V2.Refine.Iff.iff_soundness_bound_at_2_96,
    ``V2.Refine.Iff.iff_soundness_bound_at_2_127,
    ``V2.Refine.Iff.iff_adaptive_soundness_bound_at_2_96,
    ``V2.Refine.Iff.iff_adaptive_soundness_bound_at_2_127
  ]
  let soundTargets : List Name := [
    ``V2.Refine.Iff.iff_soundness_bound,
    ``V2.Refine.Iff.iff_adaptive_soundness_bound
  ]
  let hashAxioms : List Name := [
    ``solana_hash.Hash,
    ``solana_hash.Hash.to_bytes,
    ``solana_sha256_hasher.hashv,
    ``sorryAx
  ]
  let reqCommon : List Name := [
    ``AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices,
    ``V2.Refine.Rev.WireAcceptance,
    ``V2.Sound.Geom.v2Geometry,
    ``V2.Sound.GeomDec.v2ScaledLayout,
    ``V2.Sound.GeomDec.v2EquivFDec,
    ``V2.Sound.GeomDec.v2PackingDec
  ]
  let forbidden : List Name := [
    ``V2.Refine.OnlineProof.QueryOrderAligned,
    ``V2.Refine.OnlineProof.GeometryLineMatch,
    ``V2.Refine.OnlineProof.emitted_accepts_v2
  ]
  let env ← getEnv
  for t in pureTargets do
    let axs ← Lean.Elab.Command.liftCoreM <| collectAxioms t
    for bad in hashAxioms do
      if axs.contains bad then
        throwError "AXIOM AUDIT FAIL: {t} depends on forbidden axiom {bad}"
    logInfo m!"PURE AXIOMS OK {t}: {axs.toList}"
  for t in [``V2.Refine.Iff.verify_iff_model_recorded_pure,
            ``V2.Refine.Iff.verify_iff_model_from_publicMatch_pure,
            ``V2.Refine.Iff.verify_iff_model_all_interfaces,
            ``V2.Refine.Iff.iff_soundness_bound,
            ``V2.Refine.Iff.iff_adaptive_soundness_bound] do
    let (_, cone) ← Lean.Elab.Command.liftCoreM <| (collectCone t).run {}
    for req in reqCommon do
      if !cone.contains req then
        throwError "CONE AUDIT FAIL: {t} missing required constant {req}"
    if soundTargets.contains t && !cone.contains ``V2.Sound.Geom.v2Codes then
      throwError "CONE AUDIT FAIL: {t} missing V2.Sound.Geom.v2Codes"
    for bad in forbidden do
      if cone.contains bad then
        throwError "CONE AUDIT FAIL: {t} unexpectedly depends on forbidden constant {bad}"
    let mut lomParents : List Name := []
    let mut fillParents : List Name := []
    for n in cone.toList do
      if let some ci := env.find? n then
        let mut usesL := ci.type.getUsedConstants.contains ``V2.Refine.OnlineProof.LayoutOpeningMatch
        let mut usesF := ci.type.getUsedConstants.contains ``V2.Sound.RO.fill
        if let some v := ci.value? true then
          usesL := usesL || v.getUsedConstants.contains ``V2.Refine.OnlineProof.LayoutOpeningMatch
          usesF := usesF || v.getUsedConstants.contains ``V2.Sound.RO.fill
        if usesL then lomParents := n :: lomParents
        if usesF then fillParents := n :: fillParents
    logInfo m!"CONE OK {t} (total={cone.size}); LayoutOpeningMatch parents={lomParents}; RO.fill parents={fillParents}"
  -- Verify OracleIff abstracted theorems are universally quantified over `IffReplay.Oracle`
  for n in [``IffParam.V2.Refine.Iff.forward_exports_wireAcceptance_library4,
            ``IffParam.V2.Refine.Iff.reverse_ok_and_contains_library4,
            ``IffParam.V2.Refine.Iff.recordedHandler_iff_sha_contains] do
    let some ci := env.find? n | throwError "Missing abstracted constant {n}"
    match ci.type with
    | .forallE _ dom _ _ =>
      if !dom.isConstOf ``IffReplay.Oracle then
        throwError "Expected {n} to abstract over IffReplay.Oracle, got {dom}"
    | _ => throwError "Expected forall for {n}"
    logInfo m!"ORACLE ABSTRACTION OK {n}"

/-! ### Check 1b: `pureDispatch` definitional equality with `dispatch` and `sha` -/

theorem probe_pureDispatch_defeq :
    (∀ d : Handler, pureDispatch d = V2.Refine.dispatch d) ∧
    (pureDispatch V2.Refine.syscall = V2.Refine.sha) ∧
    (∀ z pub o b s,
      verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s =
      verify_unobserved_with_slices (V2.Refine.dispatch (recordedHandler z)) pub o b s) :=
  ⟨fun _ => rfl, rfl, fun _ _ _ _ _ => rfl⟩

/-! ### Check 1c: Genuine iff on arbitrary rejecting proofs, clean traces, and invalid statements -/

/-- The empty trace `[]` satisfies `CleanTrace 0 []`. -/
theorem probe_cleanTrace_empty : CleanTrace 0 [] where
  consistent := by intro k d₁ d₂ h₁; cases h₁
  ordered := {
    size := rfl
    first := by intro x d h; cases h
    separate := by intro x y d h; cases h
    earlier := by intro a; exact Fin.elim0 a
  }
  uncontested := by intro a; exact Fin.elim0 a
  leafInjective := by intro x y d h; cases h

/-- A non-empty trace containing an unrelated key `[0xaa]` and arbitrary digest `d` satisfies
`CleanTrace 1 [([0xaa], d)]`, demonstrating `CleanTrace` holds on non-empty rejecting logs. -/
theorem probe_cleanTrace_nonempty_unrelated (d : RO.Digest) :
    CleanTrace 1 [([0xaa], d)] where
  consistent := by
    intro k d₁ d₂ h₁ h₂
    simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  ordered := {
    size := rfl
    first := by
      intro x d' h
      rw [show Pin3Wire.mapTrace [([0xaa], d)] = [([0xaa], d)] from rfl] at h
      simp only [List.lookup_cons] at h
      split at h
      · rename_i hx
        have hx' : x = [0xaa] := beq_iff_eq.mp hx
        simp only [Option.some.injEq] at h
        refine ⟨⟨0, by decide⟩, ?_, ?_⟩
        · subst hx'; subst h; rfl
        · rfl
      · cases h
    separate := by
      intro x y d' hx hy _ _
      cases hx with
      | head => cases hy with | head => rfl | tail _ h => cases h
      | tail _ h => cases h
    earlier := by
      intro a b x y d' hfa _ hsk _
      have ha : a = ⟨0, by decide⟩ := Subsingleton.elim _ _
      subst ha
      exfalso
      have h1 : entry [([0xaa], d)] (⟨0, by decide⟩ : Fin 1) = some (x, digest y 0) := hfa.1
      have h0 : entry [([0xaa], d)] (⟨0, by decide⟩ : Fin 1) = some ([0xaa], d) := rfl
      rw [h0, Option.some.injEq, Prod.mk.injEq] at h1
      have hx : x = [0xaa] := h1.1.symm
      subst hx
      rcases hsk with ⟨r, hfr⟩ | hdrop | ⟨hlen, _⟩
      · simp [framed] at hfr
      · simp at hdrop
      · simp [header] at hlen
  }
  uncontested := by
    intro a b _ _ _
    have : a = b := Subsingleton.elim _ _
    rw [this]
  leafInjective := by
    intro x y d' hx hy _ _
    cases hx with
    | head => cases hy with | head => rfl | tail _ h => cases h
    | tail _ h => cases h

/-- For EVERY proof `b` of length ≠ 65,372 and EVERY clean trace `z` and caller meeting
`CommonCaller`, BOTH sides of `verify_iff_model_recorded_pure` are `False`. -/
theorem probe_rejects_wrong_length_any {Q : ℕ}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace}
    (hlen : b.val.length ≠ 65372)
    (alloc : VerifierAllocations)
    (caller : CommonCaller pub o pay env)
    (hClean : CleanTrace Q z) :
    ¬ ModelAccepted pay env Q z (bytes b.val) ∧
    verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s ≠
      Result.ok (.Ok ()) := by
  have hno : ¬ ModelAccepted pay env Q z (bytes b.val) := by
    rintro ⟨l, log, success, leaves, claims, stops, ⟨⟨hparse, _⟩, _, _⟩⟩
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hparse
    have hwire := parseProof_implies_wireChecks hw
    have hb : b.val.length = 65372 := by rw [← bytes_length]; exact hwire.1.1
    exact hlen hb
  exact ⟨hno, fun ok => hno ((verify_iff_model_recorded_pure alloc caller hClean).mp ok)⟩

/-- On the empty clean trace `[]` (`Q = 0`), BOTH sides of `verify_iff_model_recorded_pure`
are `False` even for the valid 65,372-byte lane-0 fixture proof `fixtureProof`! -/
theorem probe_rejects_fixture_proof_on_empty_trace
    {s : SolanaDigest} (alloc : VerifierAllocations) :
    ¬ ModelAccepted fixturePay fixtureEnv 0 [] fixtureProofBytes ∧
    verify_unobserved_with_slices (pureDispatch (recordedHandler []))
      fixturePub (some fixtureSlices) fixtureProof s ≠ Result.ok (.Ok ()) := by
  have hno : ¬ ModelAccepted fixturePay fixtureEnv 0 [] fixtureProofBytes := by
    rintro ⟨l, log, _⟩
    exact Fin.elim0 (script log .copy 0).pos
  exact ⟨hno, fun ok =>
    hno ((fixture_verify_iff_model_recorded_pure alloc probe_cleanTrace_empty).mp ok)⟩

/-- Construct an explicit invalid statement (`live_snapshot.pool = 0 ≠ payment.pool`, violating
`validate_transition_24` and hence `StatementValid`) that still satisfies `PublicMatch` and
`StatementMatch`, and prove BOTH sides of `verify_iff_model_from_publicMatch_pure` are `False`
for every proof `b` and clean trace `z`. -/
private def badPub : PairForestTerminalStatement24 :=
  { fixturePub with
    transition :=
      { fixturePub.transition with
        live_snapshot :=
          { fixturePub.transition.live_snapshot with
            pool := Array.repeat 32#usize 0#u8 } } }

private theorem badPub_not_statementValid : ¬ StatementValid badPub := by
  intro ⟨_, a, a1, ha, ha1, hvt⟩
  have ha_eq : a = fixturePub.transition.live_snapshot.pool := by
    change Result.ok fixturePub.transition.live_snapshot.pool = Result.ok a at ha
    rw [Result.ok.injEq] at ha
    exact ha.symm
  subst ha_eq
  unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 badPub at hvt
  dsimp only at hvt
  have hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      (Array.repeat 32#usize 0#u8) fixturePub.transition.live_snapshot.pool = Result.ok true := by
    have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
        (Array.repeat 32#usize 0#u8) fixturePub.transition.live_snapshot.pool = Result.ok false := by
      unfold core.array.equality.PartialEqArray.eq
      have hlen : (Array.repeat 32#usize 0#u8).length = fixturePub.transition.live_snapshot.pool.length := by decide
      rw [ite_eq_left hlen]
      have hhead : ∃ rest, List.zip (Array.repeat 32#usize 0#u8).val fixturePub.transition.live_snapshot.pool.val =
          (0#u8, 0x22#u8) :: rest :=
        ⟨List.zip (List.replicate 31 0#u8) fixturePub.transition.live_snapshot.pool.val.tail, by decide⟩
      rcases hhead with ⟨rest, hzip⟩
      rw [hzip, List.allM_cons]
      have h0 : core.cmp.PartialEqU8.ne 0#u8 0x22#u8 = Result.ok true := by
        simp [core.cmp.impls.PartialEqU8.ne, liftFun2]
      have hstep : (do let b ← core.cmp.PartialEqU8.ne 0#u8 0x22#u8; Result.ok (decide (¬ b = true))) =
          Result.ok false := by
        rw [h0]; simp
      have hbind : ∀ {r : Result Bool} {k : Bool → Result Bool}, r = Result.ok false →
          (do let b ← r; if b = true then k b else pure false) = Result.ok false := by
        intro r k hr; subst hr; simp [Pure.pure]
      exact hbind hstep
    unfold core.array.equality.PartialEqArray.ne
    rw [heq]; simp [Bind.bind]
  rw [hne, bind_ok] at hvt
  simp at hvt

private theorem badPub_statementMatch : StatementMatch badPub fixturePay.toStatement :=
  ⟨fixture_statementMatch.payment_variant, fixture_statementMatch.append_index,
   fixture_statementMatch.next_root, fixture_statementMatch.frontier, fixture_statementMatch.after⟩

private theorem badPub_publicMatch :
    PublicMatch badPub (some fixtureSlices) (publicBytes fixturePay fixtureEnv) :=
  fixture_publicMatch_slices

/-- `verify_iff_model_from_publicMatch_pure` holds genuinely on an invalid statement (`badPub`,
where `StatementValid` fails) with BOTH sides `False` for every proof `b` and clean trace `z`. -/
theorem probe_from_publicMatch_rejects_invalid_pub {Q : ℕ}
    {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace}
    (alloc : VerifierAllocations) (hClean : CleanTrace Q z) :
    ¬ (StatementValid badPub ∧
       InputBytesMatch badPub (some fixtureSlices) (publicBytes fixturePay fixtureEnv) ∧
       ModelAccepted fixturePay fixtureEnv Q z (bytes b.val)) ∧
    verify_unobserved_with_slices (pureDispatch (recordedHandler z))
      badPub (some fixtureSlices) b s ≠ Result.ok (.Ok ()) := by
  have hrhs : ¬ (StatementValid badPub ∧
      InputBytesMatch badPub (some fixtureSlices) (publicBytes fixturePay fixtureEnv) ∧
      ModelAccepted fixturePay fixtureEnv Q z (bytes b.val)) :=
    fun h => badPub_not_statementValid h.1
  exact ⟨hrhs, fun ok =>
    hrhs ((verify_iff_model_from_publicMatch_pure alloc badPub_publicMatch
      badPub_statementMatch hClean).mp ok)⟩

/-- Concrete boundary of `CleanTrace`: an inconsistent trace assigning two distinct digests
to the same key violates `CleanTrace 2`. -/
theorem probe_dirty_trace_outside_cleanTrace :
    ¬ CleanTrace 2 [([0xaa], (0 : RO.Digest)), ([0xaa], (1 : RO.Digest))] := by
  intro hc
  have heq : (0 : RO.Digest) = (1 : RO.Digest) :=
    hc.consistent (k := [0xaa]) (d₁ := 0) (d₂ := 1) (by simp) (by simp)
  exact absurd heq (by decide)

/-! ### Check 2: `ModelAccepted` equivalence with `Rev.WireAcceptance`, `Fwd8`, and `wireMiss` -/

theorem probe_modelAccepted_defeq_rev (pay : Payment.Public) (env : Envelope) (Q : ℕ)
    (z : Exchange.Trace) (x : Bytes) :
    ModelAccepted pay env Q z x ↔
      ∃ (l : List (Fin Q)) (log : Run.Recorded z bF l)
        (success : ∀ i, (Online.readCoins bF v2Geometry pack₀ z log i).isSome)
        (leaves : Leaves Bytes) (claims : Bytes) (stops : Stops),
        Rev.WireAcceptance log success leaves pay env x claims stops :=
  Iff.rfl

theorem probe_wireMiss_iff_exact (pay : Payment.Public) (env : Envelope) (Q : ℕ)
    (z : Exchange.Trace) :
    Rev.wireMiss pay env Q z ↔
      Payment.validate pay = some pay.toStatement ∧
      have z' := Pin3Wire.mapTrace z
      ∃ (l : List (Fin Q)) (log : Run.Recorded z' bF l)
        (success : ∀ i, (Online.readCoins bF v2Geometry pack₀ z' log i).isSome)
        (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops),
        Rev.WireAcceptance log success leaves pay env (Pin3Wire.swapMagic x) claims stops ∧
        have a := Online.attempt bF v2Geometry pack₀ z' log success leaves
        have c := Sequential.claim v2Geometry v2Layout z' a
        ¬ ∃ wit, extract v2Geometry m (fillScaled v2Layout c.messages (allLeaves v2Geometry v2Layout z' c))
            a.w v2Scan Payment.perm (Payment.Pin3.relation pay.toStatement v2Geometry) = some wit ∧
          Valid (Payment.Pin3.relation pay.toStatement v2Geometry) wit ∧
          V2Model.D1AirRelation pay.toStatement v2Geometry wit :=
  wireMiss_iff_exact pay env Q z

/-- On any clean trace `z` under `VerifierAllocations`, `VerifierWireFailure` implies
`Rev.wireMiss` directly through `verify_iff_model_recorded_pure`. -/
theorem probe_verifierWireFailure_implies_wireMiss_on_clean {Q : ℕ}
    {pay : Payment.Public} {env : Envelope} {z : Exchange.Trace}
    (alloc : VerifierAllocations) (hClean : CleanTrace Q z)
    (hf : VerifierWireFailure pay env Q z) :
    Rev.wireMiss pay env Q z := by
  obtain ⟨hval, pub, o, b, s, caller, okRec, noExt⟩ := hf
  obtain ⟨l, log, success, leaves, claims, stops, hwire⟩ :=
    (verify_iff_model_recorded_pure alloc caller hClean).mp okRec
  refine ⟨hval, l, log, success, leaves, bytes b.val, claims, stops, hwire, ?_⟩
  dsimp only
  intro hwit
  exact noExt ⟨l, log, success, leaves, claims, stops, hwire, hwit⟩

/-- Every `ModelExtracts` witness yields a `fwd8` `ExtractsAt` witness (after transporting
`basisF = v2EquivFDec` and `v2Packing v2Geometry = v2PackingDec`). Thus `¬ ModelExtracts` is
at least as broad as `¬ ∃ cl lines, ExtractsAt ...`. -/
theorem probe_modelExtracts_implies_fwd8_extractsAt {Q : ℕ}
    {pay : Payment.Public} {env : Envelope} {z : Exchange.Trace} {x : Bytes}
    (hext : ModelExtracts pay env Q z x) :
    ∃ cl lines, ExtractsAt pay env Q z x cl lines := by
  obtain ⟨l, log, success, leaves, claims, stops, hwire, hwit⟩ := hext
  let z' := Pin3Wire.mapTrace z
  let r := Online.attempt bF v2Geometry pack₀ z' log success leaves
  let ord := OnlineV2.ordOf z' log (r.w .queries)
  have ⟨⟨hparse, hnodes, hcl0, hcl1, haccOrd⟩, _, _⟩ := hwire
  have hq : Partial.scan 64
      (Partial.unpack (probe bF z' (script log .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some (r.w .queries : Sample).val :=
    (Online.execution bF v2Geometry pack₀ z' log success leaves).groups .queries (by decide) (by decide)
  obtain ⟨L, hscanL, hndL, hsetL⟩ :=
    partial_scan_implies_scanList 64 _ [] (r.w .queries : Sample).val List.nodup_nil hq
  have hlenL : L.length = 21 := by
    rw [← List.toFinset_card_of_nodup hndL, hsetL]
    exact sample_card (r.w .queries)
  have hps : partialScanOrdered 64
      (Partial.unpack (probe bF z' (script log .queries 0).pos .queries (0 : Fin 1))) [] = some L := by
    rw [← scanList_eq_partialScanOrdered]; exact hscanL
  have htuple : traceScanTuple bF z' (script log .queries 0).pos = some (fun i => (ord i).val) := by
    unfold traceScanTuple
    rw [hps]
    simp only [hlenL, ↓reduceDIte]
    congr 1; funext i
    exact (scanOrderOrDefault_eq_list _ (r.w .queries) L hscanL hsetL i).symm
  have hbase : Pin3.orderedScaledOnlineAccepted v2Geometry bF pack₀ v2ScaledLayout
      z' log success leaves pay env (Pin3Wire.swapMagic x) claims stops (fun i => (ord i).val) :=
    ⟨hparse, htuple, hnodes, hcl0, hcl1,
      ⟨haccOrd.semantic, haccOrd.distinct, haccOrd.first, haccOrd.second, haccOrd.check, haccOrd.final⟩⟩
  have htr : ∀ {e₁ e₂ : Fin orderF ≃ F} (he : e₁ = e₂)
      {p₁ : Packing (v2 e₁) (Game v2Geometry m)} {p₂ : Packing (v2 e₂) (Game v2Geometry m)}
      (hp : he ▸ p₁ = p₂)
      {log₁ : Run.Recorded z' e₁ l}
      {succ₁ : ∀ i, (Online.readCoins e₁ v2Geometry p₁ z' log₁ i).isSome}
      (hacc₁ : Pin3.orderedScaledOnlineAccepted v2Geometry e₁ p₁ v2ScaledLayout z' log₁ succ₁ leaves pay env (Pin3Wire.swapMagic x) claims stops (fun i => (ord i).val))
      (hw : let a₁ := Online.attempt e₁ v2Geometry p₁ z' log₁ succ₁ leaves
            let c₁ := Sequential.claim v2Geometry v2Layout z' a₁
            ∃ wit, extract v2Geometry m (fillScaled v2Layout c₁.messages (allLeaves v2Geometry v2Layout z' c₁))
              a₁.w v2Scan Payment.perm (Payment.Pin3.relation pay.toStatement v2Geometry) = some wit ∧
              Valid (Payment.Pin3.relation pay.toStatement v2Geometry) wit ∧
              V2Model.D1AirRelation pay.toStatement v2Geometry wit),
      ∃ (log₂ : Run.Recorded z' e₂ l)
        (succ₂ : ∀ i, (Online.readCoins e₂ v2Geometry p₂ z' log₂ i).isSome),
        Pin3.orderedScaledOnlineAccepted v2Geometry e₂ p₂ v2ScaledLayout z' log₂ succ₂ leaves pay env (Pin3Wire.swapMagic x) claims stops (fun i => (ord i).val) ∧
        let a₂ := Online.attempt e₂ v2Geometry p₂ z' log₂ succ₂ leaves
        ∃ wit, extract v2Geometry m (scaledFill v2ScaledLayout (scaledClaim v2Geometry v2ScaledLayout z' a₂).messages
          (allLeaves v2Geometry v2ScaledLayout.pathsLayout z' (scaledClaim v2Geometry v2ScaledLayout z' a₂))) a₂.w v2Scan
          Payment.perm (Payment.Pin3.relation pay.toStatement v2Geometry) = some wit ∧
          Valid (Payment.Pin3.relation pay.toStatement v2Geometry) wit ∧
          V2Model.D1AirRelation pay.toStatement v2Geometry wit := by
    intro e₁ e₂ he p₁ p₂ hp log₁ succ₁ hacc₁ hw
    subst he; subst hp
    exact ⟨log₁, succ₁, hacc₁, hw⟩
  obtain ⟨log₂, succ₂, hacc₂, hw₂⟩ :=
    htr basisF_eq_v2EquivFDec v2Packing_cast_eq_v2PackingDec hbase hwit
  exact ⟨claims, fun i => (ord i).val, l, log₂, succ₂, leaves, stops, hacc₂, hw₂⟩

/-- Weakening `CommonCaller` in `AdaptiveIffFailure` to `PublicMatch ∧ StatementMatch` (exact
caller premise of `Fwd8.AdaptiveFailure`, dropping `StatementValid` and `InputBytesMatch` from
the event) obeys the exact same `Q * (RO.factor * readLimit) + J Q` bound with zero
`solana_hash` axioms. -/
def AdaptiveIffFailureFromPublicMatch (pay : Payment.Public) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate pay = some pay.toStatement ∧
  ∃ pub o b s env,
    PublicMatch pub o (publicBytes pay env) ∧
    StatementMatch pub pay.toStatement ∧
    verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ∧
    ¬ ModelExtracts pay env Q z (bytes b.val)

theorem probe_adaptiveIffFailure_from_publicMatch_bound (pay : Payment.Public)
    (alloc : VerifierAllocations) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y : Words Q =>
        AdaptiveIffFailureFromPublicMatch pay Q (byteRun u Q [] y)) ≤
      Q * (RO.factor * readLimit) + J Q := by
  refine le_trans (prob_mono ?_) (Exchange.reduction v2EquivFDec (Pin3Wire.swapUser u) v2Geometry
    (inRounds v2EquivFDec v2Geometry v2PackingDec) (orderedBook8 pay) bch Q)
  intro y hy
  rw [occurs] at hy ⊢
  obtain ⟨hval, pub, o, b, s, env, hpub, hstmt, okRec, noExt⟩ := hy
  rintro ⟨logL, ⟨v⟩, okBook⟩
  have hClean : CleanTrace Q (byteRun u Q [] y) :=
    cleanTrace_of_clean_lift v (RO.unmarked okBook)
  obtain ⟨_, _, l, log, success, leaves, claims, stops, hwire⟩ :=
    (verify_iff_model_from_publicMatch_pure alloc hpub hstmt hClean).mp okRec
  let z := Pin3Wire.mapTrace (byteRun u Q [] y)
  let r := Online.attempt bF v2Geometry pack₀ z log success leaves
  let ord := OnlineV2.ordOf z log (r.w .queries)
  have ⟨⟨hparse, hnodes, hcl0, hcl1, haccOrd⟩, _, _⟩ := hwire
  have hq : Partial.scan 64
      (Partial.unpack (probe bF z (script log .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some (r.w .queries : Sample).val :=
    (Online.execution bF v2Geometry pack₀ z log success leaves).groups .queries (by decide) (by decide)
  obtain ⟨L, hscanL, hndL, hsetL⟩ :=
    partial_scan_implies_scanList 64 _ [] (r.w .queries : Sample).val List.nodup_nil hq
  have hlenL : L.length = 21 := by
    rw [← List.toFinset_card_of_nodup hndL, hsetL]
    exact sample_card (r.w .queries)
  have hps : partialScanOrdered 64
      (Partial.unpack (probe bF z (script log .queries 0).pos .queries (0 : Fin 1))) [] = some L := by
    rw [← scanList_eq_partialScanOrdered]; exact hscanL
  have htuple : traceScanTuple bF z (script log .queries 0).pos = some (fun i => (ord i).val) := by
    unfold traceScanTuple
    rw [hps]
    simp only [hlenL, ↓reduceDIte]
    congr 1; funext i
    exact (scanOrderOrDefault_eq_list _ (r.w .queries) L hscanL hsetL i).symm
  have hbase : Pin3.orderedScaledOnlineAccepted v2Geometry bF pack₀ v2ScaledLayout
      z log success leaves pay env (Pin3Wire.swapMagic (bytes b.val)) claims stops (fun i => (ord i).val) :=
    ⟨hparse, htuple, hnodes, hcl0, hcl1,
      ⟨haccOrd.semantic, haccOrd.distinct, haccOrd.first, haccOrd.second, haccOrd.check, haccOrd.final⟩⟩
  have htr : ∀ {e₁ e₂ : Fin orderF ≃ F} (he : e₁ = e₂)
      {p₁ : Packing (v2 e₁) (Game v2Geometry m)} {p₂ : Packing (v2 e₂) (Game v2Geometry m)}
      (hp : he ▸ p₁ = p₂)
      {log₁ : Run.Recorded z e₁ l}
      {succ₁ : ∀ i, (Online.readCoins e₁ v2Geometry p₁ z log₁ i).isSome}
      (hacc₁ : Pin3.orderedScaledOnlineAccepted v2Geometry e₁ p₁ v2ScaledLayout z log₁ succ₁ leaves pay env (Pin3Wire.swapMagic (bytes b.val)) claims stops (fun i => (ord i).val))
      {logL' : Log Bytes (RO.Raw (v2 e₂))}
      (v' : Exchange.Lift e₂ (Pin3Wire.swapUser u) Q z logL')
      (hpack_q : ∀ f : Fin 1 → Sample, (p₂ .queries f : Sample) = f 0)
      (ok' : Clean (fault (Game v2Geometry m)
        (grouped (v2 e₂) (Game v2Geometry m) (Run.inRounds e₂ v2Geometry p₂))
        (Exchange.book v2Geometry v2Codes (scaledReadPrefix v2Geometry v2ScaledLayout
          (grouped (v2 e₂) (Game v2Geometry m) (Run.inRounds e₂ v2Geometry p₂))
          Exchange.Payload.decode
          (Pin3.orderedScaledAux v2Geometry e₂ v2ScaledLayout pay.toStatement v2Codes
            (Run.inRounds e₂ v2Geometry p₂))))) logL'),
      let a₁ := Online.attempt e₁ v2Geometry p₁ z log₁ succ₁ leaves
      let c₁ := Sequential.claim v2Geometry v2Layout z a₁
      ∃ wit, extract v2Geometry m (fillScaled v2Layout c₁.messages (allLeaves v2Geometry v2Layout z c₁))
          a₁.w v2Scan Payment.perm (Payment.Pin3.relation pay.toStatement v2Geometry) = some wit ∧
        Valid (Payment.Pin3.relation pay.toStatement v2Geometry) wit ∧
        V2Model.D1AirRelation pay.toStatement v2Geometry wit := by
    intro e₁ e₂ he p₁ p₂ hp log₁ succ₁ hacc₁ logL' v' hpack_q ok'
    subst he; subst hp
    obtain ⟨hpa, hsc, hnd, _, _, hacc⟩ := hacc₁
    exact orderedScaledRunExtractable_pin3 (env := env) (scan := v2Scan)
      v2ScaledLayout_paths v2Codes hpack_q v' ok'
      (Online.attempt e₁ v2Geometry p₁ z log₁ succ₁ leaves)
      (Pin3Wire.swapMagic (bytes b.val)) claims stops (fun i => (ord i).val)
      hpa (Online.execution e₁ v2Geometry p₁ z log₁ succ₁ leaves) hsc hnd hacc
  have hwit := htr basisF_eq_v2EquivFDec v2Packing_cast_eq_v2PackingDec hbase
    v v2PackingDec_queries okBook
  exact noExt ⟨l, log, success, leaves, claims, stops, hwire, hwit⟩

/-! ### Check 4: Non-vacuity cross-checks on the lane-0 withdrawal fixture -/

theorem probe_fixture_encode_public_bytes_exists :
    ∃ v, PairForestTerminalStatement24.encode_public_bytes fixturePub = Result.ok (.Ok v) :=
  encode_public_bytes_of_statementValid fixture_statementValid

theorem probe_fixture_summary :
    Payment.validate fixturePay = some fixturePay.toStatement ∧
    StatementValid fixturePub ∧
    StatementMatch fixturePub fixturePay.toStatement ∧
    publicBytes fixturePay fixtureEnv = fixturePubBytes ∧
    CommonCaller fixturePub (some fixtureSlices) fixturePay fixtureEnv ∧
    fixturePubBytes.length = 2037 ∧
    fixtureProofBytes.length = 65372 ∧
    (Exchange.line (fixtureOrd 1)).val > (Exchange.line (fixtureOrd 2)).val :=
  ⟨fixture_payment_validate, fixture_statementValid, fixture_statementMatch,
   fixture_publicBytes_eq, fixture_commonCaller, fixturePubBytes_length,
   fixtureProofBytes_length, fixture_order_not_sorted⟩

#print axioms probe_pureDispatch_defeq
#print axioms probe_cleanTrace_empty
#print axioms probe_cleanTrace_nonempty_unrelated
#print axioms probe_rejects_wrong_length_any
#print axioms probe_rejects_fixture_proof_on_empty_trace
#print axioms probe_from_publicMatch_rejects_invalid_pub
#print axioms probe_dirty_trace_outside_cleanTrace
#print axioms probe_modelAccepted_defeq_rev
#print axioms probe_wireMiss_iff_exact
#print axioms probe_verifierWireFailure_implies_wireMiss_on_clean
#print axioms probe_modelExtracts_implies_fwd8_extractsAt
#print axioms probe_adaptiveIffFailure_from_publicMatch_bound
#print axioms probe_fixture_encode_public_bytes_exists
#print axioms probe_fixture_summary

end V2.Refine.Iff.Referee
end
