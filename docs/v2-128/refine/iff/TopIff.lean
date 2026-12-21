import iff.OracleIff
import rev.WireBound
import fwd8.Adaptive8

/-!
# Headline Verifier Equivalence and Soundness Binding (`iff.TopIff`)

Joins the forward verifier refinement (`iff.ForwardExport`) and the reverse completeness
+ trace-containment theorem (`iff.ReverseContains`) through the kernel-checked oracle
abstraction (`iff.OracleIff`) into a single biconditional under one common premise set:

1. **Common premise set**: `VerifierAllocations` (the exact three `Vec::try_reserve_exact`
   sizes `120#usize`, `64#usize`, `60#usize`), the 9-definition `library4.py` `FunsExternal.lean`
   instantiation (discharged via `StdSemantics` / `stdBoundary_library4`), `CommonCaller`
   (`InputBytesMatch ∧ StatementValid ∧ StatementMatch`), and `CleanTrace Q z`.
2. **Headline biconditional (`verify_iff_model_recorded`)**: for every proof slice `b`, every
   clean oracle log `z` of length `Q`, and every caller meeting `CommonCaller`,
   `verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
     ModelAccepted pay env Q z (bytes b.val)`
   with NO `SHA H` premise and ZERO `solana_hash` axioms.
3. **Exporting caller validity (`verify_iff_model_from_publicMatch`)**: even from `PublicMatch`
   and `StatementMatch` alone (without assuming `StatementValid` or `InputBytesMatch`),
   acceptance holds IFF `StatementValid pub ∧ InputBytesMatch pub o (publicBytes pay env) ∧
   ModelAccepted pay env Q z (bytes b.val)`.
4. **Full interface reconciliation (`verify_iff_model_all_interfaces`)**: proves the 5-way
   equivalence linking `recordedHandler`, `sha` + `TraceContains`, `Executes (Code.*)` +
   `TraceContains`, `LogsWith H (Explicit.*)` + `TraceContains`, and `ModelAccepted`.
5. **Exact soundness binding (no strengthening)**: proves that `ModelAccepted` is the exact
   acceptance predicate (`Rev.WireAcceptance`) bounded by `Rev.wire_bound` (`v2_online_byteOracle_scanOrder`)
   and `Fwd8.adaptive_failure_bound`, obtaining `≤ Q * (RO.factor * readLimit) + J Q`
   (`< 1 / 2^37` at `Q = 2^96`, `< 2 / 5` at `Q = 2^127`) with `BCH25_Theorem_4_6 G` as the
   sole mathematical hypothesis and ZERO `solana_hash` axioms.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Iff

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8

local notation "m" => Record.excluded
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-! ### 1. Oracle-abstraction bridge helpers (zero `solana_hash` axioms) -/

theorem param_sha_iff (H : Bytes → Block) : IffParam.V2.Refine.SHA H H := by
  intro p
  change Aeneas.Std.bind (Result.ok (H (keyBytes p))) IffReplay.toBytes = _
  rw [bind_ok]; rfl

/-- `Digest32 SolanaDigest` instance backed directly by a handler `d`, avoiding the syntactic
reference to `V2.Refine.sha` inside `V2.Refine.dispatch`'s struct-update expression.
Definitionally equal (`rfl`) to `V2.Refine.dispatch d`, with zero `solana_hash` axioms. -/
def pureDispatch (d : Handler) : aspis_core.digest.Digest32 SolanaDigest :=
  { coremarkerCopyInst := SolanaDigest.Insts.CoreMarkerCopy
    digest := fun _ p => d p
    digest_into := fun _ p _ => d p }

theorem pureDispatch_eq_dispatch (d : Handler) : pureDispatch d = dispatch d := rfl

theorem param_dispatch_iff (H : Bytes → Block) :
    IffParam.V2.Refine.sha H = pureDispatch (oracle H) := by
  let f := fun p => Aeneas.Std.bind (IffReplay.answer H p) IffReplay.toBytes
  have e : f = oracle H := funext (param_sha_iff H)
  rw [← e]
  rfl

/-! ### 2. Single model acceptance predicate and common caller predicate -/

/-- The single unified model acceptance predicate for Aspis V2 (PIN-3): there exists a recorded
transcript `log`, coin extraction `success`, opening leaf assignment `leaves`, 80-byte
claims block `claims`, and loop stopping counts `stops` satisfying `Rev.WireAcceptance`
(i.e., `OnlineV2.accepted`, `StopsMinimal`, and `NodesOrd`) on `Pin3Wire.mapTrace z` and
`Pin3Wire.swapMagic x`. -/
def ModelAccepted (pay : Payment.Public) (env : Envelope) (Q : ℕ)
    (z : Exchange.Trace) (x : Bytes) : Prop :=
  ∃ (l : List (Fin Q)) (log : Run.Recorded (Pin3Wire.mapTrace z) bF l)
    (success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace z) log i).isSome)
    (leaves : Leaves Bytes) (claims : Bytes) (stops : Stops),
    WireAcceptance log success leaves pay env (Pin3Wire.swapMagic x) claims stops

/-- Common caller agreement predicate joining the public statement struct `pub`,
optional pre-encoded slices `o`, and model payment/envelope `(pay, env)`. -/
def CommonCaller (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (pay : Payment.Public) (env : Envelope) : Prop :=
  InputBytesMatch pub o (publicBytes pay env) ∧
  StatementValid pub ∧
  StatementMatch pub pay.toStatement

theorem commonCaller_iff_publicMatch (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (pay : Payment.Public) (env : Envelope) :
    CommonCaller pub o pay env ↔
      PublicMatch pub o (publicBytes pay env) ∧
      StatementValid pub ∧
      StatementMatch pub pay.toStatement := by
  constructor
  · rintro ⟨hin, hval, hstmt⟩
    exact ⟨inputBytesMatch_implies_publicMatch hin, hval, hstmt⟩
  · rintro ⟨hpub, hval, hstmt⟩
    exact ⟨(inputBytesMatch_iff_publicMatch_of_valid hval o (publicBytes pay env)).mpr hpub, hval, hstmt⟩

/-! ### 3. Headline verifier-refinement biconditionals -/

/-- **Headline equivalence (oracle-log interface, no `SHA H` premise, zero `solana_hash` axioms)**:
under `VerifierAllocations` (`120/64/60`), `CommonCaller`, and `CleanTrace Q z`, the translated
verifier `verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s` accepts IFF
the single model acceptance predicate `ModelAccepted pay env Q z (bytes b.val)` holds. -/
theorem verify_iff_model_recorded_pure {Q : ℕ}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace}
    (alloc : VerifierAllocations)
    (caller : CommonCaller pub o pay env)
    (hClean : CleanTrace Q z) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      ModelAccepted pay env Q z (bytes b.val) := by
  let H := completion z
  have ht : TraceSound H z := traceSound_completion hClean.consistent
  have hbridge :=
    IffParam.V2.Refine.Iff.recordedHandler_iff_sha_contains H (param_sha_iff H)
      hClean.consistent ht (pub := pub) (o := o) (b := b) (s := s)
  constructor
  · intro okRec
    obtain ⟨okH, hsub, _⟩ := hbridge.mp okRec
    obtain ⟨_, _, _, r, _, _, _, _, l, log, success, leaves, stops, hwire⟩ :=
      IffParam.V2.Refine.Iff.forward_exports_wireAcceptance_library4 H (param_sha_iff H)
        pay env (inputBytesMatch_implies_publicMatch caller.1) caller.2.2 alloc hClean hsub okH
    exact ⟨l, log, success, leaves, r.claims, stops, hwire⟩
  · rintro ⟨l, log, success, leaves, claims, stops, hwire⟩
    obtain ⟨okH, hsub⟩ :=
      IffParam.V2.Refine.Iff.reverse_ok_and_contains_library4 H (param_sha_iff H) ht
        caller.1 caller.2.1 caller.2.2 alloc hClean.ordered hClean.uncontested hwire
    obtain ⟨ps, ev, eq⟩ :=
      (IffParam.V2.Refine.verifier_execution H H (param_sha_iff H) pub o b s _ (.ok (.Ok ()))).mpr
        ⟨okH, by simp, rfl⟩
    have hlg := (IffParam.V2.Refine.Fwd8.executes_iff_logsWith H (param_sha_iff H)).mp
      (IffParam.V2.Refine.Explicit.exact_verify_unobserved_with_slices H pub o b s ▸ ev)
    exact hbridge.mpr ⟨okH, hsub, ps, ev, hlg, eq⟩

/-- Same headline biconditional stated with `V2.Refine.dispatch (recordedHandler z)`
(definitionally equal to `pureDispatch (recordedHandler z)`). -/
theorem verify_iff_model_recorded {Q : ℕ}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace}
    (alloc : VerifierAllocations)
    (caller : CommonCaller pub o pay env)
    (hClean : CleanTrace Q z) :
    verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      ModelAccepted pay env Q z (bytes b.val) :=
  verify_iff_model_recorded_pure alloc caller hClean

/-- **Headline equivalence exporting `StatementValid` and `InputBytesMatch`** (zero `solana_hash`
axioms): starting from `PublicMatch` and `StatementMatch` alone (without assuming `StatementValid`
or `InputBytesMatch`), acceptance of `verify_unobserved_with_slices (pureDispatch (recordedHandler z))`
holds IFF `StatementValid pub ∧ InputBytesMatch pub o (publicBytes pay env) ∧ ModelAccepted ...`. -/
theorem verify_iff_model_from_publicMatch_pure {Q : ℕ}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace}
    (alloc : VerifierAllocations)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (stmt : StatementMatch pub pay.toStatement)
    (hClean : CleanTrace Q z) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      StatementValid pub ∧
      InputBytesMatch pub o (publicBytes pay env) ∧
      ModelAccepted pay env Q z (bytes b.val) := by
  let H := completion z
  have ht : TraceSound H z := traceSound_completion hClean.consistent
  have hbridge :=
    IffParam.V2.Refine.Iff.recordedHandler_iff_sha_contains H (param_sha_iff H)
      hClean.consistent ht (pub := pub) (o := o) (b := b) (s := s)
  constructor
  · intro okRec
    obtain ⟨okH, hsub, _⟩ := hbridge.mp okRec
    obtain ⟨hValid, hIn, _, r, _, _, _, _, l, log, success, leaves, stops, hwire⟩ :=
      IffParam.V2.Refine.Iff.forward_exports_wireAcceptance_library4 H (param_sha_iff H)
        pay env inputs stmt alloc hClean hsub okH
    exact ⟨hValid, hIn, l, log, success, leaves, r.claims, stops, hwire⟩
  · rintro ⟨hValid, hIn, hMod⟩
    exact (verify_iff_model_recorded_pure alloc ⟨hIn, hValid, stmt⟩ hClean).mpr hMod

theorem verify_iff_model_from_publicMatch {Q : ℕ}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace}
    (alloc : VerifierAllocations)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (stmt : StatementMatch pub pay.toStatement)
    (hClean : CleanTrace Q z) :
    verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      StatementValid pub ∧
      InputBytesMatch pub o (publicBytes pay env) ∧
      ModelAccepted pay env Q z (bytes b.val) :=
  verify_iff_model_from_publicMatch_pure alloc inputs stmt hClean

/-- Specialization of `verify_iff_model_recorded_pure` to any clean lifted `byteRun` trace
(zero `solana_hash` axioms). -/
theorem verify_iff_model_byteRun_pure {Q : ℕ}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest}
    {u : Exchange.User} {y : Words Q} {logL : Log Bytes (RO.Raw (v2 v2EquivFDec))}
    (alloc : VerifierAllocations)
    (caller : CommonCaller pub o pay env)
    (v : Exchange.Lift v2EquivFDec (Pin3Wire.swapUser u) Q (Pin3Wire.mapTrace (byteRun u Q [] y)) logL)
    (okL : Clean (fun _ _ _ => False) logL) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler (byteRun u Q [] y))) pub o b s =
      Result.ok (.Ok ()) ↔
    ModelAccepted pay env Q (byteRun u Q [] y) (bytes b.val) :=
  verify_iff_model_recorded_pure alloc caller (cleanTrace_of_clean_lift v okL)

/-- Specialization of `verify_iff_model_recorded` to any clean lifted `byteRun` trace. -/
theorem verify_iff_model_byteRun {Q : ℕ}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest}
    {u : Exchange.User} {y : Words Q} {logL : Log Bytes (RO.Raw (v2 v2EquivFDec))}
    (alloc : VerifierAllocations)
    (caller : CommonCaller pub o pay env)
    (v : Exchange.Lift v2EquivFDec (Pin3Wire.swapUser u) Q (Pin3Wire.mapTrace (byteRun u Q [] y)) logL)
    (okL : Clean (fun _ _ _ => False) logL) :
    verify_unobserved_with_slices (dispatch (recordedHandler (byteRun u Q [] y))) pub o b s =
      Result.ok (.Ok ()) ↔
    ModelAccepted pay env Q (byteRun u Q [] y) (bytes b.val) :=
  verify_iff_model_byteRun_pure alloc caller v okL

/-- **Five-way interface equivalence under host `SHA H`**:
on any clean trace `z` satisfying `TraceSound H z`, acceptance under `recordedHandler z`,
acceptance under `sha` with `TraceContains`, `Executes (Code.*)` with `TraceContains`,
`LogsWith H (Explicit.*)` with `TraceContains`, and `ModelAccepted` are all logically equivalent. -/
theorem verify_iff_model_all_interfaces {Q : ℕ} {H : Bytes → Block} (h : SHA H)
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace}
    (alloc : VerifierAllocations)
    (caller : CommonCaller pub o pay env)
    (ht : TraceSound H z) (hClean : CleanTrace Q z) :
    (verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      ModelAccepted pay env Q z (bytes b.val)) ∧
    ((verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) ∧
        TraceContains z (value ∘ H) (Requests pub o b s H)) ↔
      ModelAccepted pay env Q z (bytes b.val)) ∧
    ((∃ ps, Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
          pub o b s) ps (.ok (.Ok ())) ∧
        TraceContains z (value ∘ H) (ps.map keyBytes)) ↔
      ModelAccepted pay env Q z (bytes b.val)) ∧
    ((∃ ps, LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
        TraceContains z (value ∘ H) (ps.map keyBytes)) ↔
      ModelAccepted pay env Q z (bytes b.val)) := by
  have h1 : verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      ModelAccepted pay env Q z (bytes b.val) :=
    verify_iff_model_recorded alloc caller hClean
  have hbridge := recordedHandler_iff_sha_contains h hClean.consistent ht (pub := pub) (o := o) (b := b) (s := s)
  have h2 : (verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) ∧
        TraceContains z (value ∘ H) (Requests pub o b s H)) ↔
      ModelAccepted pay env Q z (bytes b.val) := by
    constructor
    · intro ⟨okH, hsub⟩
      obtain ⟨ps, ev, eq⟩ := (verifier_execution H h pub o b s _ (.ok (.Ok ()))).mpr ⟨okH, by simp, rfl⟩
      have hlg := (executes_iff_logsWith h).mp (Explicit.exact_verify_unobserved_with_slices pub o b s ▸ ev)
      exact h1.mp (hbridge.mpr ⟨okH, hsub, ps, ev, hlg, eq⟩)
    · intro hMod
      obtain ⟨okH, hsub, _⟩ := hbridge.mp (h1.mpr hMod)
      exact ⟨okH, hsub⟩
  have h3 : (∃ ps, Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
          pub o b s) ps (.ok (.Ok ())) ∧
        TraceContains z (value ∘ H) (ps.map keyBytes)) ↔
      ModelAccepted pay env Q z (bytes b.val) := by
    constructor
    · rintro ⟨ps, ev, hsub⟩
      obtain ⟨okH, _, eq⟩ := (verifier_execution H h pub o b s (ps.map keyBytes) _).mp ⟨ps, ev, rfl⟩
      rw [← eq] at hsub
      exact h2.mp ⟨okH, hsub⟩
    · intro hMod
      obtain ⟨okH, hsub⟩ := h2.mpr hMod
      obtain ⟨ps, ev, eq⟩ := (verifier_execution H h pub o b s _ (.ok (.Ok ()))).mpr ⟨okH, by simp, rfl⟩
      exact ⟨ps, ev, eq.symm ▸ hsub⟩
  have h4 : (∃ ps, LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
        TraceContains z (value ∘ H) (ps.map keyBytes)) ↔
      ModelAccepted pay env Q z (bytes b.val) := by
    constructor
    · rintro ⟨ps, hlg, hsub⟩
      have ev := (executes_iff_logsWith h).mpr hlg
      rw [Explicit.exact_verify_unobserved_with_slices] at ev
      exact h3.mp ⟨ps, ev, hsub⟩
    · intro hMod
      obtain ⟨ps, ev, hsub⟩ := h3.mpr hMod
      rw [← Explicit.exact_verify_unobserved_with_slices] at ev
      exact ⟨ps, (executes_iff_logsWith h).mp ev, hsub⟩
  exact ⟨h1, h2, h3, h4⟩

/-! ### 4. Exact soundness binding on the SAME model predicate (no strengthening) -/

/-- Exact extraction predicate for a given `WireAcceptance` witness (identical to `Rev.wireMiss`
at the PIN-3 AIR `Payment.Pin3.relation` and `V2Model.Pin3AirRelation`). -/
def ModelExtracts (pay : Payment.Public) (env : Envelope) (Q : ℕ)
    (z : Exchange.Trace) (x : Bytes) : Prop :=
  ∃ (l : List (Fin Q)) (log : Run.Recorded (Pin3Wire.mapTrace z) bF l)
    (success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace z) log i).isSome)
    (leaves : Leaves Bytes) (claims : Bytes) (stops : Stops),
    WireAcceptance log success leaves pay env (Pin3Wire.swapMagic x) claims stops ∧
    let z' := Pin3Wire.mapTrace z
    let a := Online.attempt bF v2Geometry pack₀ z' log success leaves
    let c := Sequential.claim v2Geometry v2Layout z' a
    ∃ wit, extract v2Geometry m (fillScaled v2Layout c.messages (allLeaves v2Geometry v2Layout z' c))
        a.w v2Scan Payment.perm (Payment.Pin3.relation pay.toStatement v2Geometry) = some wit ∧
      Valid (Payment.Pin3.relation pay.toStatement v2Geometry) wit ∧
      V2Model.Pin3AirRelation pay.toStatement v2Geometry wit

/-- `Rev.wireMiss` is literally the non-extractability of a V2-PIN-3 `WireAcceptance` witness
on `Pin3Wire.mapTrace z` and `Pin3Wire.swapMagic x` (exact definitional match with
`ModelAccepted` and `ModelExtracts`). -/
theorem wireMiss_iff_exact (pay : Payment.Public) (env : Envelope) (Q : ℕ) (z : Exchange.Trace) :
    Rev.wireMiss pay env Q z ↔
      Payment.validate pay = some pay.toStatement ∧
      let z' := Pin3Wire.mapTrace z
      ∃ (l : List (Fin Q)) (log : Run.Recorded z' bF l)
        (success : ∀ i, (Online.readCoins bF v2Geometry pack₀ z' log i).isSome)
        (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops),
        WireAcceptance log success leaves pay env (Pin3Wire.swapMagic x) claims stops ∧
        let a := Online.attempt bF v2Geometry pack₀ z' log success leaves
        let c := Sequential.claim v2Geometry v2Layout z' a
        ¬ ∃ wit, extract v2Geometry m (fillScaled v2Layout c.messages (allLeaves v2Geometry v2Layout z' c))
            a.w v2Scan Payment.perm (Payment.Pin3.relation pay.toStatement v2Geometry) = some wit ∧
          Valid (Payment.Pin3.relation pay.toStatement v2Geometry) wit ∧
          V2Model.Pin3AirRelation pay.toStatement v2Geometry wit :=
  Iff.rfl

/-- Verifier-side soundness failure event for fixed `(pay, env)` over arbitrary `(pub, o, b, s)`
satisfying `CommonCaller` (using `pureDispatch`, zero `solana_hash` axioms): translated verifier
accepts under `recordedHandler z`, yet no valid witness is extracted from any `WireAcceptance`
witness for `(bytes b.val)`. -/
def VerifierWireFailure (pay : Payment.Public) (env : Envelope) (Q : ℕ)
    (z : Exchange.Trace) : Prop :=
  Payment.validate pay = some pay.toStatement ∧
  ∃ pub o b s,
    CommonCaller pub o pay env ∧
    verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ∧
    ¬ ModelExtracts pay env Q z (bytes b.val)

/-- On any clean trace `z`, `VerifierWireFailure` directly implies `Rev.wireMiss`
via `verify_iff_model_recorded_pure` (confirming `Rev.wireMiss` matches `ModelAccepted`
and `ModelExtracts` on `V2-PIN-3` wire traces). -/
theorem verifierWireFailure_implies_wireMiss_on_clean {Q : ℕ}
    {pay : Payment.Public} {env : Envelope} {z : Exchange.Trace}
    (alloc : VerifierAllocations) (hClean : CleanTrace Q z)
    (hfail : VerifierWireFailure pay env Q z) :
    Rev.wireMiss pay env Q z := by
  obtain ⟨hval, pub, o, b, s, caller, okRec, noExt⟩ := hfail
  obtain ⟨l, log, success, leaves, claims, stops, hwire⟩ :=
    (verify_iff_model_recorded_pure alloc caller hClean).mp okRec
  refine ⟨hval, l, log, success, leaves, bytes b.val, claims, stops, hwire, ?_⟩
  dsimp only
  intro hwit
  exact noExt ⟨l, log, success, leaves, claims, stops, hwire, hwit⟩

/-- Verifier-side adaptive soundness failure event (even `env` may depend on the oracle trace `z`,
using `pureDispatch`, zero `solana_hash` axioms): translated verifier accepts under
`recordedHandler z` with `CommonCaller`, yet no valid witness is extracted from any
`WireAcceptance` witness for `(bytes b.val)`. -/
def AdaptiveIffFailure (pay : Payment.Public) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate pay = some pay.toStatement ∧
  ∃ pub o b s env,
    CommonCaller pub o pay env ∧
    verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ∧
    ¬ ModelExtracts pay env Q z (bytes b.val)

private theorem wireAcceptance_implies_fwd8_extract {Q : ℕ} {z : Exchange.Trace}
    {pay : Payment.Public} {env : Envelope} {x : Bytes}
    {l : List (Fin Q)} {log : Run.Recorded (Pin3Wire.mapTrace z) bF l}
    {success : ∀ i, (Online.readCoins bF v2Geometry pack₀ (Pin3Wire.mapTrace z) log i).isSome}
    {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops}
    {u : Exchange.User} {logL : Log Bytes (RO.Raw (v2 v2EquivFDec))}
    (v : Exchange.Lift v2EquivFDec u Q (Pin3Wire.mapTrace z) logL)
    (okBook : Clean (fault (Game v2Geometry m)
      (grouped (v2 v2EquivFDec) (Game v2Geometry m) (inRounds v2EquivFDec v2Geometry v2PackingDec))
      (orderedBook8 pay)) logL)
    (hwire : WireAcceptance log success leaves pay env (Pin3Wire.swapMagic x) claims stops) :
    ModelExtracts pay env Q z x := by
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
  have hbase : Fwd8.Pin3.orderedScaledOnlineAccepted v2Geometry bF pack₀ v2ScaledLayout
      z' log success leaves pay env (Pin3Wire.swapMagic x) claims stops (fun i => (ord i).val) :=
    ⟨hparse, htuple, hnodes, hcl0, hcl1,
      ⟨haccOrd.semantic, haccOrd.distinct, haccOrd.first, haccOrd.second, haccOrd.check, haccOrd.final⟩⟩
  -- Transport `orderedScaledRunExtractable_pin3` across `basisF = v2EquivFDec` and `pack₀ = v2PackingDec`
  have hwit : ∃ wit,
      extract v2Geometry m
        (fillScaled v2Layout (Sequential.claim v2Geometry v2Layout z' r).messages
          (allLeaves v2Geometry v2Layout z' (Sequential.claim v2Geometry v2Layout z' r)))
        r.w v2Scan Payment.perm (Payment.Pin3.relation pay.toStatement v2Geometry) = some wit ∧
      Valid (Payment.Pin3.relation pay.toStatement v2Geometry) wit ∧
      V2Model.Pin3AirRelation pay.toStatement v2Geometry wit := by
    have htr : ∀ {e₁ e₂ : Fin orderF ≃ F} (he : e₁ = e₂)
        {p₁ : Packing (v2 e₁) (Game v2Geometry m)} {p₂ : Packing (v2 e₂) (Game v2Geometry m)}
        (hp : he ▸ p₁ = p₂)
        {log₁ : Run.Recorded z' e₁ l}
        {succ₁ : ∀ i, (Online.readCoins e₁ v2Geometry p₁ z' log₁ i).isSome}
        (hacc₁ : Fwd8.Pin3.orderedScaledOnlineAccepted v2Geometry e₁ p₁ v2ScaledLayout z' log₁ succ₁ leaves pay env (Pin3Wire.swapMagic x) claims stops (fun i => (ord i).val))
        {logL' : Log Bytes (RO.Raw (v2 e₂))}
        (v' : Exchange.Lift e₂ u Q z' logL')
        (hpack_q : ∀ f : Fin 1 → Sample, (p₂ .queries f : Sample) = f 0)
        (ok' : Clean (fault (Game v2Geometry m)
          (grouped (v2 e₂) (Game v2Geometry m) (Run.inRounds e₂ v2Geometry p₂))
          (Exchange.book v2Geometry v2Codes (scaledReadPrefix v2Geometry v2ScaledLayout
            (grouped (v2 e₂) (Game v2Geometry m) (Run.inRounds e₂ v2Geometry p₂))
            Exchange.Payload.decode
            (Pin3.orderedScaledAux v2Geometry e₂ v2ScaledLayout pay.toStatement v2Codes
              (Run.inRounds e₂ v2Geometry p₂))))) logL'),
        let a₁ := Online.attempt e₁ v2Geometry p₁ z' log₁ succ₁ leaves
        let c₁ := Sequential.claim v2Geometry v2Layout z' a₁
        ∃ wit, extract v2Geometry m (fillScaled v2Layout c₁.messages (allLeaves v2Geometry v2Layout z' c₁))
            a₁.w v2Scan Payment.perm (Payment.Pin3.relation pay.toStatement v2Geometry) = some wit ∧
          Valid (Payment.Pin3.relation pay.toStatement v2Geometry) wit ∧
          V2Model.Pin3AirRelation pay.toStatement v2Geometry wit := by
      intro e₁ e₂ he p₁ p₂ hp log₁ succ₁ hacc₁ logL' v' hpack_q ok'
      subst he; subst hp
      obtain ⟨hpa, hsc, hnd, _, _, hacc⟩ := hacc₁
      exact orderedScaledRunExtractable_pin3 (env := env) (scan := v2Scan)
        v2ScaledLayout_paths v2Codes hpack_q v' ok'
        (Online.attempt e₁ v2Geometry p₁ z' log₁ succ₁ leaves)
        (Pin3Wire.swapMagic x) claims stops (fun i => (ord i).val)
        hpa (Online.execution e₁ v2Geometry p₁ z' log₁ succ₁ leaves) hsc hnd hacc
    exact htr basisF_eq_v2EquivFDec v2Packing_cast_eq_v2PackingDec hbase v v2PackingDec_queries okBook
  exact ⟨l, log, success, leaves, claims, stops, hwire, hwit⟩

/-- **Headline soundness bound (adaptive `env`, zero `solana_hash` axioms)**:
using the EXACT `ModelAccepted` (`WireAcceptance`) predicate of the iff theorem,
the probability over `y : Words Q` that the translated verifier accepts without a valid
extracted witness is at most `Q * (RO.factor * readLimit) + J Q`. -/
theorem iff_adaptive_soundness_bound (pay : Payment.Public) (alloc : VerifierAllocations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y : Words Q =>
        AdaptiveIffFailure pay Q (byteRun u Q [] y)) ≤
      Q * (RO.factor * readLimit) + J Q := by
  refine le_trans (prob_mono ?_) (Exchange.reduction v2EquivFDec (Pin3Wire.swapUser u) v2Geometry
    (inRounds v2EquivFDec v2Geometry v2PackingDec) (orderedBook8 pay) bch Q)
  intro y hy
  rw [occurs] at hy ⊢
  obtain ⟨_, pub, o, b, s, env, caller, okRec, noExt⟩ := hy
  rintro ⟨logL, ⟨v⟩, okBook⟩
  rw [← show Pin3Wire.mapTrace [] = [] from rfl, ← Pin3Wire.mapTrace_byteRun] at v
  have hMod : ModelAccepted pay env Q (byteRun u Q [] y) (bytes b.val) :=
    (verify_iff_model_byteRun_pure alloc caller v (RO.unmarked okBook)).mp okRec
  obtain ⟨l, log, success, leaves, claims, stops, hwire⟩ := hMod
  exact noExt (wireAcceptance_implies_fwd8_extract v okBook hwire)

/-- **Headline soundness bound (fixed `pay, env`, zero `solana_hash` axioms)**:
directly bounds `VerifierWireFailure pay env Q (byteRun u Q [] y)` via `iff_adaptive_soundness_bound`
(same bound as `Rev.wire_bound` and `v2_online_byteOracle_scanOrder`). -/
theorem iff_soundness_bound (pay : Payment.Public) (env : Envelope) (alloc : VerifierAllocations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (V2.Sound.event fun y : Words Q =>
        VerifierWireFailure pay env Q (byteRun u Q [] y)) ≤
      Q * (RO.factor * readLimit) + J Q := by
  refine le_trans (prob_mono ?_) (iff_adaptive_soundness_bound pay alloc u bch Q)
  intro y hy
  rw [occurs] at hy ⊢
  obtain ⟨hval, pub, o, b, s, caller, okRec, noExt⟩ := hy
  exact ⟨hval, pub, o, b, s, env, caller, okRec, noExt⟩

theorem iff_soundness_bound_at_2_96 (pay : Payment.Public) (env : Envelope)
    (alloc : VerifierAllocations) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Words (2 ^ 96) =>
        VerifierWireFailure pay env (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  (iff_soundness_bound pay env alloc u bch (2 ^ 96)).trans_lt v2_bound_at_2_96

theorem iff_soundness_bound_at_2_127 (pay : Payment.Public) (env : Envelope)
    (alloc : VerifierAllocations) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Words (2 ^ 127) =>
        VerifierWireFailure pay env (2 ^ 127) (byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  (iff_soundness_bound pay env alloc u bch (2 ^ 127)).trans_lt v2_bound_at_2_127

theorem iff_adaptive_soundness_bound_at_2_96 (pay : Payment.Public)
    (alloc : VerifierAllocations) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Words (2 ^ 96) =>
        AdaptiveIffFailure pay (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  (iff_adaptive_soundness_bound pay alloc u bch (2 ^ 96)).trans_lt v2_bound_at_2_96

theorem iff_adaptive_soundness_bound_at_2_127 (pay : Payment.Public)
    (alloc : VerifierAllocations) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Words (2 ^ 127) =>
        AdaptiveIffFailure pay (2 ^ 127) (byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  (iff_adaptive_soundness_bound pay alloc u bch (2 ^ 127)).trans_lt v2_bound_at_2_127

#print axioms param_sha_iff
#print axioms pureDispatch_eq_dispatch
#print axioms param_dispatch_iff
#print axioms commonCaller_iff_publicMatch
#print axioms verify_iff_model_recorded_pure
#print axioms verify_iff_model_recorded
#print axioms verify_iff_model_from_publicMatch_pure
#print axioms verify_iff_model_from_publicMatch
#print axioms verify_iff_model_byteRun_pure
#print axioms verify_iff_model_byteRun
#print axioms verify_iff_model_all_interfaces
#print axioms wireMiss_iff_exact
#print axioms verifierWireFailure_implies_wireMiss_on_clean
#print axioms iff_adaptive_soundness_bound
#print axioms iff_soundness_bound
#print axioms iff_soundness_bound_at_2_96
#print axioms iff_soundness_bound_at_2_127
#print axioms iff_adaptive_soundness_bound_at_2_96
#print axioms iff_adaptive_soundness_bound_at_2_127

end V2.Refine.Iff
end
