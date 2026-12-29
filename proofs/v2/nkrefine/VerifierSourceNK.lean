import nkrefine.ExplicitVerifierNK
import SemanticRunningRefine

/-!
# V2-PIN-8 Verifier Source-Log and Phase Extraction (`VerifierSourceNK`)

Mirrors `FinalSplit`, `FinalLog`, `StateRows`, `OnlinePublic`, `OnlineSlices`,
`PrepPhases`, `PreparedCanonical`, `QueryJoin`, `VerifierFormat`, `Segments`,
`SourceRows`, and `SourceLog` directly for the V2-PIN-8 observed verifier
(`plan_read_state_nk`, `plan_final_nk`, `plan_prep_nk`, `plan_verify_nk`) and
its 74-byte header bijection (`Pin8Wire.swapHeader8`, `Pin8Wire.mapTrace8`).
-/

noncomputable section
namespace V2.NKRefine.VerifierSource

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8
open V2.NKRefine.VerifierLeaf V2.NKRefine.VerifierBlocks V2.NKRefine.VerifierCopy
open V2.NKRefine.Pin8Wire V2.NKRefine.ObservedNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## 1. `ProductCheckNK`, `final_split_nk`, `FinalEvidenceNK`, `FinalEvidenceCanonNK` -/

/-- Exact analogue of `V2.Refine.ProductCheck` calling `AspisV2Pin8`'s `PointWeightsF5W24.at_table_g`. -/
def ProductCheckNK (p : PreparedF5W24) (msg : Slice U8) (geo : QueryGeometryF5) (w : Weights)
    (qs : DrawArray) (coin : Quintic) (current f a : Decic) (q : Quintic) : Prop :=
  ∃ buf digits data view table weights extra combined,
    equality_tables_f5 qs = Result.ok (.Ok (buf, digits)) ∧
    alloc.vec.Vec.as_slice alloc.alloc.Global buf = Result.ok data ∧
    core.array.TryFromSharedArraySlice.try_from 64#usize data = Result.ok view ∧
    core.result.Result.map_err
      (final_sumcheck_checks_f5.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError sha)
      view () = Result.ok (.Ok table) ∧
    final_message_at_g msg table = Result.ok f ∧
    f5w24_weights.PointWeightsF5W24.new p.point_alpha p.z = Result.ok (.Ok weights) ∧
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g
      weights p.alpha p.kappa qs table digits = Result.ok a ∧
    query_weight_mle_pairs_f5 geo qs digits w = Result.ok q ∧
    Quintic.mul q coin = Result.ok extra ∧ Decic.add_f a extra = Result.ok combined ∧
    Decic.mul f combined = Result.ok current

theorem last_comparison_nk {p : PreparedF5W24} {msg : Slice U8} {geo : QueryGeometryF5}
    {w : Weights} {qs : DrawArray} {coin : Quintic} {current f a : Decic} {q : Quintic}
    (test : ProductCheckNK p msg geo w qs coin current f a q)
    (cf : CanonG f) (ca : CanonG a) (cq : CanonF q) (cc : CanonF coin) :
    absG current = absG f * (absG a + algebraMap F G (absF q * absF coin)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ex, ey, ez⟩ := test
  obtain ⟨x, hx, cx, rx⟩ := f_mul q coin cq cc
  rw [ex, Result.ok.injEq] at hx; subst x
  obtain ⟨y, hy, cy, ry⟩ := add_f a _ ca cx
  rw [ey, Result.ok.injEq] at hy; subst y
  obtain ⟨z, hz, _, rz⟩ := g_mul f _ cf cy
  rw [ez, Result.ok.injEq] at hz; subst z
  rw [rz, ry, rx]

theorem final_split_nk (H : Bytes → Block) (h : SHA H)
    (p : PreparedF5W24) (msg : Slice U8) (claim rhs : Decic)
    (geo : QueryGeometryF5) (cert : Slice U8) (s : SolanaDigest) (w : Weights) (ks : List Bytes)
    (run : Returns H (plan_final_nk p msg claim rhs geo cert s w) (.Ok ()) ks) :
    ∃ data coin t d b current qs last f a q,
      let draw := Observed.TranscriptF5_scalar_f { state := p.state, hash := s }
        ROW_CLAIMS (Array.to_slice data) false
      let rounds := Observed.final_rounds_g t cert b
      claims_bytes_g claim rhs = Result.ok data ∧ draw.erase = Result.ok (coin, t) ∧
      Decic.mul_f rhs coin = Result.ok d ∧ Decic.add claim d = Result.ok b ∧
      rounds.erase = Result.ok (.Ok (current, qs), last) ∧
      ks = callsOf draw H ++ callsOf rounds H ∧
      ProductCheckNK p msg geo w qs coin current f a q := by
  unfold plan_final_nk at run
  simp only [Observed.TranscriptF5_resume, plan_return] at run
  obtain ⟨data, ed, run⟩ := (returns_local h).mp run
  obtain ⟨sl, es, run⟩ := (returns_local h).mp run
  change Result.ok (Array.to_slice data) = Result.ok sl at es
  rw [Result.ok.injEq] at es; subst sl
  obtain ⟨⟨coin, t⟩, tail, draw, run, eq⟩ := (returns_bind h).mp run
  obtain ⟨d, em, run⟩ := (returns_local h).mp run
  obtain ⟨b, eb, run⟩ := (returns_local h).mp run
  obtain ⟨⟨r, last⟩, rest, rounds, run, eq'⟩ := (returns_bind h).mp run
  obtain ⟨⟨current, qs⟩, er, run⟩ := pass run (fun _ => rfl)
  obtain ⟨_, et, run⟩ := (returns_local h).mp run
  obtain ⟨⟨buf, digits⟩, et', run⟩ := pass run (fun _ => rfl)
  obtain ⟨v, ev, run⟩ := (returns_local h).mp run
  obtain ⟨view, ew, run⟩ := (returns_local h).mp run
  obtain ⟨_, ex, run⟩ := (returns_local h).mp run
  obtain ⟨table, ex', run⟩ := pass run (fun _ => rfl)
  obtain ⟨f, ef, run⟩ := (returns_local h).mp run
  obtain ⟨_, eu, run⟩ := (returns_local h).mp run
  obtain ⟨weights, eu', run⟩ := pass run (fun _ => rfl)
  obtain ⟨a, ea, run⟩ := (returns_local h).mp run
  obtain ⟨q, eqt, run⟩ := (returns_local h).mp run
  obtain ⟨extra, ee, run⟩ := (returns_local h).mp run
  obtain ⟨combined, ec, run⟩ := (returns_local h).mp run
  obtain ⟨prod, ep, run⟩ := (returns_local h).mp run
  obtain ⟨flag, eg, run⟩ := (returns_local h).mp run
  cases flag
  case true =>
    exact False.elim (by
      have := run.1; change Result.ok (core.result.Result.Err _) = _ at this; simp at this)
  have same := (decic_test prod current).mp eg
  have empty : rest = [] := (returns_pure.mp run).2
  subst prod
  change r = _ at er; rw [er] at rounds
  rw [et'] at et; rw [ex'] at ex; rw [eu'] at eu
  rw [eq', empty, List.append_nil] at eq
  exact ⟨data, coin, t, d, b, current, qs, last, f, a, q, ed, draw, em, eb, rounds, eq,
    buf, digits, v, view, table, weights, extra, combined, et, ev, ew, ex, ef, eu, ea, eqt, ee, ec, ep⟩

/-- Exact analogue of `V2.Refine.FinalEvidence` carrying `ProductCheckNK`. -/
def FinalEvidenceNK (H : Bytes → Block) (p : PreparedF5W24) (msg : Slice U8) (claim rhs : Decic)
    (geo : QueryGeometryF5) (cert : Slice U8) (s : SolanaDigest) (w : Weights) (ks : List Bytes) : Prop :=
  ∃ data coin current qs f a q,
    let st : State := { state := p.state, hash := s }
    let key := absorbKey st ROW_CLAIMS (Array.to_slice data)
    let d := H key
    let t := { st with state := H (suffix d 2) }
    let start := absG claim + absG rhs * algebraMap F G (absF coin)
    let m' := readFinal H (bytes cert.val) 6 0 t start
    claims_bytes_g claim rhs = Result.ok data ∧
    absF coin = ordinaryCoin H d ∧ CanonF coin ∧
    ks = key :: suffix d 1 :: suffix d 2 :: m'.calls ∧ ks.length = 21 ∧
    (∀ j < 6, WellFormed (slice (bytes cert.val) (80 * j) 80)) ∧
    qs.val.map absF = m'.coins ∧
    ProductCheckNK p msg geo w qs coin current f a q ∧
    absG current = runningG (bytes cert.val) (atCoin qs) start 6 ∧
    (CanonG f → CanonG a → CanonF q →
      runningG (bytes cert.val) (atCoin qs) start 6 =
        absG f * (absG a + algebraMap F G (absF q * absF coin)))

/-- Exact analogue of `FinalEvidenceCanon` carrying `ProductCheckNK` and canonical `qs`. -/
def FinalEvidenceCanonNK (H : Bytes → Block) (p : PreparedF5W24) (msg : Slice U8) (claim rhs : Decic)
    (geo : QueryGeometryF5) (cert : Slice U8) (s : SolanaDigest) (w : Weights) (ks : List Bytes) : Prop :=
  ∃ data coin current qs f a q,
    let st : State := { state := p.state, hash := s }
    let key := absorbKey st ROW_CLAIMS (Array.to_slice data)
    let d := H key
    let t := { st with state := H (suffix d 2) }
    let start := absG claim + absG rhs * algebraMap F G (absF coin)
    let m' := readFinal H (bytes cert.val) 6 0 t start
    claims_bytes_g claim rhs = Result.ok data ∧
    absF coin = ordinaryCoin H d ∧ CanonF coin ∧
    ks = key :: suffix d 1 :: suffix d 2 :: m'.calls ∧ ks.length = 21 ∧
    (∀ j < 6, WellFormed (slice (bytes cert.val) (80 * j) 80)) ∧
    qs.val.map absF = m'.coins ∧
    (∀ i < 6, ∃ q', qs.val[i]? = some q' ∧ CanonF q') ∧
    ProductCheckNK p msg geo w qs coin current f a q ∧
    absG current = runningG (bytes cert.val) (atCoin qs) start 6 ∧
    (CanonG f → CanonG a → CanonF q →
      runningG (bytes cert.val) (atCoin qs) start 6 =
        absG f * (absG a + algebraMap F G (absF q * absF coin)))

/-- Exact analogue of `LastRun` carrying `ProductCheckNK`. -/
def LastRunNK (H : Bytes → Block) (r : Values) (s : SolanaDigest) (mid : List Bytes)
    (v : LastValues) : Prop :=
  ∃ data,
    let state : State := { state := r.p.state, hash := s }
    let key := absorbKey state ROW_CLAIMS (Array.to_slice data)
    let d := H key
    let next := { state with state := H (suffix d 2) }
    let start := absG r.claim + absG r.rhs * algebraMap F G (absF v.coin)
    let run := readFinal H (bytes r.cert.val) 6 0 next start
    claims_bytes_g r.claim r.rhs = Result.ok data ∧
    absF v.coin = ordinaryCoin H d ∧ CanonF v.coin ∧
    mid = key :: suffix d 1 :: suffix d 2 :: run.calls ∧
    v.qs.val.map absF = run.coins ∧
    ProductCheckNK r.p r.msg r.geo r.w v.qs v.coin v.current v.f v.a v.q ∧
    absG v.current = runningG (bytes r.cert.val) (atCoin v.qs) start 6

theorem final_evidence_canon_nk (H : Bytes → Block) (h : SHA H)
    (p : PreparedF5W24) (msg : Slice U8) (claim rhs : Decic)
    (geo : QueryGeometryF5) (cert : Slice U8) (s : SolanaDigest) (w : Weights) (ks : List Bytes)
    (run : Returns H (plan_final_nk p msg claim rhs geo cert s w) (.Ok ()) ks)
    (cc : CanonG claim) (cr : CanonG rhs) (len : cert.val.length = 480) :
    FinalEvidenceCanonNK H p msg claim rhs geo cert s w ks := by
  obtain ⟨data, coin, t, d, b, current, qs, last, f, a, q, ed, draw, em, eb, rounds, eq, test⟩ :=
    final_split_nk H h p msg claim rhs geo cert s w ks run
  let st : State := { state := p.state, hash := s }
  obtain ⟨l, ⟨el, log⟩, cl, vl⟩ := scalar_log H h st ROW_CLAIMS (Array.to_slice data) (by simp)
  rw [draw, Result.ok.injEq, Prod.mk.injEq] at el
  obtain ⟨rfl, rfl⟩ := el
  obtain ⟨x, ex, cx, vx⟩ := scale_g _ _ cr cl
  rw [em, Result.ok.injEq] at ex; subst x
  obtain ⟨y, ey, cy, vy⟩ := g_add _ _ cc cx
  rw [eb, Result.ok.injEq] at ey; subst y
  rw [vx] at vy
  rw [log, certificate_log H h cert len _ b cy] at eq
  rw [Observed.back_final_rounds_g] at rounds
  obtain ⟨_, value⟩ := emitted_running H h option_laws cert len _ b current cy qs last rounds
  obtain ⟨out, e, post⟩ := final_rounds H h option_laws cert len _ b cy
  rw [rounds, Result.ok.injEq, Prod.mk.injEq] at e
  rw [← e.1] at post
  obtain ⟨_, res, coins, cqs, count⟩ := post
  have good := (final_count H (Refine.bytes cert.val) 6 0 _ (absG b)).2.2.mp (by rw [res]; rfl)
  rw [vy] at eq coins count value
  have cqs' : ∀ i < 6, ∃ q', qs.val[i]? = some q' ∧ CanonF q' := by
    intro i hi
    have hlt : i < qs.val.length := by rw [qs.property]; exact hi
    exact ⟨qs.val[i], List.getElem?_eq_getElem hlt, cqs _ (List.getElem_mem hlt)⟩
  refine ⟨data, _, current, qs, f, a, q, ed, vl, cl, eq, ?_, ?_, coins, cqs', test, value, ?_⟩
  · rw [eq, List.length_append, count]; rfl
  · simpa only [Nat.zero_add] using good
  · intro cf ca cq
    rw [← value]
    exact last_comparison_nk test cf ca cq cl

theorem final_evidence_nk_of_canon {H : Bytes → Block}
    {p : PreparedF5W24} {msg : Slice U8} {claim rhs : Decic}
    {geo : QueryGeometryF5} {cert : Slice U8} {s : SolanaDigest} {w : Weights} {ks : List Bytes}
    (hc : FinalEvidenceCanonNK H p msg claim rhs geo cert s w ks) :
    FinalEvidenceNK H p msg claim rhs geo cert s w ks := by
  obtain ⟨data, coin, current, qs, f, a, q, h1, h2, h3, h4, h5, h6, h7, _, h9, h10, h11⟩ := hc
  exact ⟨data, coin, current, qs, f, a, q, h1, h2, h3, h4, h5, h6, h7, h9, h10, h11⟩

/-! ## 2. `StateTerminalNK`, `state_rows_terminal_nk`, `state_rows_nk`, `initial_match_nk`, `prep_phases_nk`, `sampled_nk` -/

/-- Exact analogue of `StateTerminal` carrying `AspisV2Pin8`'s `terminal_f5w24`. -/
structure StateTerminalNK (H : Bytes → Block) (pub : PairForestTerminalStatement24)
    (b : Slice U8) (s : SolanaDigest) (alpha : Samples10) (vals : alloc.vec.Vec Quintic)
    (last : Block) (ks : List Bytes) where
  init : Bytes
  pos : Usize
  sum : Quintic
  wide : Array Quintic 17#usize
  tail : Slice U8
  data : Slice U8
  s4 : Slice Quintic
  s5 : Slice (Array Quintic 30#usize)
  rem : Slice Quintic
  claims : Array (Array Quintic 30#usize) 3#usize
  termVal : Quintic
  mask : Quintic
  eta : Quintic
  q1 : Quintic
  q2 : Quintic
  hks : ks = init :: callsOf (Observed.read_rows b s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H
  hrows : (Observed.read_rows b s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)).erase =
    Result.ok (.Ok (pos, last, sum), wide, alpha)
  htail : semanticTail b pos = Result.ok tail
  hparse : parse_record_f5 27#u8 tail = Result.ok (.Ok data)
  hdec : decode_f_slice data (Usize.wrapping_mul 4#usize COLS) = Result.ok (.Ok vals)
  hs4 : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Quintic) vals
    { «end» := Usize.wrapping_mul 3#usize COLS } = Result.ok s4
  hchunks : core.slice.Slice.as_chunks 30#usize s4 = Result.ok (s5, rem)
  htry : core.array.TryFromSharedArraySlice.try_from 3#usize s5 = Result.ok (.Ok claims)
  hterm : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24
    pub claims alpha wide = Result.ok (.Ok termVal)
  hmask : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) vals
    (Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize) = Result.ok mask
  heta : Array.index_usize wide 11#usize = Result.ok eta
  hmul : Quintic.mul eta termVal = Result.ok q1
  hadd : Quintic.add mask q1 = Result.ok q2
  heq : sum = q2

theorem state_rows_terminal_nk (H : Bytes → Block) (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (alpha : Samples10) (vals : alloc.vec.Vec Quintic)
    (last : Block) (ks : List Bytes)
    (run : Returns H (plan_read_state_nk pub slices b s) (.Ok (alpha, vals, last)) ks) :
    Nonempty (StateTerminalNK H pub b s alpha vals last ks) := by
  unfold plan_read_state_nk at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  split at run
  · simp [returns_pure] at run
  obtain ⟨root, _, run⟩ := (returns_local h).mp run
  cases slices
  case' none =>
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := pass_value run (fun _ => rfl)
    simp only [Aeneas.Std.lift, returns_ok] at run
  case' some cps =>
    simp only [Aeneas.Std.lift, returns_ok] at run
    repeat' obtain ⟨_, _, run⟩ := (returns_local h).mp run
  all_goals
    obtain ⟨post, start, run⟩ := returns_hash h run
    obtain ⟨⟨r, wide, alpha1⟩, suffix, rows, run, order⟩ := (returns_bind h).mp run
    obtain ⟨⟨pos, z, sum⟩, rfl, run⟩ := pass_value run (fun _ => rfl)
    obtain ⟨tail, ht, run⟩ := (returns_local h).mp run
    obtain ⟨_, hp, run⟩ := (returns_local h).mp run
    obtain ⟨data, ed, run⟩ := pass_value run (fun _ => rfl)
    rw [ed] at hp
    simp only [returns_ok] at run
    obtain ⟨_, hd, run⟩ := (returns_local h).mp run
    obtain ⟨v, ev, run⟩ := pass_value run (fun _ => rfl)
    rw [ev] at hd
    simp only [returns_ok] at run
    obtain ⟨s4, hs4, run⟩ := (returns_local h).mp run
    obtain ⟨⟨s5, rem⟩, hchunks, run⟩ := (returns_local h).mp run
    obtain ⟨r5, htry, run⟩ := (returns_local h).mp run
    obtain ⟨r6, hmap1, run⟩ := (returns_local h).mp run
    obtain ⟨claims, ecl, run⟩ := pass_value run (fun _ => rfl)
    obtain ⟨r7, hterm, run⟩ := (returns_local h).mp run
    obtain ⟨r8, hmap2, run⟩ := (returns_local h).mp run
    obtain ⟨termVal, etv, run⟩ := pass_value run (fun _ => rfl)
    simp only [returns_ok] at run
    obtain ⟨mask, hmask, run⟩ := (returns_local h).mp run
    obtain ⟨eta, heta, run⟩ := (returns_local h).mp run
    obtain ⟨q1, hmul, run⟩ := (returns_local h).mp run
    obtain ⟨q2, hadd, run⟩ := (returns_local h).mp run
    obtain ⟨neq, hneq, run⟩ := (returns_local h).mp run
    split at run
    · simp [returns_pure] at run
    rename_i hfalse
    have hneq_f : neq = false := by cases neq; rfl; exact absurd rfl hfalse
    subst hneq_f
    obtain ⟨eq, rfl⟩ := returns_pure.mp run
    cases eq
    rw [ecl] at hmap1
    have htry_ok : r5 = .Ok claims := by
      cases r5 with
      | Ok x => simp [core.result.Result.map_err] at hmap1; rw [hmap1]
      | Err e => simp [core.result.Result.map_err,
          f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once] at hmap1
    rw [htry_ok] at htry
    rw [etv] at hmap2
    have hterm_ok : r7 = .Ok termVal := by
      cases r7 with
      | Ok x => simp [core.result.Result.map_err] at hmap2; rw [hmap2]
      | Err e => simp [core.result.Result.map_err,
          f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once] at hmap2
    rw [hterm_ok] at hterm
    have hsum_eq : sum = q2 := by
      have heq_fn : Quintic.Insts.CoreCmpPartialEqQuintic.eq sum q2 = Result.ok (decide (sum.val = q2.val)) := by
        unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
        have hlen : sum.val.length = q2.val.length := by rw [sum.property, q2.property]
        rw [ite_eq_left (show sum.length = q2.length from hlen)]
        exact all_eq _ _ hlen
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hneq
      simp only [heq_fn, bind_tc_ok, Result.ok.injEq, decide_eq_false_iff_not, not_not,
        decide_eq_true_eq] at hneq
      exact (Array.eq_iff sum q2).mpr hneq
    rw [start, order, List.append_nil]
    exact ⟨⟨_, pos, sum, wide, tail, data, s4, s5, rem, claims, termVal, mask, eta, q1, q2,
      rfl, rows, ht, hp, hd, hs4, hchunks, htry, hterm, hmask, heta, hmul, hadd, hsum_eq⟩⟩

/-- Exact analogue of `V2.Refine.state_rows` for `plan_read_state_nk` (produces the SAME `StateRows`). -/
theorem state_rows_nk (H : Bytes → Block) (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (alpha : Samples10) (vals : alloc.vec.Vec Quintic)
    (last : Block) (ks : List Bytes)
    (run : Returns H (plan_read_state_nk pub slices b s) (.Ok (alpha, vals, last)) ks) :
    StateRows H b s alpha vals last ks := by
  obtain ⟨st⟩ := state_rows_terminal_nk H h pub slices b s alpha vals last ks run
  exact ⟨st.init, st.pos, st.sum, st.wide, st.tail, st.data, st.hks, st.hrows, st.htail, st.hparse, st.hdec⟩

theorem domain_header_nk :
    bytes r1_wire.DOMAIN.val ++ bytes AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG.val ++
      [0] ++ le32 2037 = pin8Header := by
  rw [r1_wire.DOMAIN, pin8_domain_tag_bytes]
  rfl

theorem domain_lengths_nk :
    r1_wire.DOMAIN.len = 42#usize ∧
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG.len = 27#usize ∧
    r1_wire.DOMAIN.val.length = 42 ∧
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG.val.length = 27 := by
  refine ⟨domain_lengths.1, ?_, domain_lengths.2.2.1, ?_⟩
  · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG Slice.len; rfl
  · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG; rfl

def publicPartsNK (v : alloc.vec.Vec U8) (root : Slice U8) : Parts :=
  Array.to_slice (Array.make 6#usize [r1_wire.DOMAIN,
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.DOMAIN_TAG,
    Array.to_slice (Array.make 1#usize [0#u8]),
    Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 (alloc.vec.Vec.len v))),
    alloc.vec.Vec.deref v, root])

theorem public_key_nk (v : alloc.vec.Vec U8) (root : Slice U8) (len : v.val.length = 2037) :
    keyBytes (publicPartsNK v root) = pin8Header ++ bytes v.val ++ bytes root.val := by
  have eq : (UScalar.cast .U32 (alloc.vec.Vec.len v)).val = 2037 := by
    have e : (alloc.vec.Vec.len v).val = 2037 := by simpa using len
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [e]; decide), e]
  simp only [publicPartsNK, keyBytes, Array.val_to_slice, Array.make_val, List.flatMap_cons,
    List.flatMap_nil, word_bytes, eq, ← domain_header_nk, List.append_assoc, List.append_nil]
  simp [alloc.vec.Vec.deref, show bytes [0#u8] = [0] from rfl]

theorem state_public_nk {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (b : Slice U8) (s : SolanaDigest) (x : Bytes)
    (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    {a ks} (run : Returns H (plan_read_state_nk pub none b s) (.Ok a) ks) :
    ∃ v, PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v) ∧
      (bytes v.val).length = 2037 ∧
      ks.head? = some (pin8Header ++ bytes v.val ++ slice x 16 32) := by
  unfold plan_read_state_nk at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  split at run
  · simp [returns_pure] at run
  obtain ⟨root, read, run⟩ := (returns_local h).mp run
  obtain ⟨res, er, run⟩ := (returns_local h).mp run
  obtain ⟨mapped, em, run⟩ := (returns_local h).mp run
  obtain ⟨v, eq, run⟩ := pass_value run (fun _ => rfl)
  rw [eq] at em
  have e : res = .Ok v := by
    cases res with
    | Err u =>
      simp [core.result.Result.map_err,
        read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once] at em
    | Ok u => simpa [core.result.Result.map_err] using em
  rw [e] at er
  have size := public_length er
  simp only [Aeneas.Std.lift, returns_ok] at run
  obtain ⟨post, start, _⟩ := returns_hash h run
  refine ⟨v, er, by rw [bytes_length, size], ?_⟩
  rw [start, List.head?_cons]
  exact congrArg some ((public_key_nk v root size).trans (by rw [root_prefix b root x wire len read]))

theorem state_supplied_nk {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (b : Slice U8) (s : SolanaDigest) (x : Bytes)
    (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    {a ks c} (sizes : SliceSizes c)
    (run : Returns H (plan_read_state_nk pub (some c) b s) (.Ok a) ks) :
    ks.head? = some (pin8Header ++ supplied pub c ++ slice x 16 32) := by
  unfold plan_read_state_nk at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  split at run
  · simp [returns_pure] at run
  obtain ⟨root, read, run⟩ := (returns_local h).mp run
  obtain ⟨ld, lt, dl, tl⟩ := domain_lengths_nk
  have size := total_length sizes
  unfold total at size
  simp only [Aeneas.Std.lift, returns_ok, size, ld, lt,
    usize_wrapping_add_eq 0#usize 42#usize 42#usize rfl] at run
  obtain ⟨⟨_, _⟩, a, run⟩ := (returns_local h).mp run
  obtain ⟨_, b₁, run⟩ := (returns_local h).mp run
  simp only [returns_ok, usize_wrapping_add_eq 42#usize 27#usize 69#usize rfl] at run
  obtain ⟨⟨_, _⟩, d, run⟩ := (returns_local h).mp run
  obtain ⟨_, e, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, f, run⟩ := (returns_local h).mp run
  simp only [returns_ok, usize_wrapping_add_eq 69#usize 1#usize 70#usize rfl,
    usize_wrapping_add_eq 70#usize 4#usize 74#usize rfl] at run
  obtain ⟨⟨_, _⟩, g, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, i, run⟩ := (returns_local h).mp run
  simp only [returns_ok, usize_wrapping_add_eq 74#usize 8#usize 82#usize rfl] at run
  obtain ⟨⟨_, _⟩, k, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, l, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, m, run⟩ := (returns_local h).mp run
  obtain ⟨⟨_, _⟩, n, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, o, run⟩ := (returns_local h).mp run
  obtain ⟨⟨_, _⟩, p, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, q, run⟩ := (returns_local h).mp run
  obtain ⟨hdr, r, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨post, start, _⟩ := returns_hash h run
  have h₁ := wrote_prefix (p := []) (by simp) a b₁ (by simp [dl]) (by decide)
  have h₂ := wrote_prefix h₁ d e (by simp [tl]) (by decide)
  have h₃ := wrote_byte h₂ f (by decide)
  have h₄ := wrote_prefix (i := 70#usize) h₃ g i (by simp) (by decide)
  have h₅ := wrote_prefix h₄ k l (by simp) (by decide)
  have h₆ := wrote_byte (p := []) (by simp) m (by decide)
  have h₇ := wrote_prefix (i := 1#usize) h₆ n o (by simp) (by decide)
  have h₈ := wrote_prefix h₇ p q (by simp) (by decide)
  rw [List.take_of_length_le (by simp)] at h₈
  have hu := read_header r
  rw [UScalar.ofNatCore_val_eq] at h₅
  rw [start, List.head?_cons]
  simp only [keyBytes, Array.val_to_slice, Array.make_val, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hu, h₅, h₈, root_prefix b root x wire len read]
  rw [← domain_header_nk, ← show Refine.bytes (core.num.U32.to_le_bytes 2037#u32).val = le32 2037 from word_bytes _]
  simp only [supplied, identifier, laneBytes, Array.make_val, List.nil_append,
    Refine.bytes, List.map_append, List.append_assoc]
  rfl

theorem initial_match_nk {H : Bytes → Block} (h : SHA H) {pub o data b s g p ks}
    (matchPub : PublicMatch pub o data) (len : b.val.length = 65372)
    (prep : Returns H (plan_prep_nk pub o (b : Slice U8) s
      (Array.repeat 30#usize Decic.ZERO)) (.Ok p, g) ks) :
    data.length = 2037 ∧ ks.head? = some (pin8Header ++ data ++ slice (bytes b.val) 16 32) := by
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  obtain ⟨sem, es, sz, wire⟩ := region b 16#usize 8040#usize 8024 (by simp) (by simp; omega)
  simp only [plan_prep_nk, semantic_start, size,
    Aeneas.Std.lift, returns_ok, semantic_end, es] at prep
  obtain ⟨state, _, er, run, e⟩ := (returns_bind h).mp prep
  cases state with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨v, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1; simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok val =>
    rw [e]
    cases o with
    | none =>
      obtain ⟨v, ev, hlen, head⟩ := state_public_nk h pub sem s _ sz wire ⟨er, rfl⟩
      rw [← matchPub v ev]
      exact ⟨hlen, by simp [List.head?_append, head]⟩
    | some c =>
      rw [← matchPub.2]
      have head := state_supplied_nk h pub sem s _ sz wire matchPub.1 ⟨er, rfl⟩
      exact ⟨supplied_length pub matchPub.1, by simp [List.head?_append, head]⟩

theorem prep_phases_nk (H : Bytes → Block) (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (g g' : BatchValues) (p : PreparedF5W24) (ks : List Bytes)
    (len : b.val.length = 65372)
    (run : Returns H (plan_prep_nk pub slices b s g) (.Ok p, g') ks) :
    PrepPhases H b s p g' ks := by
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [plan_prep_nk, semantic_start, size,
    ood_start, inactive_start, round0_start, folded_start, final_start, openings_start,
    Aeneas.Std.lift, returns_ok, semantic_end] at run
  obtain ⟨sem, es, run⟩ := (returns_local h).mp run
  obtain ⟨state, _, er, run, e0⟩ := (returns_bind h).mp run
  rcases state with ⟨a, vals, last⟩ | err
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨v, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1; simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok, row27_start] at run
  obtain ⟨tail, et, run⟩ := (returns_local h).mp run
  have window := semantic_window h b sem tail s len es et a vals last _
    (state_rows_nk H h pub slices sem s a vals last _ ⟨er, rfl⟩)
  obtain ⟨o, _, sample, run, e1⟩ := (returns_bind h).mp run
  rcases o with _ | ⟨z, seed⟩
  · simp [returns_pure] at run
  iterate 6 obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨ood, eo, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨inactive, _, run⟩ := (returns_local h).mp run
  rcases inactive with _ | d
  · simp [returns_pure] at run
  simp only [returns_ok] at run
  obtain ⟨first, ef, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨second, ec, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨final, el, run⟩ := (returns_local h).mp run
  obtain ⟨st, _, start, run, e2⟩ := (returns_bind h).mp run
  obtain ⟨⟨batch, t₁⟩, _, r30, run, e3⟩ := (returns_bind h).mp run
  obtain ⟨data, ed, run⟩ := (returns_local h).mp run
  obtain ⟨⟨k, t₂⟩, _, r31, run, e4⟩ := (returns_bind h).mp run
  obtain ⟨⟨u, t₃⟩, _, r32, run, e5⟩ := (returns_bind h).mp run
  obtain ⟨⟨v, t₄⟩, _, r33, run, e6⟩ := (returns_bind h).mp run
  obtain ⟨⟨q, t₅⟩, _, r34, run, e7⟩ := (returns_bind h).mp run
  cases q with
  | Err err =>
    simp only [returns_ok] at run
    obtain ⟨val, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1; simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok indices =>
    simp only [returns_ok] at run
    obtain ⟨⟨rho, t₆⟩, _, r35, run, e8⟩ := (returns_bind h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨eq, empty⟩ := returns_pure.mp run
    cases eq
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, empty, List.append_nil]
    exact ⟨_, vals, tail, last, seed, ood, data, first, second, final, st, t₁, t₂, t₃, t₄, t₅, t₆, u, v,
      window, eo, ed, ef, ec, el, rfl, rfl, _, _, _, _, _, _, _, _, ⟨sample, rfl⟩, ⟨start, rfl⟩,
      ⟨r30, rfl⟩, ⟨r31, rfl⟩, ⟨r32, rfl⟩, ⟨r33, rfl⟩, ⟨r34, rfl⟩, ⟨r35, rfl⟩, rfl⟩

theorem prep_has_state_terminal_nk {H : Bytes → Block} (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (g0 g : BatchValues) (p : PreparedF5W24) (pre : List Bytes)
    (_len : b.val.length = 65372)
    (run : Returns H (plan_prep_nk pub slices b s g0) (.Ok p, g) pre) :
    ∃ sem initial vals last rest,
      sectionAt b 16#usize 8040#usize = Result.ok sem ∧
      pre = initial ++ rest ∧
      Nonempty (StateTerminalNK H pub sem s p.point_alpha vals last initial) := by
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [plan_prep_nk, semantic_start, size,
    ood_start, inactive_start, round0_start, folded_start, final_start, openings_start,
    Aeneas.Std.lift, returns_ok, semantic_end] at run
  obtain ⟨sem, es, run⟩ := (returns_local h).mp run
  obtain ⟨state, rest, er, run, e0⟩ := (returns_bind h).mp run
  rcases state with ⟨alpha, vals, last⟩ | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok, row27_start] at run
    have hst := state_rows_terminal_nk H h pub slices sem s alpha vals last _ ⟨er, rfl⟩
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨o, _, _, run, _⟩ := (returns_bind h).mp run
    rcases o with _ | ⟨z, seed⟩
    · simp [returns_pure] at run
    iterate 6 obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨inactive, _, run⟩ := (returns_local h).mp run
    rcases inactive with _ | d
    · simp [returns_pure] at run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨⟨q, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    cases q with
    | Err err =>
      simp only [returns_ok] at run
      obtain ⟨_, hv, run⟩ := (returns_local h).mp run
      have eq := (returns_pure.mp run).1; simp at eq
      simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hv
    | Ok indices =>
      simp only [returns_ok] at run
      obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
      obtain ⟨_, _, run⟩ := (returns_local h).mp run
      obtain ⟨eq, _⟩ := returns_pure.mp run
      cases eq
      exact ⟨sem, _, vals, last, rest, es, e0, hst⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨_, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1; simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv

theorem prepared_canonical_nk (H : Bytes → Block) (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (g g' : BatchValues) (p : PreparedF5W24) (ks : List Bytes)
    (valid : wireChecks (bytes b.val)) (ck : CanonF p.kappa)
    (run : Returns H (plan_prep_nk pub slices b s g) (.Ok p, g') ks) :
    CanonG p.claim := by
  have len := valid.1.1; rw [bytes_length] at len
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [plan_prep_nk, semantic_start, size,
    ood_start, inactive_start, round0_start, folded_start, final_start, openings_start,
    Aeneas.Std.lift, returns_ok, semantic_end] at run
  obtain ⟨sem, es, run⟩ := (returns_local h).mp run
  obtain ⟨state, _, er, run, e0⟩ := (returns_bind h).mp run
  rcases state with ⟨a, vals, last⟩ | err
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨v, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1; simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok, row27_start] at run
  obtain ⟨tail, et, run⟩ := (returns_local h).mp run
  have window := semantic_window h b sem tail s len es et a vals last _
    (state_rows_nk H h pub slices sem s a vals last _ ⟨er, rfl⟩)
  obtain ⟨o, _, sample, run, e1⟩ := (returns_bind h).mp run
  rcases o with _ | ⟨z, seed⟩
  · simp [returns_pure] at run
  iterate 6 obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨ood, eo, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨encoded, _, run⟩ := (returns_local h).mp run
  obtain ⟨inactive, ei, run⟩ := (returns_local h).mp run
  rcases inactive with _ | d
  · simp [returns_pure] at run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨batch, _⟩, _, r30, run, _⟩ := (returns_bind h).mp run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨⟨k, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
  obtain ⟨⟨q, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
  cases q with
  | Err err =>
    simp only [returns_ok] at run
    obtain ⟨val, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1; simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok indices =>
    simp only [returns_ok] at run
    obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨claim, ec, run⟩ := (returns_local h).mp run
    obtain ⟨eq, _⟩ := returns_pure.mp run
    cases eq
    obtain ⟨_, _, _, _, _, _, _, decoded, _⟩ := window
    obtain ⟨_, e, _, c⟩ := g_decode option_laws encoded
    rw [ei, Result.ok.injEq] at e
    exact batch_canonical decoded (ood_canonical valid eo) ck (c d e.symm) ec

theorem sampled_nk (H : Bytes → Block) (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (g g' : BatchValues) (p : PreparedF5W24)
    (ks tail : List Bytes) (valid : wireChecks (bytes b.val))
    (run : Returns H (plan_prep_nk pub slices b s g) (.Ok p, g') ks) :
    ∃ lines, Sampled H (ks ++ tail) b p.queries lines := by
  have len := valid.1.1; rw [bytes_length] at len
  obtain ⟨l0, _, _, _, _, _, _, _, _, final, _, _, _, _, t₄, t₅, _, _, _,
    _, _, _, _, _, el, _, _, l27, ls, l30, l31, l32, l33, l34, l35,
    _, _, _, _, _, _, r34, r35, hks⟩ := prep_phases_nk H h pub slices b s g g' p ks len run
  obtain ⟨flen, fr⟩ := final_frame b final valid el
  obtain ⟨u, v, last, ⟨er, log⟩, good, _, scan⟩ := query_schedule H h t₄ final (by omega)
  have hr34 := r34.1
  rw [Observed.back_TranscriptF5_queries] at er hr34
  rw [hr34, Result.ok.injEq, Prod.mk.injEq] at er
  have full : v = 21#usize := by by_contra ne; simp [queryResult, ne] at er
  subst v
  have same : u = p.queries := by simpa [queryResult] using er.1.symm
  subst u
  obtain ⟨lines, atLines⟩ := array_lines _ good
  let pre := l0 ++ l27 ++ ls ++ l30 ++ l31 ++ l32 ++ l33
  let post := l35 ++ tail
  have eq : ks ++ tail = pre ++ (absorbKey t₄ 34#u8 final ::
      queryCalls H (last.val + 1) (H (absorbKey t₄ 34#u8 final))) ++ post := by
    rw [hks, ← r34.2, log]
    simp only [pre, post, List.append_assoc]
  refine ⟨lines, atLines, good.2.1, t₄, final, last, pre, post, eq, ?_, ?_⟩
  · intro claims stops e script pos
    rw [← e]
    exact logged_step H _ claims t₄ final (fr claims) stops _ _ post (by rw [e]; exact eq) script pos
  · intro probe record
    obtain ⟨set, r, m⟩ := line_scan H _ _ _ scan probe record
    exact ⟨set, r, m, by rw [← Finset.card_map (f := lineIndex), m, count_seen good]; rfl⟩

/-! ## 3. `verifier_format_nk`, `verifier_segments_nk`, `SourceNK`, `source_rows_nk`, `source_log_nk` -/

theorem verifier_format_nk (pub : PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (run : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      sha pub slices b s = Result.ok (.Ok ())) :
    wireChecks (bytes b.val) := by
  by_contra bad
  have fail : parse_shape_f5 b = Result.ok (.Err .Parse) ∨
      (parse_shape_f5 b = Result.ok (.Ok ()) ∧ canonical_scan_f5 b = Result.ok (.Err .Parse)) := by
    rw [wire_checks] at bad
    by_cases head : wireHead (bytes b.val)
    · have size := head.1; rw [bytes_length] at size
      have no : ¬ scanned (bytes b.val) := fun h => bad ⟨head, h⟩
      exact Or.inr ⟨by rw [parse_shape, ite_eq_left head],
        by rw [canonical_scan b (by omega), ite_eq_right no]⟩
    · exact Or.inl (by rw [parse_shape, ite_eq_right head])
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices at run
  simp only [eq_aspis_r1_cost_probe_f5w24_format_parse_shape_f5,
    eq_aspis_r1_cost_probe_f5w24_format_canonical_scan_f5] at run
  rcases fail with a | ⟨a, c⟩
  · simp only [a, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] at run
    rw [Result.ok.injEq] at run; cases run
  · simp only [a, c, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] at run
    rw [Result.ok.injEq] at run; cases run

theorem verifier_segments_nk (H : Bytes → Block) (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (ks : List Bytes)
    (run : Returns H (plan_verify_nk pub slices b s) (.Ok ()) ks) :
    let prep := plan_prep_nk pub slices b s (Array.repeat 30#usize Decic.ZERO)
    ∃ p g msg claim rhs geo cert w root,
      let checks := plan_final_nk p msg claim rhs geo cert s w
      let trees := Observed.merged_merkle_f5 b p root s
      Relations b p g msg claim rhs geo cert w root ∧
      prep.erase = Result.ok (.Ok p, g) ∧ checks.erase = Result.ok (.Ok ()) ∧
      trees.erase = Result.ok (.Ok ()) ∧
      ks = callsOf prep H ++ callsOf checks H ++ callsOf trees H := by
  intro prep
  unfold plan_verify_nk at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨_, _, run⟩ := pass run (fun _ => rfl)
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  obtain ⟨_, _, run⟩ := pass run (fun _ => rfl)
  obtain ⟨⟨v, g⟩, ts, start, run, eq⟩ := (returns_bind h).mp run
  obtain ⟨p, ep, run⟩ := pass run (fun _ => rfl)
  simp only [geo_start, openings_start, nodes_start, round0_start, folded_start, round1_start,
    final_start, cert_start, cert_size, returns_ok] at run
  obtain ⟨hints, eh, run⟩ := (returns_local h).mp run
  obtain ⟨_, eg, run⟩ := (returns_local h).mp run
  obtain ⟨geo, eg', run⟩ := pass run (fun _ => rfl)
  obtain ⟨w, ew, run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨opens, eo, run⟩ := (returns_local h).mp run
  obtain ⟨_, ej, run⟩ := (returns_local h).mp run
  obtain ⟨proj, ej', run⟩ := pass run (fun _ => rfl)
  obtain ⟨_, ek, run⟩ := (returns_local h).mp run
  obtain ⟨joint, ek', run⟩ := pass run (fun _ => rfl)
  obtain ⟨⟨lhs, other, rhs⟩, eline, run⟩ := (returns_local h).mp run
  obtain ⟨flag, eflag, run⟩ := (returns_local h).mp run
  cases flag
  case true =>
    exact False.elim (by
      have := run.1; change Result.ok (core.result.Result.Err _) = _ at this; simp at this)
  have same := (decic_test lhs other).mp eflag
  simp only [Bool.false_eq_true, ↓reduceIte, returns_ok] at run
  obtain ⟨r0, e0, run⟩ := (returns_local h).mp run
  obtain ⟨d0, ed0, run⟩ := (returns_local h).mp run
  obtain ⟨_, ea, run⟩ := (returns_local h).mp run
  obtain ⟨first, ea', run⟩ := pass run (fun _ => rfl)
  simp only [returns_ok] at run
  obtain ⟨r1, e1, run⟩ := (returns_local h).mp run
  obtain ⟨d1, ed1, run⟩ := (returns_local h).mp run
  obtain ⟨_, eb, run⟩ := (returns_local h).mp run
  obtain ⟨claim, eb', run⟩ := pass run (fun _ => rfl)
  obtain ⟨msg, em, run⟩ := (returns_local h).mp run
  simp only [returns_ok, cert_end] at run
  obtain ⟨last, el, run⟩ := (returns_local h).mp run
  obtain ⟨cert, ec, run⟩ := (returns_local h).mp run
  obtain ⟨v, us, fin, run, eq'⟩ := (returns_bind h).mp run
  obtain ⟨⟨⟩, ev, run⟩ := pass run (fun _ => rfl)
  obtain ⟨folded, ef, run⟩ := (returns_local h).mp run
  obtain ⟨arr, ear, run⟩ := (returns_local h).mp run
  obtain ⟨root, er, run⟩ := (returns_local h).mp run
  rw [ep] at start; rw [ev] at fin
  refine ⟨p, g, msg, claim, rhs, geo, cert, w, root, ?_, start, fin, run.1, ?_⟩
  · rw [eg'] at eg; rw [ej'] at ej; rw [ek'] at ek; rw [ea'] at ea; rw [eb'] at eb
    rw [← same] at eline
    have lastEq : last = 64952#usize := by
      change Result.ok 64952#usize = Result.ok last at el
      simpa only [Result.ok.injEq] using el.symm
    rw [lastEq] at ec
    exact ⟨hints, opens, proj, joint, lhs, r0, d0, first, r1, d1, folded, arr,
      eh, eg, ew, eo, ej, ek, eline, e0, ed0, ea, e1, ed1, eb, em, ec, ef, ear, er⟩
  · rw [eq, eq', run.2, List.append_assoc]

/-- Complete source-log structure for `AspisV2Pin8`, matching `V2.Refine.OnlineProof.Source`. -/
structure SourceNK (H : Bytes → Block) (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest) (ks : List Bytes)
    (r : Values) : Prop where
  wire : wireChecks (bytes b.val)
  coins : PreparedCoins r.p r.g
  sample : Sampled H ks b r.p.queries r.lines
  rel : Relations b r.p r.g r.msg r.claim r.rhs r.geo r.cert r.w r.root
  canonical : CanonG r.p.claim ∧ CanonG r.claim ∧ CanonG r.rhs
  pair : r.p.alpha.val = [r.u, r.v]
  folds : absG r.claim = foldedClaim (bytes b.val) (absG r.p.claim) (absG r.u) (absG r.v)
  claims₀ : readG r.claims 0 = absG r.claim
  claims₁ : readG r.claims 1 = absG r.rhs
  phases : ∃ pre mid, let trees := Observed.merged_merkle_f5 b r.p r.root s
    ks = pre ++ mid ++ callsOf trees H ∧
    Returns H (plan_prep_nk pub o b s (Array.repeat 30#usize Decic.ZERO)) (.Ok r.p, r.g) pre ∧
    FinalEvidenceNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid ∧
    trees.erase = Result.ok (.Ok ())

/-! ## 4. `Pin8Wire` transport lemmas for `parseProof`, `StopsValid`, `ScanTest`, and `Merge` -/

theorem mapTrace8_input {Q : ℕ} (t : Trace) (a : Fin Q) :
    input (mapTrace8 t) a = swapHeader8 (input t a) := by
  unfold input Exchange.entry mapTrace8
  rw [← List.map_drop, List.head?_map]
  cases (t.drop (Q - (a.val + 1))).head? with
  | none => simp [swapHeader8_of_len_ne (by decide : ([] : Bytes).length ≠ 2143)]
  | some p => rfl

theorem mapTrace8_output {Q : ℕ} (t : Trace) (a : Fin Q) :
    output (mapTrace8 t) a = output t a := by
  unfold output Exchange.entry mapTrace8
  rw [← List.map_drop, List.head?_map]
  cases (t.drop (Q - (a.val + 1))).head? <;> rfl

theorem mapTrace8_lookup_fixed (t : Trace) {k : Bytes} (hfix : swapHeader8 k = k) :
    (mapTrace8 t).lookup k = t.lookup k := by
  have h := mapTrace8_lookup t k
  rwa [hfix] at h

theorem absorbed_mapTrace8 {Q : ℕ} (t : Trace) (k : Script Q) (r : ℕ) :
    absorbed (mapTrace8 t) k r = absorbed t k r := by
  unfold absorbed; exact mapTrace8_output t _

theorem truncated_mapTrace8 (t : Trace) (d : Digest) (last : Fin 8) :
    OnlineProof.truncated (mapTrace8 t) d last = OnlineProof.truncated t d last := by
  have hst : ∀ n : ℕ, scanState (mapTrace8 t) d n = scanState t d n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold scanState; rw [ih]; unfold advance
      have hlen : (octets (scanState t d k) ++ [2]).length = 33 := by
        have hd : (octets (scanState t d k)).length = 32 := List.length_ofFn
        simp [List.length_append, hd]
      exact congrArg (fun o => o.getD 0)
        (mapTrace8_lookup_fixed t (swapHeader8_of_len_ne (by rw [hlen]; decide)))
  funext j; unfold OnlineProof.truncated; split_ifs
  · unfold scanWord; rw [hst j.val]
    have hlen : (octets (scanState t d j.val) ++ [1]).length = 33 := by
      have hd : (octets (scanState t d j.val)).length = 32 := List.length_ofFn
      simp [List.length_append, hd]
    exact mapTrace8_lookup_fixed t (swapHeader8_of_len_ne (by rw [hlen]; decide))
  · rfl

theorem scanTest_mapTrace8 {t : Trace} {d : Digest} {last : Fin 8} {q : Keys}
    (h : ScanTest t d last q) : ScanTest (mapTrace8 t) d last q := by
  obtain ⟨set, hs, hsame⟩ := h
  exact ⟨set, by rw [truncated_mapTrace8]; exact hs, hsame⟩

theorem stopsValid_mapTrace8 {Q : ℕ} {t : Trace} {k : Script Q} {s : Stops}
    (h : StopsValid basisF t k s) : StopsValid basisF (mapTrace8 t) k s := by
  refine ⟨fun i j hle => ?_, ?_⟩
  · have h1 := h.1 i j hle
    rw [absorbed_mapTrace8]
    obtain ⟨u, hu, hiff⟩ := h1
    refine ⟨u, ?_, hiff⟩
    unfold retryWord at hu ⊢
    have hlen : (octets (absorbed t k 27) ++ [1, i.val.toUInt8, j.val.toUInt8]).length = 35 := by
      have hd : (octets (absorbed t k 27)).length = 32 := List.length_ofFn
      simp [List.length_append, hd]
    rw [mapTrace8_lookup_fixed t (swapHeader8_of_len_ne (by omega))]
    exact hu
  · obtain ⟨set, hset⟩ := h.2
    exact ⟨set, by rw [absorbed_mapTrace8, truncated_mapTrace8]; exact hset⟩

theorem merge_mapTrace8 {t : Trace} {u : Locations} {data : Fin 21 → Bytes}
    {root : Digest} {a : Layers} (h : Merge t u data root a) :
    Merge (mapTrace8 t) u data root a := by
  refine ⟨h.range, fun j => ?_, fun n hn i hi => ?_, h.top⟩
  · obtain ⟨hl, hmem⟩ := h.leaves j
    have hfix : swapHeader8 (data j) = data j := by
      rcases hl with ⟨h1, _⟩ | ⟨h2, _⟩ <;> exact swapHeader8_of_len_ne (by omega)
    refine ⟨hl, ?_⟩
    exact List.mem_map.mpr ⟨(data j, a 0 (u j)), hmem, by simp [hfix]⟩
  · have hmem := h.parents n hn i hi
    have hlen : (branch (a n (2 * i)) (a n (2 * i + 1))).length = 66 := by
      simp [branch, octets]
    have hfix : swapHeader8 (branch (a n (2 * i)) (a n (2 * i + 1))) =
        branch (a n (2 * i)) (a n (2 * i + 1)) := swapHeader8_of_len_ne (by omega)
    exact List.mem_map.mpr ⟨(branch (a n (2 * i)) (a n (2 * i + 1)), a (n + 1) i), hmem, by simp [hfix]⟩

theorem frameBytes_len_ne_2111 {x claims : Bytes} {r : ℕ} {f : Bytes}
    (hf : frameBytes x claims r = some f) : f.length ≠ 2111 := by
  unfold frameBytes at hf
  cases hs : shape r with
  | none => simp [hs] at hf
  | some p =>
    rcases p with ⟨tag, n⟩
    simp only [hs, Option.bind_eq_bind, Option.bind_some] at hf
    by_cases hcond : (r ≤ 27 → slice x (recordOffset r) 5 = tag ++ le32 n) ∧
        (pieces x claims r n).length = n ∧
        (r ≠ 4 → if r = 33 then wordsOK ((pieces x claims r n).drop 32) 240 else wordsOK (pieces x claims r n) n)
    · rw [ite_eq_left hcond] at hf
      injection hf with hfeq
      subst hfeq
      have hlen : ([0, (160 + r).toUInt8] ++ (tag ++ le32 n) ++ pieces x claims r n).length =
          2 + tag.length + 4 + n := by
        simp only [List.length_append, List.length_cons, List.length_nil, hcond.2.1]
        have hle4 : (le32 n).length = 4 := by unfold le32; rfl
        omega
      rw [hlen]
      unfold shape at hs
      split_ifs at hs
      · cases hs; decide
      · cases hs; decide
      · cases hs; decide
      · cases hs; decide
      · cases hs; decide
      · cases hs; decide
      · rcases eq_or_ne r 30 with rfl | h30; · cases hs; decide
        rcases eq_or_ne r 31 with rfl | h31; · cases hs; decide
        rcases eq_or_ne r 32 with rfl | h32; · cases hs; decide
        rcases eq_or_ne r 33 with rfl | h33; · cases hs; decide
        rcases eq_or_ne r 34 with rfl | h34; · cases hs; decide
        rcases eq_or_ne r 35 with rfl | h35; · cases hs; decide
        rcases eq_or_ne r 49 with rfl | h49; · cases hs; decide
        simp at hs
    · rw [ite_eq_right hcond] at hf; cases hf

theorem presentHash_mapTrace8 (t : Trace) (d : Digest) (suf : Bytes) (hsuf : suf.length ≠ 2111) :
    presentHash (mapTrace8 t) d suf = presentHash t d suf := by
  unfold presentHash
  have hlen : (octets d ++ suf).length ≠ 2143 := by
    have hd : (octets d).length = 32 := List.length_ofFn
    simp [List.length_append, hd]; omega
  rw [mapTrace8_lookup_fixed t (swapHeader8_of_len_ne hlen)]

theorem advance_mapTrace8 (t : Trace) (d : Digest) (suf : Bytes) (hsuf : suf.length ≠ 2111) :
    advance (mapTrace8 t) d suf = advance t d suf := by
  unfold advance
  have hlen : (octets d ++ suf).length ≠ 2143 := by
    have hd : (octets d).length = 32 := List.length_ofFn
    simp [List.length_append, hd]; omega
  rw [mapTrace8_lookup_fixed t (swapHeader8_of_len_ne hlen)]

theorem scanBlocks_mapTrace8 (t : Trace) : ∀ (n : ℕ) (d : Digest),
    scanBlocks (mapTrace8 t) n d = scanBlocks t n d
  | 0, _ => rfl
  | n + 1, d => by
    unfold scanBlocks
    rw [presentHash_mapTrace8 t d [1] (by decide), advance_mapTrace8 t d [2] (by decide)]
    cases h : advance t d [2] <;> simp [scanBlocks_mapTrace8]

theorem squeezeRow_mapTrace8 (t : Trace) (stops : Stops) (r : ℕ) (d : Digest) :
    squeezeRow (mapTrace8 t) stops r d = squeezeRow t stops r d := by
  unfold squeezeRow
  split_ifs with h34 h27 h30 h32
  · exact scanBlocks_mapTrace8 t _ d
  · have h1 : ∀ (i : Fin 3) (n : ℕ),
        presentHash (mapTrace8 t) d [1, i.val.toUInt8, n.toUInt8] =
        presentHash t d [1, i.val.toUInt8, n.toUInt8] :=
      fun i n => presentHash_mapTrace8 t d [1, i.val.toUInt8, n.toUInt8] (by simp)
    have h2 : advance (mapTrace8 t) d (2 :: List.ofFn fun i => (stops.outside i).val.toUInt8) =
        advance t d (2 :: List.ofFn fun i => (stops.outside i).val.toUInt8) :=
      advance_mapTrace8 t d _ (by simp)
    simp only [h1, h2]
    congr 1; funext _; congr 1; funext next
    have hreseed : (reseed ++ octets next).length ≠ 2143 := by
      have hd : (octets next).length = 32 := List.length_ofFn
      have hr : reseed.length = 34 := by decide
      simp [List.length_append, hd, hr]
    exact mapTrace8_lookup_fixed t (swapHeader8_of_len_ne hreseed)
  · have h30' : ∀ (i : Fin 29) (j : Fin 2),
        presentHash (mapTrace8 t) d [1, (i.val + 1).toUInt8, j.val.toUInt8] =
        presentHash t d [1, (i.val + 1).toUInt8, j.val.toUInt8] :=
      fun i j => presentHash_mapTrace8 t d [1, (i.val + 1).toUInt8, j.val.toUInt8] (by simp)
    have h2 : advance (mapTrace8 t) d [2] = advance t d [2] :=
      advance_mapTrace8 t d [2] (by decide)
    simp only [h30', h2]
  · have h32' : ∀ j : Fin 2,
        presentHash (mapTrace8 t) d [1, j.val.toUInt8] = presentHash t d [1, j.val.toUInt8] :=
      fun j => presentHash_mapTrace8 t d [1, j.val.toUInt8] (by simp)
    have h2 : advance (mapTrace8 t) d [2] = advance t d [2] :=
      advance_mapTrace8 t d [2] (by decide)
    simp only [h32', h2]
  · have h1 : presentHash (mapTrace8 t) d [1] = presentHash t d [1] :=
      presentHash_mapTrace8 t d [1] (by decide)
    have h2 : advance (mapTrace8 t) d [2] = advance t d [2] :=
      advance_mapTrace8 t d [2] (by decide)
    simp only [h1, h2]

theorem step_mapTrace8 {Q : ℕ} (t : Trace) (b : Script Q) (x claims : Bytes) (stops : Stops)
    (st : Digest) (r : ℕ) :
    Sequential.step (mapTrace8 t) b x claims stops st r =
      Sequential.step t b x claims stops st r := by
  unfold Sequential.step
  cases hf : frameBytes x claims r with
  | none => rfl
  | some f =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hne : (octets st ++ f).length ≠ 2143 := by
      have hd : (octets st).length = 32 := List.length_ofFn
      have hfn := frameBytes_len_ne_2111 hf
      simp [List.length_append, hd]; omega
    have hfix : swapHeader8 (octets st ++ f) = octets st ++ f := swapHeader8_of_len_ne hne
    have hinp : (input (mapTrace8 t) (b (stageOf r).1 (stageOf r).2).pos = octets st ++ f) ↔
        (input t (b (stageOf r).1 (stageOf r).2).pos = octets st ++ f) := by
      rw [mapTrace8_input]
      constructor
      · intro h; exact swapHeader8_injective (h.trans hfix.symm)
      · intro h; rw [h, hfix]
    have hguard : (guard (input (mapTrace8 t) (b (stageOf r).1 (stageOf r).2).pos = octets st ++ f) : Option Unit) =
        guard (input t (b (stageOf r).1 (stageOf r).2).pos = octets st ++ f) := by
      simp only [guard, hinp]
    rw [hguard, mapTrace8_lookup_fixed t hfix]
    cases t.lookup (octets st ++ f) with
    | none => simp
    | some v => simp [squeezeRow_mapTrace8]

theorem foldlM_step_mapTrace8 {Q : ℕ} (t : Trace) (b : Script Q) (x claims : Bytes) (stops : Stops)
    (rs : List ℕ) (st : Digest) :
    rs.foldlM (Sequential.step (mapTrace8 t) b x claims stops) st =
      rs.foldlM (Sequential.step t b x claims stops) st := by
  induction rs generalizing st with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.foldlM_cons, step_mapTrace8]
    cases Sequential.step t b x claims stops st r <;> simp [ih]

/-- Exact analogue of `parse_rows` lifting through `Pin8Wire.mapTrace8` onto `parseProof`. -/
theorem parse_rows_nk (H : Bytes → Block) (x claims : Bytes) (keys : List Bytes)
    (s : Stops) (j : Script keys.reverse.length) (init : Bytes) (last next : Block) (z : Digest)
    (valid : wireChecks x) (first : keys.head? = some init)
    (start : (j .copy 0).pos.val = 0)
    (early : (List.range' 0 27).foldlM (Sequential.step (history H keys) j x claims s)
        (value (H init)) = some (value last))
    (middle : ((windows s).map Prod.fst).foldlM (Sequential.step (history H keys) j x claims s)
        (value last) = some (value next))
    (finish : (List.range' 49 7).foldlM (Sequential.step (history H keys) j x claims s)
        (value next) = some z)
    (pubBytes : Bytes) (size : pubBytes.length = 2037)
    (eq : init = pin8Header ++ pubBytes ++ slice x 16 32) :
    parseProof (mapTrace8 (history H keys)) j x claims s pubBytes = some z := by
  obtain ⟨rest, e⟩ : ∃ rest, keys = init :: rest := by
    cases keys with
    | nil => simp at first
    | cons k rest => exact ⟨rest, by simp at first; rw [first]⟩
  have hroot_len : (slice x 16 32).length = 32 := by
    have hx := valid.1.1; unfold slice; rw [List.length_take, List.length_drop]; omega
  have hswap : swapHeader8 init = header ++ pubBytes ++ slice x 16 32 := by
    rw [eq]; exact swapHeader8_pin8Initial pubBytes (slice x 16 32) size hroot_len
  have inp0 := slot_input H keys.reverse init [] rest.reverse (by simp [e]) _ start
  have inp : input (mapTrace8 (Refine.history H keys)) (j .copy 0).pos =
      header ++ pubBytes ++ slice x 16 32 := by
    rw [mapTrace8_input]; unfold Refine.history; rw [inp0, hswap]
  have look0 := lookup_event H keys.reverse init (by simp [e])
  have look : (mapTrace8 (Refine.history H keys)).lookup (header ++ pubBytes ++ slice x 16 32) =
      some (value (H init)) := by
    rw [← hswap, mapTrace8_lookup]; unfold Refine.history; exact look0
  have split : rows = (List.range' 0 27 ++ (windows s).map Prod.fst) ++ List.range' 49 7 := by
    rw [rows, show List.range 28 = List.range' 0 27 ++ [27] by decide,
      List.append_assoc (List.range' 0 27) [27]]
    rfl
  simp only [parseProof, guard, size, show format x from valid.1, inp, look, and_self, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, split,
    foldlM_step_mapTrace8, List.foldlM_append, early, middle, finish]

/-- Exact analogue of `OnlineProof.RecordOf` on `Refine.history (pin8H H) (pin8Ks ks)`. -/
def RecordOfNK (H : Bytes → Block) (ks : List Bytes) (x claims data : Bytes) (q : Keys)
    (l : List (Fin (pin8Ks ks).reverse.length))
    (log : Recorded (Refine.history (pin8H H) (pin8Ks ks)) basisF l) : Prop :=
  ∃ s z, l.length ≤ 91 ∧
    parseProof (Refine.history (pin8H H) (pin8Ks ks)) (script log) x claims s data = some z ∧
    StopsValid basisF (Refine.history (pin8H H) (pin8Ks ks)) (script log) s ∧
    ScanTest (Refine.history (pin8H H) (pin8Ks ks))
      (absorbed (Refine.history (pin8H H) (pin8Ks ks)) (script log) 34) s.scan q

/-- Exact analogue of `OnlineProof.source_rows` producing `RecordOfNK`. -/
theorem source_rows_nk {H : Bytes → Block} {x claims : Bytes} {p : PreparedF5W24}
    {ks pre mid post : List Bytes} {z : Digest} (valid : wireChecks x)
    (order : ks = pre ++ mid ++ post) (prepared : PreparedAt H x p pre)
    (nm : mid.length = 21)
    (finish : ∀ (stops : Stops) (j : Script ks.reverse.length),
      (j .finalBatch 0).pos.val = pre.length →
      (∀ i < 6, (j .finalRounds i).pos.val = pre.length + 3 + 3 * i) →
      (List.range' 49 7).foldlM (Sequential.step (history H ks) j x claims stops)
        (value p.state) = some z)
    (pubBytes : Bytes) (len : pubBytes.length = 2037)
    (first : ks.head? = some (pin8Header ++ pubBytes ++ slice x 16 32)) :
    ∃ l log, RecordOfNK H ks x claims pubBytes p.queries l log := by
  obtain ⟨init, tagged, last, rest, s, eq, nt, chain, seg, np, ev⟩ := prepared
  change pre.length = preparedSize s at np
  have size : preparedSize s + 21 ≤ ks.length := by
    rw [order, List.length_append, List.length_append, nm, np]; omega
  obtain ⟨j, pos, _⟩ := make_positions s ks.reverse.length (by simpa using size) (fun _ _ => (0, 0, []))
  have save := pos
  obtain ⟨start, early, slots, f, r⟩ := pos
  have head : ks.head? = some init := by rw [order, eq]; rfl
  have rows₁ := chain.steps claims s ks [init] (rest ++ mid ++ post)
    (by simp [order, eq]) j (fun i _ hi => early i hi)
  have rows₂ := seg claims ks (init :: tagged) (mid ++ post) (by simp [order, eq]) j
    (by rw [List.length_cons, nt]; exact slots)
  rw [← np] at f r
  have parsed := parse_rows_nk H x claims ks s j init last p.state z valid head start rows₁ rows₂
    (finish s j f r) pubBytes len (Option.some.inj (head.symm.trans first))
  rw [mapTrace8_history] at parsed
  have hlenEq : ks.reverse.length = (pin8Ks ks).reverse.length := by simp [pin8Ks]
  let j' : Script (pin8Ks ks).reverse.length := castScript hlenEq j
  have parsed' : parseProof (Refine.history (pin8H H) (pin8Ks ks)) j' x claims s pubBytes = some z := by
    rw [castScript_parseProof]; exact parsed
  obtain ⟨l, k, short, same, ok⟩ := recorded_parse (e := basisF) parsed'
  let sk : Script (pin8Ks ks).reverse.length := script k
  let k0 : Script ks.reverse.length := castScript hlenEq.symm sk
  have same0 : ∀ q ∈ (.copy, 0) :: rows.map stageOf,
      input (Refine.history H ks) (k0 q.1 q.2).pos =
      input (Refine.history H ks) (j q.1 q.2).pos := by
    intro q hq
    have hq' : input (Refine.history (pin8H H) (pin8Ks ks)) (sk q.1 q.2).pos =
        input (Refine.history (pin8H H) (pin8Ks ks)) (j' q.1 q.2).pos := same q hq
    rw [← mapTrace8_history, ← castScript_input hlenEq.symm _ sk,
        castScript_input hlenEq _ j, mapTrace8_input, mapTrace8_input] at hq'
    exact swapHeader8_injective hq'
  obtain ⟨hsv0, hsc0⟩ := stops_at ev (order.trans (List.append_assoc ..)) save same0
  have hsv : StopsValid basisF (Refine.history (pin8H H) (pin8Ks ks)) sk s := by
    rw [← mapTrace8_history, ← castScript_stopsValid hlenEq.symm]
    exact stopsValid_mapTrace8 hsv0
  have hsc : ScanTest (Refine.history (pin8H H) (pin8Ks ks))
      (absorbed (Refine.history (pin8H H) (pin8Ks ks)) sk 34) s.scan p.queries := by
    rw [← mapTrace8_history, ← castScript_absorbed hlenEq.symm, absorbed_mapTrace8]
    exact scanTest_mapTrace8 hsc0
  exact ⟨l, k, s, z, short, ok, hsv, hsc⟩

/-- Exact analogue of `V2.Refine.final_positions` for `FinalEvidenceNK`. -/
theorem final_positions_nk {H : Bytes → Block} {p : PreparedF5W24} {msg : Slice U8}
    {claim rhs : Decic} {geo : QueryGeometryF5} {cert : Slice U8} {s : SolanaDigest}
    {w : Weights} {mid : List Bytes}
    (fin : FinalEvidenceNK H p msg claim rhs geo cert s w mid)
    (cc : CanonG claim) (cr : CanonG rhs)
    (x : Bytes) (ce : bytes cert.val = slice x 64472 480)
    (keys pre post : List Bytes) (order : keys = pre ++ mid ++ post) :
    ∃ (claims : Bytes) (z : Digest),
      claims = encPair claim ++ encPair rhs ∧ wordsOK claims 80 ∧
      readG claims 0 = absG claim ∧ readG claims 1 = absG rhs ∧
      ∀ (stops : Stops) (script : Script keys.reverse.length),
        (script .finalBatch 0).pos.val = pre.length →
        (∀ j < 6, (script .finalRounds j).pos.val = pre.length + 3 + 3 * j) →
        (List.range' 49 7).foldlM (Sequential.step (history H keys) script x claims stops)
          (value p.state) = some z := by
  obtain ⟨data, coin, _, _, _, _, _, ed, _, _, calls, _, good, _⟩ := fin
  obtain ⟨d, e, enc⟩ := claims_encoding claim rhs
  rw [ed, Result.ok.injEq] at e; subst d
  obtain ⟨ok, first, second⟩ := claims_read _ _ cc cr data ed
  let st : State := { state := p.state, hash := s }
  let k := absorbKey st ROW_CLAIMS (Array.to_slice data)
  let head := [k, suffix (H k) 1, suffix (H k) 2]
  let next := { st with state := H (suffix (H k) 2) }
  let v := absG claim + absG rhs * algebraMap F G (absF coin)
  let m' := readFinal H (slice x 64472 480) 6 0 next v
  rw [ce] at calls good
  have eq : keys = pre ++ head ++ m'.calls ++ post := by
    rw [List.append_assoc pre head, order, calls]; rfl
  refine ⟨bytes data.val, value m'.state.state, enc, ok, first, second, ?_⟩
  intro stops script pos rest
  have fr : frameBytes x (bytes data.val) 49 = some (frame ROW_CLAIMS (Array.to_slice data)) := by
    rw [ROW_CLAIMS]
    exact ordinary_frame x (bytes data.val) 49#u8 (Array.to_slice data) 80 (by decide) rfl
      (by rw [Array.val_to_slice]; rfl) (by rw [Array.val_to_slice]; exact ok) (by decide)
  have start := ordinary_position H x _ stops keys pre (m'.calls ++ post) script 49 le_rfl st _ fr pos
    (by rw [List.append_assoc (pre ++ head) m'.calls post] at eq; exact eq)
  have rounds := round_positions H x (bytes data.val) stops keys post script 6 0 rfl next v
    (pre ++ head) good eq (by
      intro j hj
      rw [Nat.zero_add, rest j hj, List.length_append, show head.length = 3 by rfl])
  change Sequential.step (history H keys) script x (bytes data.val) stops (value p.state) 49 =
    some (value next.state) at start
  rw [List.range'_succ, List.foldlM_cons, start]
  exact rounds

/-- Top-level source-log extraction for `AspisV2Pin8.verify_unobserved_with_slices`,
producing `SourceNK`, `FinalEvidenceCanonNK`, and `RecordOf (pin8H H) (pin8Ks ks)`. -/
theorem source_log_nk {H : Bytes → Block} (h : SHA H)
    {pub o b s data} (inputs : PublicMatch pub o data)
    (ok : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      sha pub o b s = Result.ok (.Ok ())) :
    let ks := RequestsNK pub o b s H
    ∃ r : Values,
      SourceNK H pub o b s ks r ∧
      (∃ pre mid,
        ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H ∧
        FinalEvidenceCanonNK H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid) ∧
      ∃ l log, RecordOfNK H ks (Refine.bytes b.val) r.claims data r.p.queries l log := by
  intro ks
  have valid := verifier_format_nk pub o b s ok
  have len := valid.1.1; rw [bytes_length] at len
  have hret := returns_verify_nk H pub o b s ok
  obtain ⟨p, g, msg, claim, rhs, geo, cert, w, root, rel, prepE, finE, treesE, order⟩ :=
    verifier_segments_nk H h pub o b s ks hret
  let pre := callsOf (plan_prep_nk pub o b s (Array.repeat 30#usize Decic.ZERO)) H
  let mid := callsOf (plan_final_nk p msg claim rhs geo cert s w) H
  have prep : Returns H (plan_prep_nk pub o b s (Array.repeat 30#usize Decic.ZERO)) (.Ok p, g) pre :=
    ⟨prepE, rfl⟩
  have finR : Returns H (plan_final_nk p msg claim rhs geo cert s w) (.Ok ()) mid :=
    ⟨finE, rfl⟩
  have ce : bytes cert.val = slice (bytes b.val) 64472 480 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ec, _⟩ := rel
    obtain ⟨a, ea, va⟩ := leaf_slice b 64472#usize 64952#usize (by decide) (by simp [len])
    unfold sectionAt at ec; rw [ec, Result.ok.injEq] at ea; subst a; exact va
  have cert_size : cert.val.length = 480 := by
    have e := congrArg List.length ce
    simp only [slice, List.length_take, List.length_drop, bytes_length, len] at e; exact e
  have phases := prep_phases_nk H h pub o b s _ _ p _ len prep
  have coins := prepared_coins h phases len
  have cp := prepared_canonical_nk H h pub o b s _ g p pre valid coins.1 prep
  have cr := relation_canonical coins rel
  obtain ⟨u, v, arr, cc, folds⟩ := two_folds valid rel cp coins.2.2.1
  have finC := final_evidence_canon_nk H h p msg claim rhs geo cert s w mid finR cc cr cert_size
  have fin := final_evidence_nk_of_canon finC
  have ord_assoc := order.trans (List.append_assoc _ _ _)
  obtain ⟨lines, good⟩ : ∃ lines, Sampled H ks b p.queries lines := by
    rw [ord_assoc]
    exact sampled_nk H h pub o b s _ _ p _ _ valid prep
  obtain ⟨cl, z, hcl_eq, _, c₀, c₁, finish⟩ := final_positions_nk fin cc cr _ ce _ _ _ order
  subst hcl_eq
  refine ⟨⟨p, g, msg, claim, rhs, geo, cert, w, root, lines, u, v⟩,
    ⟨valid, coins, good, rel, ⟨cp, cc, cr⟩, arr, folds, c₀, c₁, pre, mid, order, prep, fin, treesE⟩,
    ⟨pre, mid, order, finC⟩, ?_⟩
  obtain ⟨sz, head⟩ := initial_match_nk h inputs len prep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, nm, _⟩ := fin
  have hfirst : ks.head? = some (pin8Header ++ data ++ slice (Refine.bytes b.val) 16 32) := by
    rw [order, List.append_assoc]
    change (pre ++ _).head? = _
    cases hpre : pre with
    | nil => simp [hpre] at head
    | cons k rest => simpa [hpre] using head
  exact source_rows_nk valid order (prepare_at h valid phases) nm finish data sz hfirst

#print axioms final_split_nk
#print axioms final_evidence_canon_nk
#print axioms state_rows_nk
#print axioms state_rows_terminal_nk
#print axioms initial_match_nk
#print axioms prep_phases_nk
#print axioms sampled_nk
#print axioms verifier_format_nk
#print axioms verifier_segments_nk
#print axioms parse_rows_nk
#print axioms source_rows_nk
#print axioms source_log_nk

end V2.NKRefine.VerifierSource

