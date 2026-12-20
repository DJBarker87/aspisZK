import WireRoots
import LeavesMatch
import SemanticRunningRefine
import TerminalRefine

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

/-- Variant of `FinalEvidence` retaining canonicality of the six final-round challenges `qs`
produced by `final_rounds_g`. -/
def FinalEvidenceCanon (H : Bytes → Block) (p : PreparedF5W24) (msg : Slice U8) (claim rhs : Decic)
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
    ProductCheck p msg geo w qs coin current f a q ∧
    absG current = runningG (bytes cert.val) (atCoin qs) start 6 ∧
    (CanonG f → CanonG a → CanonF q →
      runningG (bytes cert.val) (atCoin qs) start 6 =
        absG f * (absG a + algebraMap F G (absF q * absF coin)))

theorem final_evidence_canon (H : Bytes → Block) (h : SHA H)
    (p : PreparedF5W24) (msg : Slice U8) (claim rhs : Decic)
    (geo : QueryGeometryF5) (cert : Slice U8) (s : SolanaDigest) (w : Weights) (ks : List Bytes)
    (run : Returns H (Observed.final_sumcheck_checks_f5 p msg claim rhs geo cert s w) (.Ok ()) ks)
    (cc : CanonG claim) (cr : CanonG rhs) (len : cert.val.length = 480) :
    FinalEvidenceCanon H p msg claim rhs geo cert s w ks := by
  obtain ⟨data, coin, t, d, b, current, qs, last, f, a, q, ed, draw, em, eb, rounds, eq, test⟩ :=
    final_split H h p msg claim rhs geo cert s w ks run
  let st : State := { state := p.state, hash := s }
  obtain ⟨l, ⟨el, log⟩, cl, vl⟩ := scalar_log H h st ROW_CLAIMS (Array.to_slice data) (by simp)
  rw [draw, Result.ok.injEq, Prod.mk.injEq] at el
  obtain ⟨rfl, rfl⟩ := el
  obtain ⟨x, ex, cx, vx⟩ := scale_g _ _ cr cl
  rw [em, Result.ok.injEq] at ex
  subst x
  obtain ⟨y, ey, cy, vy⟩ := g_add _ _ cc cx
  rw [eb, Result.ok.injEq] at ey
  subst y
  rw [vx] at vy
  rw [log, certificate_log H h cert len _ b cy] at eq
  rw [Observed.back_final_rounds_g] at rounds
  obtain ⟨_, value⟩ := emitted_running H h option_laws cert len _ b current cy qs last rounds
  obtain ⟨out, e, post⟩ := final_rounds H h option_laws cert len _ b cy
  rw [rounds, Result.ok.injEq, Prod.mk.injEq] at e
  rw [← e.1] at post
  obtain ⟨_, res, coins, cqs, count⟩ := post
  have good := (final_count H (bytes cert.val) 6 0 _ (absG b)).2.2.mp (by rw [res]; rfl)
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
    exact last_comparison test cf ca cq cl

theorem product_endpoint_canon {D : Geometry M F G} {layout : Layout M F G Bytes}
    {pay : Payment.Public} {H : Bytes → Block} {pub : PairForestTerminalStatement24}
    {o : Option CanonicalPublicSlices} {b : Slice U8} {s : SolanaDigest}
    {ks : List Bytes} {r : Values} {stops : Stops} {data : Bytes} {z : Digest} {mid : List Bytes}
    {t : Trace} {Q : ℕ} {att : Attempt D Q}
    (src : Source H pub o b s ks r)
    (ok : parseProof t att.script (bytes b.val) r.claims stops data = some z)
    (finalC : FinalEvidenceCanon H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (evals : ∀ v, LastRun H r s mid v → (∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) →
      FinalInputs D layout pay (packet D t att) v) :
    let a := packet D t att
    IOP.Sequential.running (fun j : Fin 6 => quad (a.body .finalRounds j.val))
      (lastPoint D m a.w) (startLast D a) 6 =
      (Payment.completeAir pay.toStatement D).finalEval (messages D layout a).final (lastPoint D m a.w) *
      (Payment.completeAir pay.toStatement D).finalEval
        (lastWeight D (Payment.completeAir pay.toStatement D) m a.w) (lastPoint D m a.w) := by
  intro a
  obtain ⟨buf, coin, current, qs, f, u, q, enc, draw, cc, log, _, _, arr, cqs, test, eq, _⟩ := finalC
  have ev := evals ⟨qs, coin, current, f, u, q⟩ ⟨buf, enc, draw, cc, log, arr, test, eq⟩ cqs
  have prod := last_comparison test ev.canonical.1 ev.canonical.2.1 ev.canonical.2.2 cc
  have len := src.wire.1.1
  rw [bytes_length] at len
  have ce : bytes r.cert.val = slice (bytes b.val) 64472 480 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ec, _⟩ := src.rel
    obtain ⟨d, ed, vd⟩ := leaf_slice b 64472#usize 64952#usize (by decide) (by simp [len])
    unfold sectionAt at ec
    rw [ec, Result.ok.injEq] at ed
    subst d
    exact vd
  have polys : (fun j : Fin 6 => quad (a.body .finalRounds j.val)) =
      finalPolys (bytes r.cert.val) := by
    funext i
    rw [finalPolys, ce]
    exact congrArg quad (final_body ok i)
  have start : startLast D a = absG r.claim + absG r.rhs * algebraMap F G (absF coin) := by
    have same : a.body .finalBatch 0 = r.claims := claimBytes _ _ _ _ _ _ _ ok
    rw [startLast, same, src.claims₀, src.claims₁, ev.batch, mul_comm (absG r.rhs)]
  rw [ev.message, ev.weight, polys, start, ev.rounds]
  exact eq.symm.trans prod

/-- Top-level forward acceptance refinement theorem for the pinned V2 verifier
(`AspisV2/Funs.lean`, SHA-256 `d43f8547...`, ELF `86bd5702`).

If `verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())`, then the verifier
executes with an ordered SHA-256 oracle history `ps` and the strict sequential model verifier
`Online.accepted` (with concrete coin packing `v2Packing D`) accepts the exact same proof bytes
and ordered oracle history.

Hypotheses are partitioned into:
- Boundaries and model instantiations (`h`, `hGeoD`, `hBasis`, `hCircle`, `hLay`, `inputs`, `hStmt`,
  `alloc`, `hSlice`, `hMap`, `hMapF`, `hChunks`, `trace`, `hLeaf`);
- Model-vs-verifier query-order specification alignment (`hQueryOrder`, isolating
  `Sound/Decision.lean`'s noncomputable `enumSet` ordering versus the verifier's scan order).

All pure-function arithmetic obligations of the pinned verifier — including the entire
`terminal_f5w24` evaluation (`Selectors24`, `evaluate_poseidon24_quad_f`, `semantic_packed_24`,
and `evaluate_pair_with_selectors_24`) — are now discharged internally with zero `sorry`. -/
theorem emitted_accepts_v2 {D : Geometry M F G} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest}
    (h : SHA H)
    (hGeoD : GeometryLineMatch D)
    (hBasis : QueryBasisMatch D)
    (hCircle : CircleBasisMatch D)
    (layout : Layout M F G Bytes)
    (hLay : LayoutOpeningMatch layout)
    (pay : Payment.Public) (env : Envelope)
    (inputs : PublicMatch pub o (publicBytes pay env))
    (hStmt : StatementMatch pub pay.toStatement)
    (alloc : ∀ n : Usize, n.val ∈ [120, 64, 60] → Reservation n)
    (hSlice : SliceContents)
    (hMap : ArrayMapWiden)
    (hMapF : ArrayMapFactor)
    (hChunks : SliceAsChunks)
    (trace : TraceConditions (Refine.history H (Requests pub o b s H))
      (Requests pub o b s H).reverse.length)
    (hLeaf : LeafInjective (Refine.history H (Requests pub o b s H)))
    (hQueryOrder : ∀ ks r, ks = Requests pub o b s H → Source H pub o b s ks r →
      ∀ l log stops z, Reader H ks (bytes b.val) (publicBytes pay env) r l log stops z →
      ∀ (success : ∀ i, (Online.readCoins basisF D (v2Packing D) (Refine.history H ks) log i).isSome)
        (leaves : Leaves Bytes),
        LeavesAt (bytes b.val) r.lines leaves →
        QueryOrderAligned D (packet D (Refine.history H ks)
          (Online.attempt basisF D (v2Packing D) (Refine.history H ks) log success leaves)) r)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      let t := Refine.history H ks
      Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        pub o b s) ps (.ok (.Ok ())) ∧
      ks = Requests pub o b s H ∧ Source H pub o b s ks r ∧
      ∃ l log stops z, Reader H ks (bytes b.val) (publicBytes pay env) r l log stops z ∧
      ∃ (success : ∀ i, (Online.readCoins basisF D (v2Packing D) t log i).isSome)
        (leaves : Leaves Bytes),
        let a := Online.attempt basisF D (v2Packing D) t log success leaves
        Read basisF D (inRounds basisF D (v2Packing D)) t (Sequential.claim D layout t a) ∧
        ordered t (script log) ∧
        Online.accepted basisF D (v2Packing D) layout t log success leaves pay env
          (bytes b.val) r.claims stops := by
  obtain ⟨ps, r, ev, eq, src, l, log, stops, z, reader, ab⟩ :=
    source_log_absorbed h inputs ok
  have eq' : ps.map keyBytes = Requests pub o b s H := eq
  rw [← eq'] at trace hLeaf
  let ks := ps.map keyBytes
  let t := Refine.history H ks
  have parse := reader.parsed
  have ord := ordered_history trace
  have success := reservations_read ord trace.unique parse reader.valid D (v2Packing D)
  have roots : WireRoots b r := wire_roots h src
  have geo : hints (bytes b.val) r.lines := (source_geometry src).2
  obtain ⟨leaves, consistent⟩ := source_leaves h src ord trace.unique hLeaf parse reader.scan
    (v2Packing D) (v2Packing_query D) success
  let a := Online.attempt basisF D (v2Packing D) t log success leaves
  have coins := coins_from_absorbed ord trace.unique parse reader.valid ab success leaves
  have hordQ := hQueryOrder ks r eq' src l log stops z reader success leaves consistent
  have hpay := source_semantic_running (D := D) (success := success) (leaves := leaves)
    h inputs hChunks layout pay src ord trace.unique
    parse (fun claims wide val => terminal_f5w24_refines pub pay hStmt claims r.p.point_alpha wide val _ _ _ _ _ _)
  obtain ⟨read, hord⟩ := Online.checked basisF D (v2Packing D) layout t log success leaves
    _ _ _ _ _ parse
  have nodes := source_nodes h src roots geo ord trace.unique parse reader.scan
    (v2Packing D) (v2Packing_query D) success leaves consistent
  have foldIn : FoldInputs D (packet D t a) r :=
    source_fold_inputs hGeoD.e_eq h src parse success leaves coins
  obtain ⟨line, second⟩ := line_endpoint src (source_line_inputs hGeoD hLay src consistent coins hordQ)
  -- Re-extract canonical final-round evidence directly from the verified execution.
  obtain ⟨run, _, logRuns⟩ := (verifier_execution H h pub o b s _ _).mp ⟨ps, ev, rfl⟩
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨p', g', msg', claim', rhs', geo', cert', w', root', rel', prep', fin', trees', order'⟩ :=
    verifier_segments H h pub o b s _
      ⟨(Observed.back_verify_unobserved_with_slices _ _ _ _).trans run, logRuns⟩
  -- Unify the deterministic verifier run with `r`.
  obtain ⟨pre, mid, order, prep, fin, _⟩ := src.phases
  have hprep_same := prep.same ⟨prep', rfl⟩
  have hpg : r.p = p' ∧ r.g = g' := by
    have h1 := Prod.mk.inj hprep_same.1
    exact ⟨core.result.Result.Ok.inj h1.1, h1.2⟩
  obtain ⟨hp_eq, hg_eq⟩ := hpg
  have hpre_eq : pre = _ := hprep_same.2
  have hrel_eq : r.msg = msg' ∧ r.claim = claim' ∧ r.rhs = rhs' ∧ r.geo = geo' ∧
      r.cert = cert' ∧ r.w = w' := by
    subst hp_eq hg_eq
    obtain ⟨h1, o1, pr1, j1, l1, r01, d01, f1, r11, d11, fl1, ar1,
      eh1, eg1, ew1, eo1, epr1, ej1, el1, er01, ed01, ef1, er11, ed11, ec1, em1, ece1, _⟩ := src.rel
    obtain ⟨h2, o2, pr2, j2, l2, r02, d02, f2, r12, d12, fl2, ar2,
      eh2, eg2, ew2, eo2, epr2, ej2, el2, er02, ed02, ef2, er12, ed12, ec2, em2, ece2, _⟩ := rel'
    rw [eh1, Result.ok.injEq] at eh2; subst eh2
    rw [eg1, Result.ok.injEq, core.result.Result.Ok.injEq] at eg2; subst eg2
    rw [ew1, Result.ok.injEq] at ew2; subst ew2
    rw [eo1, Result.ok.injEq] at eo2; subst eo2
    rw [epr1, Result.ok.injEq, core.result.Result.Ok.injEq] at epr2; subst epr2
    rw [ej1, Result.ok.injEq, core.result.Result.Ok.injEq] at ej2; subst ej2
    rw [el1, Result.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at el2
    rw [er01, Result.ok.injEq] at er02; subst er02
    rw [ed01, Result.ok.injEq] at ed02; subst ed02
    rw [ef1, Result.ok.injEq, core.result.Result.Ok.injEq] at ef2; subst ef2
    rw [er11, Result.ok.injEq] at er12; subst er12
    rw [ed11, Result.ok.injEq] at ed12; subst ed12
    rw [ec1, Result.ok.injEq, core.result.Result.Ok.injEq] at ec2; subst ec2
    rw [em1, Result.ok.injEq] at em2; subst em2
    rw [ece1, Result.ok.injEq] at ece2; subst ece2
    exact ⟨rfl, rfl, el2.2.2, rfl, rfl, rfl⟩
  obtain ⟨hmsg, hclaim, hrhs, hgeo, hcert, hw⟩ := hrel_eq
  have hcert_len : r.cert.val.length = 480 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ec, _⟩ := src.rel
    obtain ⟨d, ed, dl, _⟩ := region b 64472#usize 64952#usize 480 (by decide) (by simp; omega)
    unfold sectionAt at ec
    rw [ec, Result.ok.injEq] at ed
    exact ed ▸ dl
  have hmid_eq : mid = callsOf (Observed.final_sumcheck_checks_f5 p' msg' claim' rhs' geo' cert' s w') H := by
    have hfl := final_evidence_canon H h p' msg' claim' rhs' geo' cert' s w' _ ⟨fin', rfl⟩
      (hclaim ▸ src.canonical.2.1) (hrhs ▸ src.canonical.2.2) (hcert ▸ hcert_len)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnm', _⟩ := hfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hnm, _⟩ := fin
    have hroot_eq : r.root = root' := by
      subst hp_eq
      obtain ⟨_, _, _, _, _, _, _, _, _, _, fl1, ar1,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, efl1, ear1, er1⟩ := src.rel
      obtain ⟨_, _, _, _, _, _, _, _, _, _, fl2, ar2,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, efl2, ear2, er2⟩ := rel'
      rw [efl1, Result.ok.injEq] at efl2; subst efl2
      rw [ear1, Result.ok.injEq] at ear2; subst ear2
      rw [er1, Result.ok.injEq] at er2; exact er2
    rw [← hp_eq, ← hroot_eq, ← hpre_eq] at order'
    have h1 := order.symm.trans order'
    simpa [hp_eq, List.append_assoc] using h1
  have finalC : FinalEvidenceCanon H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid := by
    rw [hp_eq, hmsg, hclaim, hrhs, hgeo, hcert, hw, hmid_eq]
    exact final_evidence_canon H h p' msg' claim' rhs' geo' cert' s w' _ ⟨fin', rfl⟩
      (hclaim ▸ src.canonical.2.1) (hrhs ▸ src.canonical.2.2) (hcert ▸ hcert_len)
  have hres60 : Reservation 60#usize := alloc 60#usize (by decide)
  have hres64 : Reservation 64#usize := alloc 64#usize (by decide)
  have prod := product_endpoint_canon (att := a) src parse finalC fun v lrun cqs => by
    obtain ⟨cf, hbatch, hrounds, hmsgEval⟩ :=
      source_final_message hGeoD.e_eq hSlice hres64 layout pay src parse success leaves coins
        order fin lrun cqs
    obtain ⟨cq, hqEval⟩ :=
      source_query_weight hGeoD.e_eq hres64 hMap pay src coins order fin lrun cqs
    obtain ⟨ca, hfoldEval⟩ :=
      source_folded_weight h hGeoD.e_eq hCircle inputs hres60 hres64 hSlice hMapF pay src
        ord trace.unique parse reader.valid ab coins order fin lrun cqs
    have hwtEval : (Payment.completeAir pay.toStatement D).finalEval
        (lastWeight D (Payment.completeAir pay.toStatement D) m (packet D t a).w)
        (lastPoint D m (packet D t a).w) =
        absG v.a + algebraMap F G (absF v.q * absF v.coin) := by
      rw [lastWeight_eval_split, hfoldEval, hqEval hBasis hordQ, hbatch, map_mul, mul_comm]
    exact ⟨⟨cf, ca, cq⟩, hbatch, hrounds, hmsgEval, hwtEval⟩
  exact ⟨ps, r, ev, eq, src, l, log, stops, z, reader, success, leaves, read, hord,
    accept_online D layout pay four_ne (v2Packing D) log success leaves env _ _ _ _ parse nodes
      ⟨hpay, coins.outside, line, prod⟩
      (second_claim (att := a) src parse foldIn layout) second⟩

#print axioms final_evidence_canon
#print axioms product_endpoint_canon
#print axioms emitted_accepts_v2
end
end V2.Refine.OnlineProof
