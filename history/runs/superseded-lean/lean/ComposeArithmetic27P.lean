import ComposeObligations26P
/- Pass 36 pivot port of lean/ComposeArithmetic27.lean (sha256 65bf0e7facc2d67c): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof fifteenth pass: byte joins on the reached 21 arithmetic.
No emitted source is modified. The actual source/challenge split is a separate
attachment from a record decoder equation. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeArithmetic27P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P ComposeArithmetic24P
open ComposeArithmetic25P ComposeObligations26P LinkModel LinkModelPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)

theorem backbone_public27 {C D : Type} (s : CallInputs21 C D) :
    (backbone21 s).publicInput = s.publicInput := rfl

theorem backbone_history27 {C D : Type} (s : CallInputs21 C D) :
    (backbone21 s).history = s.history := rfl

theorem backbone_helper27 {C D : Type} (s : CallInputs21 C D) :
    (backbone21 s).helper = s.helper := rfl

/-- The body whose output is used by the actual attempt continuation. -/
def attemptInput27 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store) :
    CallInputs7 C D :=
  let b := backbone21 s
  let d := attemptData7 b.data k store
  {b with padding := paddingAt14m H b (padding21 s) d}


def body27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :=
  eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)


/-- Only reached stage data; no desired record/source equality is a field. -/
structure Stage27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) where
  ready : Ready
  sem : Semantic.Success
  sc : SumResult4
  circ : CircleResult4
  op : OpeningResult6
  received : PublicChallenges7
  accepted : (preludeRun26 H s d).2.outcome = .Accepted ready
  semantic : (semanticRun26 H s d ready).2.outcome = .success sem
  body_cut : (body27 H s d).2.priorResult.cut = .success
  sumcheck : (body27 H s d).2.priorResult.sumcheck = some sc
  circle : (body27 H s d).2.priorResult.circle = some circ
  opening : (body27 H s d).2.opening = some op
  op_cut : op.cut = .success
  challenges : challenges7 sem sc circ op = some received
  publication : pub = assemble8 (body27 H s d).2 op received.queries


/-- Publishing the 21 attempt constructs the stage data above. -/
theorem stages27 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (pub : PVSim.Causal.Publication)
    (hp : (eval H (attemptCode21 s k store)).2.outcome = .published pub) :
    Nonempty (Stage27 H (attemptInput27 H s k store)
      (attemptData7 (backbone21 s).data k store) pub) := by
  obtain ⟨ready,sem,sc,circ,op,c,ha,hs,hcut,hsc,hcirc,hop,hoc,hc,hpub⟩ :=
    published_stages26 H s k store pub hp
  refine ⟨{
    ready := ready
    sem := sem
    sc := sc
    circ := circ
    op := op
    received := c
    accepted := ?_
    semantic := ?_
    body_cut := ?_
    sumcheck := ?_
    circle := ?_
    opening := ?_
    op_cut := hoc
    challenges := hc
    publication := ?_ }⟩
  · simpa only [attemptInput27] using ha
  · simpa only [attemptInput27] using hs
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hcut
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hsc
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hcirc
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hop
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hpub


/-- The actual sumcheck result is the evaluation at the recovered material. -/
theorem stage_sumcheck27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) :
    let m := restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,q.ready,q.sem⟩
    let z := s.arith4.columns (restrictMaterial4 m)
    q.sc = (eval H (sumcheckCode s.arith4 z q.sem s.publicInput 10 0
      (initialCursor4 s.arith4 z q.sem))).2 ∧
    q.sc.cut = none ∧ q.circ = (eval H (circleCode s.arith4 z s.publicInput q.sc.cursor)).2 := by
  obtain ⟨path,hcut,hcirc⟩ := body_sumcheck26 H s d q.ready q.sem q.sc q.circ
    q.accepted q.semantic q.body_cut q.sumcheck q.circle
  exact ⟨(congrArg Prod.snd (sumcheckCode_path _ _ _ _ _ _ _ _ _ path)).symm,hcut,hcirc⟩


/-- The opening material is the same recovered prefix and the actual
sumcheck/circle answers, including its reached semantic state. -/
theorem stage_opening27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) :
    let m := restrictMaterial5 ⟨restrictMaterial4
      ⟨s.publicInput,d.variant,d.witness,q.ready,q.sem⟩,q.sc.cursor.alpha,q.circ.z0,q.circ.z1⟩
    ∃ ctx seed, q.op = (eval H (openingCode s.arith5 m s.publicInput d.variant
      q.circ.state (nonceId d.coins.1) ctx seed)).2 := by
  obtain ⟨m,ctx,seed,st,hm,hop⟩ := body_opening26 H s d q.op q.opening
  have hp := (prefix_materials26 H s d q.ready q.sem q.accepted q.semantic).2
  have hcut := q.body_cut
  have hsc := q.sumcheck
  have hcirc := q.circle
  change (body27 H s d).2.priorResult.cut = .success at hcut
  change (body27 H s d).2.priorResult.sumcheck = some q.sc at hsc
  change (body27 H s d).2.priorResult.circle = some q.circ at hcirc
  unfold body27 at hcut hsc hcirc
  rw [six_priorResult26] at hcut hsc hcirc
  unfold openingMaterial6 at hm
  rw [hcut,hsc,hcirc,hp] at hm
  cases he : getSecrets d.coins d.available with
  | error e => simp only [he,reduceCtorEq] at hm
  | ok sec =>
    simp only [he,Option.some.injEq,Prod.mk.injEq] at hm
    rcases hm with ⟨hm,hctx,hseed,hst⟩
    refine ⟨ctx,seed,?_⟩
    rw [← hm,← hst] at hop
    exact hop


/-- The early fields of the received public come from these reached stages. -/
theorem stage_received27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) :
    {q.received with lambda := q.sem.lambda,chi := q.sem.chi,later := q.sem.later,alpha := q.sc.cursor.alpha,z0 := q.circ.z0,z1 := q.circ.z1} = q.received := by
  obtain ⟨gb,kb,ab,bb,qr,rho,hg,hk,ha,hb,hq,hr,hv⟩ :=
    challenge_receipt24 q.sem q.sc q.circ q.op q.received q.challenges
  rw [hv]

/-- A reached successful opening supplies both successful allocation values.
The proof inspects only the two Option branches of the symbolic closed form. -/
theorem opening_allocations27 {D : Type} (a : Arith5 D) (m : Material5) (x : AspisRR.Public)
    (H : Hash) (st : State) (attempt : Nat) (ctx : Context) (seed : State)
    (success : (closedOpening6 a m x H 2 st attempt ctx seed).cut = .success) :
    ∃ (w : Vector5 1024) (word : Vector5 (2^18)),
      a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w ∧
      a.evaluate (q1Vector24 a m x H st w) = some word := by
  unfold closedOpening6 at success
  simp only [ne_eq,not_true_eq_false,ite_false] at success
  split at success
  · cases success
  · rename_i w hw
    split at success
    · cases success
    · rename_i word he
      refine ⟨w,word,?_,?_⟩
      · simpa only [kBlock24,gBlock24,qVector24,restrictMaterial5] using hw
      · simpa only [q1Vector24,a0Block24,kBlock24,gBlock24,qVector24,restrictMaterial5] using he

/-- Identify the block coordinates actually consumed by challenges7. -/
theorem opening_challenges27 {D : Type} (a : Arith5 D) (m : Material5) (x : AspisRR.Public)
    (H : Hash) (st : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2^18))
    (hw : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (he : a.evaluate (q1Vector24 a m x H st w) = some word)
    (sem : Semantic.Success) (sc : SumResult4) (circ : CircleResult4)
    (op : OpeningResult6) (received : PublicChallenges7)
    (hop : op = (eval H (openingCode a m x 2 st attempt ctx seed)).2)
    (hc : challenges7 sem sc circ op = some received) :
    ∃ rho, received = ⟨sem.lambda,sem.chi,sem.later,sc.cursor.alpha,circ.z0,circ.z1,
      gammaSample5 (gBlock24 a m x H st).squeezed,
      ordinarySample5 (kBlock24 a m x H st).squeezed,
      ordinarySample5 (a0Block24 a m x H st w).squeezed,
      ordinarySample5 (a1Block24 a m x H st attempt ctx seed w word).squeezed,
      (queryReceipt24 a m x H st attempt ctx seed w word).outcome.positions,Semantic.sample rho⟩ := by
  obtain ⟨gb,kb,ab,bb,qr,rho,hg,hk,ha,hb,hq,hr,hv⟩ :=
    challenge_receipt24 sem sc circ op received hc
  have hn := opening_normal24 a m x H st attempt ctx seed w word hw he
  rw [← hop] at hn
  rw [hn.1] at hg hk ha
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at hg hk ha
  rw [hn.2.1] at hb
  rw [hn.2.2.1] at hq
  simp only [Option.some.injEq] at hb hq
  refine ⟨rho.squeezed,?_⟩
  rw [← hg,← hk,← ha,← hb,← hq] at hv
  exact hv

theorem circle_labels27 {C : Type} (a : Arith4 C) (z : C) (x : AspisRR.Public)
    (H : Hash) (cursor : Cursor4) :
    ((eval H (circleCode a z x cursor)).2.rows).map Row4.row =
      List.ofFn (fun i : Fin 2 => 25+i.val) := by
  rw [circleCode_eval]
  rfl

/-- The earlier arithmetic rows cannot shadow any opening row. -/
theorem stage_earlier27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) :
    ∀ z ∈ (body27 H s d).2.priorResult.rows, z.row < 27 := by
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H s d q.ready q.sem q.sc q.circ
    q.accepted q.semantic q.body_cut q.sumcheck q.circle
  have labels := sumcheck_labels23 _ _ _ _ _ _ _ _ _ path cut
  simp only [Nat.add_zero] at labels
  have clabels := circle_labels27 s.arith4 (s.arith4.columns (restrictMaterial4 (restrictMaterial4
    ⟨s.publicInput,d.variant,d.witness,q.ready,q.sem⟩))) s.publicInput H q.sc.cursor
  rw [← hcirc] at clabels
  intro z hz
  simp only [Result4.rows,q.sumcheck,q.circle,Option.map_some,Option.getD_some] at hz
  rcases List.mem_append.mp hz with hz | hz
  · have h : z.row ∈ q.sc.rows.map Row4.row := List.mem_map.mpr ⟨z,hz,rfl⟩
    rw [labels] at h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    have := i.isLt
    omega
  · have h : z.row ∈ q.circ.rows.map Row4.row := List.mem_map.mpr ⟨z,hz,rfl⟩
    rw [clabels] at h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    have := i.isLt
    omega

section Early
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)


theorem bytes_ab27 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (m : Material21) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (later : PublicChallenges7)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower m.ready = some p)
    (w26 : ∀ x, g.w 26 x = 0) (o : Result6) (op : OpeningResult6) (qs : List Nat) :
    let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
    let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
    let sc := (eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem))).2
    let circ := (eval H (circleCode a z x sc.cursor)).2
    let received : PublicChallenges7 := {later with lambda := m.semantic.lambda,chi := m.semantic.chi,later := m.semantic.later,alpha := sc.cursor.alpha,z0 := circ.z0,z1 := circ.z1}
    let c := challengeOf22 g rep ext queryPoint foldPoint received
    let full := fullOf23 pivot g base terminal c (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received) p
    sc.cut = none →
    o.priorResult.sumcheck = some sc → o.priorResult.circle = some circ →
    (o.priorResult.priorCall.privateRun.events.filterMap fun e => match e with
      | .ordinary (.query (.semantic _ r _ b) _ _ _ _) =>
          if r = 14 then some (PublishedRecord8.mk r b) else none
      | _ => none) = [⟨14,(encodeQ23 (fun _ : Fin 1 => maskSum23 pivot g base layout words tower rep pre index variant m.ready m.semantic.helper)).val⟩] →
    let pub := assemble8 o op qs
    recordPayload23 pub 14 = (encodeQ23 (fun _ : Fin 1 => rep.symm full.1.1)).val ∧
    (∀ i : Fin 10, recordPayload23 pub (15+i.val) =
      (encodeQ23 (fun k => rep.symm (wireValues23 (full.1.2.1 i) k))).val) ∧
    recordPayload23 pub 25 = (encodeQ23 (fun k => rep.symm (flattenClaims23 full.1.2.2 k))).val ∧
    recordPayload23 pub 26 = (encodeQ23 (fun l => rep.symm (full.2.1 0 l))).val := by
  dsimp only
  intro success hsc hcirc prefixRows
  let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
  let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
  let sc := (eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem))).2
  let circ := (eval H (circleCode a z x sc.cursor)).2
  let received : PublicChallenges7 := {later with lambda := m.semantic.lambda,chi := m.semantic.chi,later := m.semantic.later,alpha := sc.cursor.alpha,z0 := circ.z0,z1 := circ.z1}
  let c := challengeOf22 g rep ext queryPoint foldPoint received
  let full := fullOf23 pivot g base terminal c (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received) p
  obtain ⟨sc',path',he⟩ := sumcheckCode_eval a z sem x H 10 0 (initialCursor4 a z sem)
  have heq : sc = sc' := congrArg Prod.snd he
  have path : SumPath4 a z sem x H 10 0 (initialCursor4 a z sem) sc := by
    rw [heq]; exact path'
  have hlen : sc.cursor.alpha.length = 10 := by
    simpa only [initialCursor4,List.length_nil,Nat.zero_add] using
      sumcheck_length24 a z sem x H 10 0 (initialCursor4 a z sem) sc path success
  have ha := records_value_a23 pivot g base layout words tower rep ext pre index variant terminal queryPoint foldPoint
    earlyGuard m sem x H {later with z0 := circ.z0,z1 := circ.z1} p sampled w26 success
  have hb := records_value_b23 pivot g base layout words tower rep ext pre index variant terminal queryPoint foldPoint
    earlyGuard m x H later sc.cursor hlen p sampled
  change (rep (maskSum23 pivot g base layout words tower rep pre index variant m.ready m.semantic.helper),sc.rows.map Row4.payload) =
    (full.1.1,List.ofFn (fun i : Fin 10 => (encodeQ23 (fun k => rep.symm (wireValues23 (full.1.2.1 i) k))).val)) at ha
  change circ.rows.map Row4.payload =
    [(encodeQ23 (fun i => rep.symm (flattenClaims23 full.1.2.2 i))).val,
     (encodeQ23 (fun l => rep.symm (full.2.1 0 l))).val] ∧ _ at hb
  have hmask : maskSum23 pivot g base layout words tower rep pre index variant m.ready m.semantic.helper = rep.symm full.1.1 := by
    apply rep.injective
    rw [rep.apply_symm_apply]
    exact congrArg Prod.fst ha
  have labels : sc.rows.map Row4.row = List.ofFn (fun i : Fin 10 => 15+i.val) := by
    simpa only [Nat.add_zero] using sumcheck_labels23 a z sem x H 10 0 (initialCursor4 a z sem) sc path success
  let b : Fin 2 → Bytes := fun i => if i = 0 then
    (encodeQ23 (fun k => rep.symm (flattenClaims23 full.1.2.2 k))).val else
    (encodeQ23 (fun l => rep.symm (full.2.1 0 l))).val
  have cb : circ.rows.map Row4.payload = List.ofFn b := by
    rw [hb.1]; rfl
  have cl : circ.rows.map Row4.row = List.ofFn (fun i : Fin 2 => 25+i.val) := by
    change ((eval H (circleCode a z x sc.cursor)).2.rows).map Row4.row = _
    rw [circleCode_eval]; rfl
  let v : Fin 10 → Bytes := fun i => (encodeQ23 (fun k => rep.symm (wireValues23 (full.1.2.1 i) k))).val
  have hasc : sc.rows.map Row4.payload = List.ofFn v := congrArg Prod.snd ha
  have hp := assemble_early24 o op qs sc circ _ v b hsc hcirc prefixRows labels hasc cl cb
  have h14 := hp.1
  rw [hmask] at h14
  exact ⟨h14,hp.2⟩

end Early


theorem bytes_c27 {D : Type} (a : Arith5 D) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (st : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2^18))
    (hw : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (he : a.evaluate (q1Vector24 a m x H st w) = some word)
    (o : Result6) (qs : List Nat) (earlier : ∀ z ∈ o.priorResult.rows, z.row < 27)
    (C : Columns F 10) (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (sameEmbedding : c.embedding = g.embedding)
    (y1 : a.y1 (a.columns (restrictMaterial5 m)) m.z1 = fun l => ext.symm
      (c.embedding (endpoints c.order c.zx c.zy C 1 l)))
    (inactive : a.inactive (qVector24 a m x H st) (restrictMaterial5 m) = ext.symm
      (columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C))
    (round0 : a.round (qVector24 a m x H st) w = fun k => ext.symm
      (row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) k))
    (round1 : a.round (q1Vector24 a m x H st w) (w1Vector24 a m x H st w) = fun k => ext.symm
      (row30 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) c.alpha0 k))
    (final : a.fold (n:=64) (q1Vector24 a m x H st w)
      (ordinarySample5 (a1Block24 a m x H st attempt ctx seed w word).squeezed) false = fun k => ext.symm
      (row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 k))
    (encode : ∀ {n} (v : Vector5 n), a.encode v = encodeE23 v) :
    let op := (eval H (openingCode a m x 2 st attempt ctx seed)).2
    let pub := assemble8 o op qs
    recordPayload23 pub 27 = (encodeE23 (fun l => ext.symm
      (c.embedding (endpoints c.order c.zx c.zy C 1 l)))).val ∧
    recordPayload23 pub 28 = (encodeE23 (fun _ : Fin 1 => ext.symm
      (columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C))).val ∧
    recordPayload23 pub 29 = (encodeE23 (fun k => ext.symm
      (row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) k))).val ∧
    recordPayload23 pub 30 = bytes (foldedRoot6 x H (foldedInput24 a H attempt ctx seed word) 18) ++
      (encodeE23 (fun k => ext.symm (row30 (n:=64) (SpecAttemptPivot.weights pivot c)
        (batchedLift c.order c.embedding c.gamma C) c.alpha0 k))).val ∧
    recordPayload23 pub 31 = (encodeE23 (fun k => ext.symm
      (row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 k))).val := by
  dsimp only
  have hn := opening_normal24 a m x H st attempt ctx seed w word hw he
  dsimp only at hn
  have hl := assemble_late24 o (eval H (openingCode a m x 2 st attempt ctx seed)).2 qs
    (gBlock24 a m x H st) (kBlock24 a m x H st) (a0Block24 a m x H st w)
    (a1Block24 a m x H st attempt ctx seed w word) (queryReceipt24 a m x H st attempt ctx seed w word)
    hn.1 hn.2.1 hn.2.2.1 ⟨rfl,rfl,rfl,rfl⟩ earlier
  have h27 := hl.1
  have h28 := hl.2.1
  have h29 := hl.2.2.1
  have h30 := hl.2.2.2.1
  have h31 := hl.2.2.2.2
  change recordPayload23 _ 27 = (a.encode (a.y1 (a.columns (restrictMaterial5 m)) m.z1)).val at h27
  rw [y1,encode] at h27
  change recordPayload23 _ 28 = (a.encode (fun _ : Fin 1 => a.inactive (qVector24 a m x H st) (restrictMaterial5 m))).val at h28
  rw [inactive,encode] at h28
  change recordPayload23 _ 29 = (a.encode (a.round (qVector24 a m x H st) w)).val at h29
  rw [round0,encode] at h29
  change recordPayload23 _ 30 = bytes (foldedRoot6 x H (foldedInput24 a H attempt ctx seed word) 18) ++
    (a.encode (a.round (q1Vector24 a m x H st w) (w1Vector24 a m x H st w))).val at h30
  rw [round1,encode] at h30
  change recordPayload23 _ 31 = (a.encode (a.fold (n:=64) (q1Vector24 a m x H st w)
    (ordinarySample5 (a1Block24 a m x H st attempt ctx seed w word).squeezed) false)).val at h31
  rw [final,encode] at h31
  exact ⟨h27,h28,h29,h30,h31⟩

section Late
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)


theorem bytes_c_instance27 (m : Material5) (x : AspisRR.Public) (H : Hash)
    (st : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2^18))
    (o : Result6) (qs : List Nat) (earlier : ∀ z ∈ o.priorResult.rows, z.row < 27) :
    let a0 := arithmetic523 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation
    let a := liftArith521 a0
    let C := a.columns (restrictMaterial5 m)
    let gamma := gammaSample5 (gBlock24 a m x H st).squeezed
    let kappa := ordinarySample5 (kBlock24 a m x H st).squeezed
    let alpha0 := ordinarySample5 (a0Block24 a m x H st w).squeezed
    let alpha1 := ordinarySample5 (a1Block24 a m x H st attempt ctx seed w word).squeezed
    let c0 := openingPublic23 g rep (restrictOpening21 (restrictMaterial5 m)) (ext kappa)
    let c := {c0 with gamma := ext gamma,alpha0 := ext alpha0,alpha1 := ext alpha1}
    a.weights (restrictMaterial5 m) kappa = some w →
    a.evaluate (q1Vector24 a m x H st w) = some word →
    let op := (eval H (openingCode a m x 2 st attempt ctx seed)).2
    let pub := assemble8 o op qs
    recordPayload23 pub 27 = (encodeE23 (fun l => ext.symm
      (c.embedding (endpoints c.order c.zx c.zy C 1 l)))).val ∧
    recordPayload23 pub 28 = (encodeE23 (fun _ : Fin 1 => ext.symm
      (columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C))).val ∧
    recordPayload23 pub 29 = (encodeE23 (fun k => ext.symm
      (row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) k))).val ∧
    recordPayload23 pub 30 = bytes (foldedRoot6 x H (foldedInput24 a H attempt ctx seed word) 18) ++
      (encodeE23 (fun k => ext.symm (row30 (n:=64) (SpecAttemptPivot.weights pivot c)
        (batchedLift c.order c.embedding c.gamma C) c.alpha0 k))).val ∧
    recordPayload23 pub 31 = (encodeE23 (fun k => ext.symm
      (row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 k))).val := by
  dsimp only
  intro hw he
  let a0 := arithmetic523 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation
  let a := liftArith521 a0
  let C := a.columns (restrictMaterial5 m)
  let gamma := gammaSample5 (gBlock24 a m x H st).squeezed
  let kappa := ordinarySample5 (kBlock24 a m x H st).squeezed
  let alpha0 := ordinarySample5 (a0Block24 a m x H st w).squeezed
  let alpha1 := ordinarySample5 (a1Block24 a m x H st attempt ctx seed w word).squeezed
  let c0 := openingPublic23 g rep (restrictOpening21 (restrictMaterial5 m)) (ext kappa)
  let c := {c0 with gamma := ext gamma,alpha0 := ext alpha0,alpha1 := ext alpha1}
  have hv := late_callbacks24 pivot g base words rep ext layout tower pre index variant allocateWeights allocateEvaluation
    C (restrictOpening21 (restrictMaterial5 m)) gamma kappa alpha0 alpha1
  dsimp only at hv
  have hwv : w = (fun j => ext.symm (SpecAttemptPivot.weights pivot c j)) := by
    change (if allocateWeights (restrictOpening21 (restrictMaterial5 m)) kappa then
      some (fun j => ext.symm (SpecAttemptPivot.weights pivot c0 j)) else none) = some w at hw
    split at hw
    · exact (Option.some.inj hw).symm
    · cases hw
  let q := batchedLift c.order c.embedding c.gamma C
  let ww := SpecAttemptPivot.weights pivot c
  have hq : qVector24 a m x H st = fun j => ext.symm (q j) := rfl
  have hq1 : q1Vector24 a m x H st w = fun j => ext.symm (ProtocolRecords.fold (ext alpha0) q j) := by
    change a.fold (n:=256) (qVector24 a m x H st) alpha0 false = _
    rw [hq]
    exact fold_encoded23 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation q alpha0 false
  have hw1 : w1Vector24 a m x H st w = fun j => ext.symm (ProtocolRecords.dual (ext alpha0) ww j) := by
    change a.fold (n:=256) w alpha0 true = _
    rw [hwv]
    exact fold_encoded23 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation ww alpha0 true
  apply bytes_c27 pivot g ext a m x H st attempt ctx seed w word hw he o qs earlier C c rfl
  · apply encoded_vector24 ext
    convert congrArg Prod.fst hv using 1 <;> rfl
  · apply ext.injective
    rw [ext.apply_symm_apply]
    convert congrArg (fun z => z.2.1) hv using 1 <;> rfl
  · rw [hq,hwv]
    apply encoded_vector24 ext
    exact round1024_value23 ext q ww
  · rw [hq1,hw1]
    apply encoded_vector24 ext
    exact round256_value23 ext (ProtocolRecords.fold (ext alpha0) q) (ProtocolRecords.dual (ext alpha0) ww)
  · change a.fold (n:=64) (q1Vector24 a m x H st w) alpha1 false = _
    rw [hq1]
    exact fold_encoded23 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation
      (ProtocolRecords.fold (ext alpha0) q) alpha1 false
  · intro n v; rfl

end Late


theorem bytes_d27 (o : Result6) (op : OpeningResult6)
    (C : Columns F 10) (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (domain : Nat → F × F) (sameOrder : c.order = g.order)
    (chart : ∀ i : Fin 22, ∀ s : Fin 4,
      domain (4*c.queries i+s.val) = fibrePoint24 (c.cx i) (c.cy i) s)
    (geometry : geoBase base c) (typed : C ∈ typedColumns base)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (v1 v2 vf : Fin 22 → OpenedLeaf8)
    (c1 : ∀ i, leafData8 o.priorResult.priorCall.privateRun.events .C1 (c.queries i) = some (v1 i))
    (c2 : ∀ i, leafData8 o.priorResult.priorCall.privateRun.events .C2 (c.queries i) = some (v2 i))
    (noFolded : ∀ i, leafData8 o.priorResult.priorCall.privateRun.events .folded (c.queries i/4) = none)
    (folded : ∀ i, leafData8 op.tree .folded (c.queries i/4) = some (vf i))
    (payload1 : ∀ i, (v1 i).payload = c1Bytes24 g rep C domain (c.queries i))
    (payload2 : ∀ i, (v2 i).payload = c2Bytes24 g rep C domain (c.queries i))
    (payloadF : ∀ i, (vf i).payload = (encodeE23 (fun s : Fin 4 => ext.symm
      (foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0
        (batchedLift c.order c.embedding c.gamma C)) i s))).val) :
    let pub := assemble8 o op (List.ofFn c.queries)
    ∀ i : Fin 22,
      openingPayload23 pub i 0 = c1Bytes24 g rep C domain (c.queries i) ∧
      openingPayload23 pub i 1 = c2Bytes24 g rep C domain (c.queries i) ∧
      openingPayload23 pub i 2 = (encodeE23 (fun s : Fin 4 => ext.symm
        (foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0
          (batchedLift c.order c.embedding c.gamma C)) i s))).val := by
  dsimp only
  have h := assembled_openings24 o op c.queries v1 v2 vf c1 c2 noFolded folded
  intro i
  exact ⟨(h i).1.trans (payload1 i),(h i).2.1.trans (payload2 i),
    (h i).2.2.trans (payloadF i)⟩

section Openings
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)


theorem bytes_d_instance27 (o : Result6) (op : OpeningResult6)
    (ready : Ready) (hs : List Q4) (lambda chi : F)
    (domain : Nat → F × F) (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (x : AspisRR.Public) (H : Hash) (attempt : Nat) (ctx : Context) (seed : State)
    (sameOrder : c.order = g.order) (sameNode : c.node = g.node)
    (geometry : geoBase base c)
    (typed : columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 ready) lambda chi ∈ typedColumns base)
    (chart : ∀ i : Fin 22, ∀ s : Fin 4,
      domain (4*c.queries i+s.val) = fibrePoint24 (c.cx i) (c.cy i) s)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (bounds : ∀ i : Fin 22, c.queries i < 2^18)
    (encoder : ∀ i, i < 2^18 → ready.payload i =
      (c1Leaf23 pivot g base layout words tower rep pre index variant domain (restrictReady21 ready) i).val)
    (helperCells : ∀ row : TraceRows, rep (hs.getD (layout.phys.symm row).val Semantic.zero) =
      columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 ready) lambda chi 26 row)
    (word : Vector5 (2^18)) :
    let C := columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 ready) lambda chi
    let a := liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation)
    let q1 : Vector5 256 := fun j => ext.symm (ProtocolRecords.fold c.alpha0 (batchedLift c.order c.embedding c.gamma C) j)
    let d1 := PVSim.PreludeJoin.input attempt ready
    let enc : Semantic.EncodeC2 := fun r => encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r)
    let d2 := Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))
    let df := foldedInput24 a H attempt ctx seed word
    a.evaluate q1 = some word →
    (∀ i, leafData8 o.priorResult.priorCall.privateRun.events .C1 (c.queries i) =
      leafData8 (bodyEvents3 x H d1 18) .C1 (c.queries i)) →
    (∀ i, leafData8 o.priorResult.priorCall.privateRun.events .C2 (c.queries i) =
      leafData8 (Semantic.tree x H d2 18) .C2 (c.queries i)) →
    (∀ i, leafData8 o.priorResult.priorCall.privateRun.events .folded (c.queries i/4) = none) →
    op.tree = foldedEvents6 x H df 18 →
    let pub := assemble8 o op (List.ofFn c.queries)
    ∀ i : Fin 22,
      openingPayload23 pub i 0 = c1Bytes24 g rep C domain (c.queries i) ∧
      openingPayload23 pub i 1 = c2Bytes24 g rep C domain (c.queries i) ∧
      openingPayload23 pub i 2 = (encodeE23 (fun s : Fin 4 => ext.symm
        (foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0
          (batchedLift c.order c.embedding c.gamma C)) i s))).val := by
  dsimp only
  intro evaluated history1 history2 noFolded tree
  let C := columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 ready) lambda chi
  let a := liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation)
  let q1 : Vector5 256 := fun j => ext.symm (ProtocolRecords.fold c.alpha0 (batchedLift c.order c.embedding c.gamma C) j)
  let d1 := PVSim.PreludeJoin.input attempt ready
  let enc : Semantic.EncodeC2 := fun r => encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r)
  let d2 := Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))
  let df := foldedInput24 a H attempt ctx seed word
  let v1 : Fin 22 → OpenedLeaf8 := fun i => ⟨0x71,d1.payload (c.queries i),d1.salt (c.queries i),PModel.leafWord x H d1 (c.queries i)⟩
  let v2 : Fin 22 → OpenedLeaf8 := fun i => ⟨0xf1,d2.payload (c.queries i),d2.salt (c.queries i),PModel.leafWord x (Semantic.c2Hash H) d2 (c.queries i)⟩
  let vf : Fin 22 → OpenedLeaf8 := fun i => ⟨0x72,df.payload (c.queries i/4),df.salt (c.queries i/4),PModel.leafWord x (foldedHash6 H) df (c.queries i/4)⟩
  apply bytes_d27 g base words rep ext o op C c domain sameOrder chart geometry typed baseLimb v1 v2 vf
  · intro i
    rw [history1 i]
    exact body_leaf_readback8 x H d1 18 (c.queries i) (by simpa [PModel.width] using bounds i)
  · intro i
    rw [history2 i]
    exact c2_retained_leaf11 x H d2 18 (c.queries i) (by simpa [PModel.width] using bounds i)
  · exact noFolded
  · intro i
    rw [tree]
    exact folded_retained_leaf11 x H df 18 (c.queries i/4) (by have := bounds i; simp [PModel.width]; omega)
  · intro i
    change ready.payload (c.queries i) = _
    rw [encoder _ (bounds i)]
    exact c1_payload24 pivot g base words rep layout tower pre index variant domain (restrictReady21 ready) lambda chi _
  · intro i
    change encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 (restrictReady ready)) hs (c.queries i) = _
    exact c2_payload24 pivot g base words rep layout tower pre index variant domain (restrictReady21 ready) hs lambda chi _ helperCells
  · intro i
    change (foldedPayload5 a word (c.queries i/4)).val = _
    rw [folded_payload24 pivot g base words rep ext layout tower pre index variant allocateWeights allocateEvaluation q1 word
      (c.queries i/4) (by have := bounds i; omega) evaluated]
    simp only [q1,ext.apply_symm_apply,foldedOpenings,sameNode]

end Openings

section ActualEarly
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)


theorem restrict_ready27 (r : Ready) (n : Nat) :
    restrictReady21 (restrictReadyN n r) = restrictReady21 r := rfl

theorem material_restrict27 (m : Material4) :
    restrictMaterial21 (restrictMaterial4 m) = restrictMaterial21 m := rfl

theorem arith_columns27 (earlyGuard : List Q4 → Bool) (m : Material4) :
    (liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)).columns
      (restrictMaterial4 m) =
    arithmeticColumns23 pivot g base layout words tower rep pre index variant (restrictMaterial21 m) := rfl

/-- Callback-to-source row14 join at the actual public. The byte premise is
exactly what call_row14_26 extracts, before its arithmetic interpretation. -/
theorem h14_27 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (ready : Ready21) (hs : List Q4) (received : PublicChallenges7)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower ready = some p)
    (w26 : ∀ x, g.w 26 x = 0) (pub : PVSim.Causal.Publication)
    (actual : recordPayload23 pub 14 = Semantic.wide
      (maskSum23 pivot g base layout words tower rep pre index variant ready hs)) :
    recordPayload23 pub 14 = (encodeQ23 (fun _ : Fin 1 => rep.symm
      (row14 (challengeOf22 g rep ext queryPoint foldPoint received).w
        (extraCoefficients g.order g.first)
        (sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received) p.1 p.2)))).val := by
  rw [actual]
  have hC := columns_attachment23 pivot g base layout words tower rep ext pre index variant
    queryPoint foldPoint ready received p sampled
  change columnsAt23 pivot g base layout words tower pre index variant ready (rep received.lambda) (rep received.chi) =
    sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received) p.1 p.2 at hC
  change Semantic.wide _ = (encodeQ23 (fun _ : Fin 1 => rep.symm
    (row14 g.w (extraCoefficients g.order g.first) _))).val
  rw [← hC, row14_helper_blind23 pivot g base layout words tower pre index variant w26]
  rfl


/-- Early byte fields on reached stage data of the installed arithmetic.
The callback identities are definitional at instance23. -/
theorem stage_bytes_ab27 {D : Type} (H : Hash) (s : CallInputs7 (ArithmeticColumns23 F) D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (arith : s.arith4 = liftArith421
      (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard))
    (mask : s.maskSum = fun r hs => maskSum23 pivot g base layout words tower rep pre index variant
      (restrictReady21 r) hs)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some p)
    (w26 : ∀ x, g.w 26 x = 0) :
    let c := challengeOf22 g rep ext queryPoint foldPoint q.received
    let full := fullOf23 pivot g base terminal c
      (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received) p
    recordPayload23 pub 14 = (encodeQ23 (fun _ : Fin 1 => rep.symm full.1.1)).val ∧
    (∀ i : Fin 10, recordPayload23 pub (15+i.val) =
      (encodeQ23 (fun k => rep.symm (wireValues23 (full.1.2.1 i) k))).val) ∧
    recordPayload23 pub 25 = (encodeQ23 (fun k => rep.symm (flattenClaims23 full.1.2.2 k))).val ∧
    recordPayload23 pub 26 = (encodeQ23 (fun l => rep.symm (full.2.1 0 l))).val := by
  let m : Material21 := ⟨s.publicInput,d.variant,d.witness,restrictReady21 q.ready,restrictSemantic21 q.sem⟩
  let a := liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard)
  let z := arithmeticColumns23 pivot g base layout words tower rep pre index variant m
  let sc := (eval H (sumcheckCode a z q.sem s.publicInput 10 0 (initialCursor4 a z q.sem))).2
  let circ := (eval H (circleCode a z s.publicInput sc.cursor)).2
  have hstage := stage_sumcheck27 H s d pub q
  have hsc : q.sc = sc := by
    have htmp := hstage.1
    change q.sc = (eval H (sumcheckCode s.arith4
      (s.arith4.columns (restrictMaterial4 (restrictMaterial4
        ⟨s.publicInput,d.variant,d.witness,q.ready,q.sem⟩))) q.sem s.publicInput 10 0
      (initialCursor4 s.arith4 _ q.sem))).2 at htmp
    rw [arith,arith_columns27,material_restrict27] at htmp
    exact htmp
  have hcirc : q.circ = circ := by
    have hc := hstage.2.2
    rw [arith,arith_columns27,material_restrict27,hsc] at hc
    exact hc
  have cut : sc.cut = none := by rw [← hsc]; exact hstage.2.1
  have hsc' : (body27 H s d).2.priorResult.sumcheck = some sc := by rw [← hsc]; exact q.sumcheck
  have hcirc' : (body27 H s d).2.priorResult.circle = some circ := by rw [← hcirc]; exact q.circle
  have hp := six_row14_bytes26 H s d q.ready q.sem q.accepted q.semantic
  have hmaskBytes : Semantic.wide (s.maskSum (restrictReady q.ready) q.sem.helper) =
      (encodeQ23 (fun _ : Fin 1 => maskSum23 pivot g base layout words tower rep pre index variant
        m.ready m.semantic.helper)).val := by
    rw [mask]
    rfl
  rw [hmaskBytes] at hp
  change ((body27 H s d).2.priorResult.priorCall.privateRun.events.filterMap row14Event26) =
    [⟨14,(encodeQ23 (fun _ : Fin 1 => maskSum23 pivot g base layout words tower rep pre index variant
      m.ready m.semantic.helper)).val⟩] at hp
  have joined := bytes_ab27 pivot g base words rep ext layout tower pre index variant terminal
    queryPoint foldPoint earlyGuard m q.sem s.publicInput H q.received p sampled w26
    (body27 H s d).2 q.op q.received.queries cut hsc' hcirc' hp
  have hr := stage_received27 H s d pub q
  rw [hsc,hcirc] at hr
  change {q.received with lambda := m.semantic.lambda,chi := m.semantic.chi,later := m.semantic.later,alpha := sc.cursor.alpha,z0 := circ.z0,z1 := circ.z1} = q.received at hr
  dsimp only at joined
  rw [hr] at joined
  dsimp only
  refine ⟨(congrArg (fun p => recordPayload23 p 14) q.publication).trans joined.1,?_,
    (congrArg (fun p => recordPayload23 p 25) q.publication).trans joined.2.2.1,
    (congrArg (fun p => recordPayload23 p 26) q.publication).trans joined.2.2.2⟩
  intro i
  exact (congrArg (fun p => recordPayload23 p (15+i.val)) q.publication).trans (joined.2.1 i)

/-- The late callback columns are those of the same received public and pair. -/
theorem stage_columns27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some p) :
    columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 q.ready)
      (rep q.sem.lambda) (rep q.sem.chi) =
    sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received) p.1 p.2 := by
  have hr := stage_received27 H s d pub q
  have hl := congrArg PublicChallenges7.lambda hr
  have hc := congrArg PublicChallenges7.chi hr
  change q.sem.lambda = q.received.lambda at hl
  change q.sem.chi = q.received.chi at hc
  rw [hl,hc]
  exact columns_attachment23 pivot g base layout words tower rep ext pre index variant
    queryPoint foldPoint (restrictReady21 q.ready) q.received p sampled

end ActualEarly

section ActualLate
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

theorem opening_columns27 (m : Material5) :
    (liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant
      g.node allocateWeights allocateEvaluation)).columns m =
    (arithmeticColumns23 pivot g base layout words tower rep pre index variant (restrictMaterial21 m.material)).1 := rfl

theorem stage_bytes_c27 {C : Type} (H : Hash) (s : CallInputs7 C (Columns F 10)) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (arith : s.arith5 = liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant
      g.node allocateWeights allocateEvaluation))
    (variantTwo : d.variant = 2)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some p) :
    let c := challengeOf22 g rep ext queryPoint foldPoint q.received
    let C := sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received) p.1 p.2
    ∃ root : State,
      recordPayload23 pub 27 = (encodeE23 (fun l => ext.symm
        (c.embedding (endpoints c.order c.zx c.zy C 1 l)))).val ∧
      recordPayload23 pub 28 = (encodeE23 (fun _ : Fin 1 => ext.symm
        (columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C))).val ∧
      recordPayload23 pub 29 = (encodeE23 (fun k => ext.symm
        (row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) k))).val ∧
      recordPayload23 pub 30 = bytes root ++ (encodeE23 (fun k => ext.symm
        (row30 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) c.alpha0 k))).val ∧
      recordPayload23 pub 31 = (encodeE23 (fun k => ext.symm
        (row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 k))).val := by
  let a := liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant
    g.node allocateWeights allocateEvaluation)
  let m := restrictMaterial5 ⟨restrictMaterial4
    ⟨s.publicInput,d.variant,d.witness,q.ready,q.sem⟩,q.sc.cursor.alpha,q.circ.z0,q.circ.z1⟩
  obtain ⟨ctx,seed,hop⟩ := stage_opening27 H s d pub q
  rw [arith] at hop
  change q.op = (eval H (openingCode a m s.publicInput d.variant q.circ.state (nonceId d.coins.1) ctx seed)).2 at hop
  have hop := hop.trans (congrArg (fun v => (eval H (openingCode a m s.publicInput v
    q.circ.state (nonceId d.coins.1) ctx seed)).2) variantTwo)
  have success : (closedOpening6 a m s.publicInput H 2 q.circ.state (nonceId d.coins.1) ctx seed).cut = .success := by
    have hclosed := hop
    rw [openingCode_eval] at hclosed
    dsimp only at hclosed
    exact (congrArg OpeningResult6.cut hclosed).symm.trans q.op_cut
  obtain ⟨w,word,hw,he⟩ := opening_allocations27 a m s.publicInput H q.circ.state
    (nonceId d.coins.1) ctx seed success
  obtain ⟨rho,hv⟩ := opening_challenges27 a m s.publicInput H q.circ.state
    (nonceId d.coins.1) ctx seed w word hw he q.sem q.sc q.circ q.op q.received hop q.challenges
  have joined := bytes_c_instance27 pivot g base words rep ext layout tower pre index variant
    allocateWeights allocateEvaluation m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word
    (body27 H s d).2 q.received.queries (stage_earlier27 H s d pub q) hw he
  have hC := stage_columns27 pivot g base words rep ext layout tower pre index variant H s d pub q
    queryPoint foldPoint p sampled
  dsimp only at joined ⊢
  refine ⟨foldedRoot6 s.publicInput H (foldedInput24 a H (nonceId d.coins.1) ctx seed word) 18,?_⟩
  have hpub : pub = assemble8 (body27 H s d).2
      (eval H (openingCode a m s.publicInput 2 q.circ.state (nonceId d.coins.1) ctx seed)).2 q.received.queries := by
    exact q.publication.trans (congrArg (fun op => assemble8 (body27 H s d).2 op q.received.queries) hop)
  -- Rewrite projections, never the dependent Stage27 parameter.
  have h27 := (congrArg (fun p => recordPayload23 p 27) hpub).trans joined.1
  have h28 := (congrArg (fun p => recordPayload23 p 28) hpub).trans joined.2.1
  have h29 := (congrArg (fun p => recordPayload23 p 29) hpub).trans joined.2.2.1
  have h30 := (congrArg (fun p => recordPayload23 p 30) hpub).trans joined.2.2.2.1
  have h31 := (congrArg (fun p => recordPayload23 p 31) hpub).trans joined.2.2.2.2
  -- Only the fields used by the late maps are unfolded.
  unfold SpecAttemptPivot.weights at h29 h30 ⊢
  have all := And.intro h27 (And.intro h28 (And.intro h29 (And.intro h30 h31)))
  simpa only [challengeOf22,hv,openingPublic23,opening_columns27,arithmeticColumns23,
    restrictOpening21,restrictMaterial21,restrictMaterial5,restrictMaterial4,restrictReady,restrict_ready27,
    restrictSemantic21,m,hC,SpecAttemptPivot.weights,apply_ite] using all

end ActualLate


section Histories

def strip27 (es : List EEvent) : List SEvent := es.filterMap fun e => match e with
  | .read _ => none
  | .structured e => some e


theorem strip_append27 (xs ys : List EEvent) : strip27 (xs++ys) = strip27 xs ++ strip27 ys :=
  List.filterMap_append


theorem strip_reads27 (fs : List ExtraFrame) : strip27 (fs.map EEvent.read) = [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simpa only [List.map_cons,strip27,List.filterMap_cons] using ih


theorem strip_structured27 (es : List SEvent) (n : Nat) :
    strip27 (es.map (fun e => EEvent.structured (relocate n e))) = es.map (relocate n) := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa only [List.map_cons,strip27,List.filterMap_cons,List.map_cons]
      using congrArg (List.cons (relocate n e)) ih


theorem leaf_append27 (xs ys : List SEvent) (t : Tree) (i : Nat) :
    leafData8 (xs++ys) t i = (leafData8 xs t i).or (leafData8 ys t i) := by
  simp only [leafData8,List.findSome?_append]


theorem leaf_relocate27 (es : List SEvent) (n : Nat) (t : Tree) (i : Nat) :
    leafData8 (es.map (relocate n)) t i = leafData8 es t i := by
  simp only [leafData8,List.findSome?_map]
  congr 1
  funext e
  cases e <;> rfl


theorem leaf_projected27 (n : Nat) (coins : Coins) (store : Store) (es : List EEvent)
    (t : Tree) (i : Nat) :
    leafData8 (PVSim.ConsumerBridge.projected n ⟨coins,store,es,.Rejected .entropyZero⟩).events t i =
      leafData8 (strip27 es) t i := by
  have he : (PVSim.ConsumerBridge.projected n ⟨coins,store,es,.Rejected .entropyZero⟩).events =
      (strip27 es).map (PVSim.ConsumerBridge.restore n) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | read f => exact ih
      | structured e =>
        simpa only [PVSim.ConsumerBridge.projected,strip27,List.filterMap_cons,List.map_cons]
          using congrArg (List.cons (PVSim.ConsumerBridge.restore n e)) ih
  rw [he,leafData_restore11]


theorem leaf_step27 (x : AspisRR.Public) (H : Hash) (st : State) (r : Nat)
    (tag : Fin 256) (payload : Bytes) (t : Tree) (i : Nat) :
    leafData8 (strip27 (Semantic.step x H st r tag payload).events) t i = none := by
  simp [strip27,Semantic.step,Semantic.query,leafData8]


theorem leaf_rows27 (x : AspisRR.Public) (H : Hash) (payload : Nat → Fin 256 × Bytes)
    (r n : Nat) (st : State) (t : Tree) (i : Nat) :
    leafData8 (strip27 (Semantic.rows x H payload r n st).events) t i = none := by
  induction n generalizing r st with
  | zero => rfl
  | succ n ih =>
    simp only [Semantic.rows,strip_append27,leaf_append27,leaf_step27,Option.or_none,Option.none_or,ih]


theorem leaf_run27 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (h : Nat) (t : Tree) (i : Nat) :
    leafData8 (PModel.run x H d h).events t i = leafData8 (bodyEvents3 x H d h) t i := by
  simp only [PModel.events_exact,bodyEvents3,leaf_append27,leafData8,List.findSome?_append,List.findSome?_cons,
    List.findSome?_nil,Option.or_none]


attribute [local irreducible] Semantic.root Semantic.tree Semantic.rows Semantic.step PModel.foldRow

/-- The semantic event stream adds just its actual C2 history to leaf lookup;
all challenge/framing events are retained but cannot be selected as leaves. -/
theorem semantic_history27 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (ready : Ready) (st : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store ready st prior helper pad enc mask)).2.outcome = .success sem)
    (t : Tree) (i : Nat) :
    leafData8 (strip27 (eval H (semanticCode x attempt coins store ready st prior helper pad enc mask)).2.events) t i =
      (leafData8 (strip27 prior) t i).or
        (leafData8 (Semantic.tree x H (Semantic.c2Input attempt ready sem.helper
          (fun _ => enc (restrictReady ready))) 18) t i) := by
  obtain ⟨raw,hs,hh,hp,hlen,hsum,hsem,hevents⟩ :=
    semantic_data26 x H attempt coins store ready st prior helper pad enc mask sem success
  have hhelper := congrArg Semantic.Success.helper hsem
  change sem.helper = hs at hhelper
  rw [hhelper,hevents]
  simp only [strip_append27,strip_structured27,leaf_append27,leaf_step27,leaf_rows27,
    leaf_relocate27,Option.or_none,Option.none_or]


theorem call_leaf27 (x : AspisRR.Public) (h : AspisRR.History) (H : Hash)
    (n : Nat) (v : Semantic.Run) (t : Tree) (i : Nat) :
    leafData8 (call3 x h H n v).privateRun.events t i = leafData8 (strip27 v.events) t i := by
  exact leaf_projected27 n v.coins v.store v.events t i


theorem tree_leaf27 (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (h : Nat) (t : Tree) (i : Nat) :
    leafData8 (eval H (treeCode x d h)).2.events t i = leafData8 (bodyEvents3 x H d h) t i := by
  rw [treeCode_eval]
  exact leaf_run27 x H d h t i


theorem eval_bind_output27 {X Y : Type} (H : Hash) (p : Program Bytes State X)
    (k : X → Program Bytes State Y) :
    (eval H (bind p k)).2 = (eval H (k (eval H p).2)).2 := by
  rw [eval_bind]


theorem record_output27 {X : Type} (H : Hash) (p : Program Bytes State X) :
    (eval H (record p)).2 = eval H p := by
  rw [record_eval]


theorem bind_call_leaf27 (H : Hash) (p : Program Bytes State SRun)
    (k : SRun → Program Bytes State Semantic.Run) (x : AspisRR.Public) (h : AspisRR.History)
    (H0 : Hash) (n : Nat) (t : Tree) (i : Nat) :
    leafData8 (eval H (bind p (fun tr => bind (k tr) (fun v =>
      .done (call3 x h H0 n v))))).2.privateRun.events t i =
    leafData8 (strip27 (eval H (k (eval H p).2)).2.events) t i := by
  rw [eval_bind_output27,eval_bind_output27]
  simp only [eval_done26]
  exact call_leaf27 _ _ _ _ _ _ _


/-- Prefix leaf projection before any concrete tree/log reduction. -/
theorem prefix_leaf27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (ready : Ready) (ha : (preludeRun26 H s d).2.outcome = .Accepted ready) (t : Tree) (i : Nat) :
    leafData8 (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum)).2.privateRun.events t i =
    leafData8 (strip27 (semanticRun26 H s d ready).2.events) t i := by
  have ha' := ha
  change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
    d.available d.store)).2.outcome = .Accepted ready at ha'
  unfold honestCode3
  rw [eval_bind_output27,record_output27]
  dsimp only
  rw [ha']
  exact bind_call_leaf27 _ _ _ _ _ _ _ _ _


attribute [local irreducible] PModel.run bodyEvents3


theorem prior_leaf27 (trace : List ExtraFrame) (tr : SRun) (t : Tree) (i : Nat) :
    leafData8 (strip27 (trace.map EEvent.read ++
      tr.events.map (fun e => EEvent.structured (relocate trace.length e)))) t i =
    leafData8 tr.events t i := by
  simp only [strip_append27,strip_reads27,strip_structured27,List.nil_append,leaf_relocate27]


/-- Projection of this reached prefix, with its real C1 tree and real C2
helper list. No supplied history equation is assumed. -/
theorem stage_history27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) (t : Tree) (i : Nat) :
    leafData8 (body27 H s d).2.priorResult.priorCall.privateRun.events t i =
      (leafData8 (bodyEvents3 s.publicInput H (input (nonceId d.coins.1) q.ready) 18) t i).or
      (leafData8 (Semantic.tree s.publicInput H
        (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper
          (fun _ => s.encodeC2 (restrictReady q.ready))) 18) t i) := by
  let p := preludeRun26 H s d
  generalize htree : eval H (treeCode s.publicInput (input (nonceId d.coins.1) q.ready) 18) = tr
  let prior := p.2.trace.map EEvent.read ++ tr.2.events.map
    (fun e => EEvent.structured (relocate p.2.trace.length e))
  let run := fun tr : List (Bytes × State) × SRun =>
    eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins p.2.store q.ready (lastState3 tr.2)
      (p.2.trace.map EEvent.read ++ tr.2.events.map (fun e => .structured (relocate p.2.trace.length e)))
      s.helper (Semantic.applyPadding s.padding) s.encodeC2 s.maskSum)
  have transport : semanticRun26 H s d q.ready = run tr := by
    change run (eval H (treeCode s.publicInput (input (nonceId d.coins.1) q.ready) 18)) = run tr
    exact congrArg run htree
  have hs : (run tr).2.outcome = .success q.sem :=
    (congrArg (fun out => out.2.outcome) transport).symm.trans q.semantic
  have h := semantic_history27 s.publicInput H (nonceId d.coins.1) d.coins p.2.store
    q.ready (lastState3 tr.2) prior s.helper (Semantic.applyPadding s.padding) s.encodeC2 s.maskSum
    q.sem hs t i
  have original := (congrArg (fun out : List (Bytes × State) × SRun =>
    leafData8 out.2.events t i) htree).symm.trans (tree_leaf27 _ _ _ _ _ _)
  have hp := (prior_leaf27 p.2.trace tr.2 t i).trans original
  have projected := (congrArg (fun call => leafData8 call.privateRun.events t i)
    (six_priorCall26 H s d)).trans (prefix_leaf27 H s d q.ready q.accepted t i)
  have shifted := congrArg (fun out : List (Bytes × State) × Semantic.Run =>
    leafData8 (strip27 out.2.events) t i) transport
  exact projected.trans (shifted.trans (h.trans (congrArg (fun v => v.or
    (leafData8 (Semantic.tree s.publicInput H
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper
        (fun _ => s.encodeC2 (restrictReady q.ready))) 18) t i)) hp)))


theorem or_right_none27 {X : Type} (a : Option X) : a.or none = a := by cases a <;> rfl

theorem or_left_none27 {X : Type} (a : Option X) : (none : Option X).or a = a := rfl

/-- The three source histories required by records_value_d_instance24,
now derived from the actual stage event stream. -/
theorem stage_original27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) (i j : Nat) :
    leafData8 (body27 H s d).2.priorResult.priorCall.privateRun.events .C1 i =
      leafData8 (bodyEvents3 s.publicInput H (input (nonceId d.coins.1) q.ready) 18) .C1 i ∧
    leafData8 (body27 H s d).2.priorResult.priorCall.privateRun.events .C2 i =
      leafData8 (Semantic.tree s.publicInput H
        (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper
          (fun _ => s.encodeC2 (restrictReady q.ready))) 18) .C2 i ∧
    leafData8 (body27 H s d).2.priorResult.priorCall.privateRun.events .folded j = none := by
  have h1 := stage_history27 H s d pub q .C1 i
  have h2 := stage_history27 H s d pub q .C2 i
  have hf := stage_history27 H s d pub q .folded j
  let d2 := Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper
    (fun _ => s.encodeC2 (restrictReady q.ready))
  have n1 := c2_miss24 s.publicInput H d2 18 i .C1 (by decide)
  have n2 := body_miss24 s.publicInput H (input (nonceId d.coins.1) q.ready) 18 i .C2 (by decide)
  have nf1 := body_miss24 s.publicInput H (input (nonceId d.coins.1) q.ready) 18 j .folded (by decide)
  have nf2 := c2_miss24 s.publicInput H d2 18 j .folded (by decide)
  refine ⟨h1.trans ((congrArg (fun z => (leafData8 (bodyEvents3 s.publicInput H
      (input (nonceId d.coins.1) q.ready) 18) .C1 i).or z) n1).trans (or_right_none27 _)),?_,?_⟩
  · exact h2.trans ((congrArg (fun z => z.or (leafData8 (Semantic.tree s.publicInput H d2 18) .C2 i)) n2).trans
      (or_left_none27 _))
  · exact hf.trans ((congrArg₂ Option.or nf1 nf2).trans rfl)

end Histories

section SourcePayloads
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)


/-- No oracle-dependent payload field is read when encoding C1's polynomial. -/
theorem c1_words27 (domain : Nat → F × F) (r : Ready21) (payload : Nat → Bytes) (i : Nat) :
    c1Leaf23 pivot g base layout words tower rep pre index variant domain {r with payload := payload} i =
      c1Leaf23 pivot g base layout words tower rep pre index variant domain r i := rfl


/-- C1's payload comes from this prelude's actual encoder application. -/
theorem stage_encoder27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) (domain : Nat → F × F)
    (encoder : d.encoder = encoderC123 pivot g base layout words tower rep pre index variant domain) :
    ∀ i, q.ready.payload i =
      (c1Leaf23 pivot g base layout words tower rep pre index variant domain (restrictReady21 q.ready) i).val := by
  obtain ⟨sec,ns,raw,hsec,hres,accepted,hr⟩ :=
    prelude_material26 H d s.publicInput q.ready q.accepted
  have hp := (material_accepted25 H (eraseEncoder d.encoder) d.witness
    (preludeContext26 H ⟨s.publicInput,d.variant⟩ sec) sec ns raw accepted).2.2
  have hpay := congrArg Ready21.payload hr
  have hm := congrArg Ready21.maskWords hr
  have hd := congrArg Ready21.dWords hr
  change q.ready.payload = raw.payload at hpay
  change q.ready.maskWords = raw.maskWords at hm
  change q.ready.dWords = raw.dWords at hd
  intro i
  rw [congrFun hpay i,congrFun hp i,encoder,encoderC1_value23,← hm,← hd]
  exact congrArg Subtype.val (c1_words27 pivot g base words rep layout tower pre index variant domain
    (restrictReady21 q.ready) (fun _ => []) i)


theorem zip_ofFn27 {X Y Z : Type} (f : X → Y → Z) (n : Nat) (x : Fin n → X) (y : Fin n → Y) :
    (List.ofFn x).zipWith f (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ,List.zipWith_cons_cons,ih]


/-- The mathematical lane26 in sourceColumns is the raw helper plus its B
padding. TerminalShape supplies the helper's zero-on-inactive fact. -/
theorem helper_column27 (terminalShape : TraceReadsP.TerminalShape pivot g) (r : Ready21) (lambda chi : F) :
    columnsAt23 pivot g base layout words tower pre index variant r lambda chi 26 =
      TraceValidityP.helperR pre index variant lambda chi +
        balanceColumnsAt pivot g.inactive (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
          (readyPair23 pivot g base layout words tower r).2) 26 := by
  have hb := MaskValidity2Pivot.balanced_fixed pivot g.inactive
    (TraceValidityP.helperR pre index variant lambda chi)
    (TraceValidityP.helper_balanced pivot g terminalShape pre index variant lambda chi)
  unfold columnsAt23 sourceColumns
  have hl : ¬ aLane (26 : Fin 29) := by norm_num [aLane]
  simp only [aColumns,bColumns,hl,ite_false,Pi.add_apply,Pi.zero_apply,zero_add]
  simp only [balanceColumnsAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  change balancedAt pivot g.inactive (witnessAt23 pivot g pre index variant lambda chi 26 + _) = _
  rw [map_add]
  have hw : witnessAt23 pivot g pre index variant lambda chi 26 = TraceValidityP.helperR pre index variant lambda chi := by
    funext row
    simp only [witnessAt23,ite_true]
  rw [hw,hb]


/-- Per-run padded-helper join from the actual two successful callbacks.
Only the native addition representation law and the public terminal shape
remain; a helper-cell/source equality is not a premise. -/
theorem padded_helper27 (terminalShape : TraceReadsP.TerminalShape pivot g)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (r : Ready21) (lambda chi : Q4) (raw hs : List Q4)
    (helper : helper23 pivot g layout rep pre index variant lambda chi = .ok raw)
    (padded : Semantic.applyPadding (padding23 pivot g base layout words tower rep r) raw = .ok hs) :
    ∀ row : TraceRows, rep (hs.getD (layout.phys.symm row).val Semantic.zero) =
      columnsAt23 pivot g base layout words tower pre index variant r (rep lambda) (rep chi) 26 row := by
  have hraw : raw = List.ofFn (fun k => rep.symm
      (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k))) := by
    unfold helper23 at helper
    split at helper
    · exact (Except.ok.inj helper).symm
    · cases helper
  have hp := padded
  rw [hraw] at hp
  unfold Semantic.applyPadding at hp
  split at hp
  · cases hp
  · have hhs : hs = List.ofFn (fun k => Semantic.add
        (rep.symm (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k)))
        ((padding23 pivot g base layout words tower rep r).values k)) := by
      have he := (Except.ok.inj hp).symm
      rw [← List.ofFn_eq_map,zip_ofFn27] at he
      exact he
    intro row
    rw [hhs,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    simp only [dite_eq_left (layout.phys.symm row).isLt,Option.getD_some,addLaw,
      rep.apply_symm_apply,padding23,Equiv.apply_symm_apply]
    have hc := congrFun (helper_column27 pivot g base words layout tower pre index variant terminalShape
      r (rep lambda) (rep chi)) row
    change TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys (layout.phys.symm row)) +
      balanceColumnsAt pivot g.inactive (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
        (readyPair23 pivot g base layout words tower r).2) 26 (layout.phys (layout.phys.symm row)) = _
    rw [Equiv.apply_symm_apply]
    exact hc.symm


/-- Actual helper and padding successes at the received lambda/chi. -/
theorem semantic_helper_data27 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (ready : Ready) (st : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (success : (eval H (semanticCode x attempt coins store ready st prior helper pad enc mask)).2.outcome = .success sem) :
    ∃ raw, helper sem.lambda sem.chi = .ok raw ∧ pad raw = .ok sem.helper := by
  obtain ⟨raw,hs,hh,hp,hlen,hsum,hsem,hevents⟩ :=
    semantic_data26 x H attempt coins store ready st prior helper pad enc mask sem success
  have hl := congrArg Semantic.Success.lambda hsem
  have hc := congrArg Semantic.Success.chi hsem
  have hv := congrArg Semantic.Success.helper hsem
  refine ⟨raw,?_,?_⟩
  · rw [hl,hc]
    exact hh
  · rw [hv]
    exact hp

theorem stage_helper27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub)
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (helper : s.helper = helper23 pivot g layout rep pre index variant)
    (padding : s.padding = padding23 pivot g base layout words tower rep (restrictReady21 q.ready)) :
    ∀ row : TraceRows, rep (q.sem.helper.getD (layout.phys.symm row).val Semantic.zero) =
      columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 q.ready)
        (rep q.sem.lambda) (rep q.sem.chi) 26 row := by
  let p := preludeRun26 H s d
  generalize htree : eval H (treeCode s.publicInput (input (nonceId d.coins.1) q.ready) 18) = tr
  let prior := p.2.trace.map EEvent.read ++ tr.2.events.map (fun e => .structured (relocate p.2.trace.length e))
  let run := fun tr : List (Bytes × State) × SRun =>
    eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins p.2.store q.ready (lastState3 tr.2)
      (p.2.trace.map EEvent.read ++ tr.2.events.map (fun e => .structured (relocate p.2.trace.length e)))
      s.helper (Semantic.applyPadding s.padding) s.encodeC2 s.maskSum)
  have transport : semanticRun26 H s d q.ready = run tr := by
    change run (eval H (treeCode s.publicInput (input (nonceId d.coins.1) q.ready) 18)) = run tr
    exact congrArg run htree
  have hs : (run tr).2.outcome = .success q.sem :=
    (congrArg (fun out => out.2.outcome) transport).symm.trans q.semantic
  obtain ⟨raw,hh,hp⟩ := semantic_helper_data27 s.publicInput H (nonceId d.coins.1) d.coins
    p.2.store q.ready (lastState3 tr.2) prior s.helper (Semantic.applyPadding s.padding)
    s.encodeC2 s.maskSum q.sem hs
  rw [helper] at hh
  rw [padding] at hp
  exact padded_helper27 pivot g base words rep layout tower pre index variant terminalShape addLaw
    (restrictReady21 q.ready) q.sem.lambda q.sem.chi raw q.sem.helper hh hp

end SourcePayloads

/-- The actual successful scanner's positions, in their received order. -/
theorem stage_queries27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) (variantTwo : d.variant = 2) :
    q.received.queries.length = 22 ∧
    List.ofFn (fun i : Fin 22 => q.received.queries.getD i.val 0) = q.received.queries ∧
    ∀ i : Fin 22, q.received.queries.getD i.val 0 < 2^18 := by
  obtain ⟨ctx,seed,hop⟩ := stage_opening27 H s d pub q
  let m := restrictMaterial5 ⟨restrictMaterial4
    ⟨s.publicInput,d.variant,d.witness,q.ready,q.sem⟩,q.sc.cursor.alpha,q.circ.z0,q.circ.z1⟩
  change q.op = (eval H (openingCode s.arith5 m s.publicInput d.variant
    q.circ.state (nonceId d.coins.1) ctx seed)).2 at hop
  have hop := hop.trans (congrArg (fun v => (eval H (openingCode s.arith5 m s.publicInput v
    q.circ.state (nonceId d.coins.1) ctx seed)).2) variantTwo)
  rw [openingCode_eval] at hop
  dsimp only at hop
  have success := (congrArg OpeningResult6.cut hop).symm.trans q.op_cut
  have hc := q.challenges
  rw [hop] at hc
  have h := published_queries24 s.arith5 m s.publicInput H 2 q.circ.state (nonceId d.coins.1)
    ctx seed q.sem q.sc q.circ q.received success hc
  -- Its first two conjuncts are the 22-table identity and scanner bounds.
  exact ⟨h.1,h.2.1,fun i => (h.2.2 i).1⟩


section ActualOpenings
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

theorem stage_bytes_d27 {C : Type} (H : Hash) (s : CallInputs7 C (Columns F 10)) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (arith : s.arith5 = liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant
      g.node allocateWeights allocateEvaluation))
    (encoder : d.encoder = encoderC123 pivot g base layout words tower rep pre index variant domain)
    (enc : s.encodeC2 = fun r => encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r))
    (helper : s.helper = helper23 pivot g layout rep pre index variant)
    (padding : s.padding = padding23 pivot g base layout words tower rep (restrictReady21 q.ready))
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (variantTwo : d.variant = 2)
    (geometry : geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (typed : columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 q.ready)
      (rep q.sem.lambda) (rep q.sem.chi) ∈ typedColumns base)
    (chart : ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    let c := challengeOf22 g rep ext queryPoint foldPoint q.received
    let C0 := columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 q.ready)
      (rep q.sem.lambda) (rep q.sem.chi)
    ∀ i : Fin 22,
      openingPayload23 pub i 0 = c1Bytes24 g rep C0 domain (c.queries i) ∧
      openingPayload23 pub i 1 = c2Bytes24 g rep C0 domain (c.queries i) ∧
      openingPayload23 pub i 2 = (encodeE23 (fun k : Fin 4 => ext.symm
        (foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0
          (batchedLift c.order c.embedding c.gamma C0)) i k))).val := by
  let a := liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant
    g.node allocateWeights allocateEvaluation)
  let m := restrictMaterial5 ⟨restrictMaterial4
    ⟨s.publicInput,d.variant,d.witness,q.ready,q.sem⟩,q.sc.cursor.alpha,q.circ.z0,q.circ.z1⟩
  let c := challengeOf22 g rep ext queryPoint foldPoint q.received
  let C0 := columnsAt23 pivot g base layout words tower pre index variant (restrictReady21 q.ready)
    (rep q.sem.lambda) (rep q.sem.chi)
  obtain ⟨ctx,seed,hop⟩ := stage_opening27 H s d pub q
  rw [arith] at hop
  change q.op = (eval H (openingCode a m s.publicInput d.variant q.circ.state (nonceId d.coins.1) ctx seed)).2 at hop
  have hop := hop.trans (congrArg (fun v => (eval H (openingCode a m s.publicInput v
    q.circ.state (nonceId d.coins.1) ctx seed)).2) variantTwo)
  have hclosed := hop
  rw [openingCode_eval] at hclosed
  dsimp only at hclosed
  have success := (congrArg OpeningResult6.cut hclosed).symm.trans q.op_cut
  obtain ⟨w,word,hw,he⟩ := opening_allocations27 a m s.publicInput H q.circ.state
    (nonceId d.coins.1) ctx seed success
  obtain ⟨rho,hv⟩ := opening_challenges27 a m s.publicInput H q.circ.state
    (nonceId d.coins.1) ctx seed w word hw he q.sem q.sc q.circ q.op q.received hop q.challenges
  have hg : q.received.gamma = gammaSample5 (gBlock24 a m s.publicInput H q.circ.state).squeezed := by rw [hv]
  have ha0 : q.received.alpha0 = ordinarySample5 (a0Block24 a m s.publicInput H q.circ.state w).squeezed := by rw [hv]
  have hmcols : a.columns (restrictMaterial5 m) = C0 := by
    simp only [a,opening_columns27,arithmeticColumns23,restrictMaterial5,restrictMaterial4,
      restrictMaterial21,restrictReady,restrict_ready27,restrictSemantic21,m]
    rfl
  have hq : qVector24 a m s.publicInput H q.circ.state = fun j => ext.symm
      (batchedLift c.order c.embedding c.gamma C0 j) := by
    unfold qVector24
    rw [hmcols,← hg]
    rfl
  have hq1 : q1Vector24 a m s.publicInput H q.circ.state w = fun j => ext.symm
      (ProtocolRecords.fold c.alpha0 (batchedLift c.order c.embedding c.gamma C0) j) := by
    unfold q1Vector24
    rw [hq,← ha0]
    exact fold_encoded23 pivot g base layout words tower rep ext pre index variant g.node
      allocateWeights allocateEvaluation (batchedLift c.order c.embedding c.gamma C0) q.received.alpha0 false
  have evaluated : a.evaluate (fun j => ext.symm
      (ProtocolRecords.fold c.alpha0 (batchedLift c.order c.embedding c.gamma C0) j)) = some word := by
    rw [← hq1]
    exact he
  have hn := opening_normal24 a m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word hw he
  rw [← hop] at hn
  have hhelper := stage_helper27 pivot g base words rep layout tower pre index variant H s d pub q
    terminalShape addLaw helper padding
  have hencoder := stage_encoder27 pivot g base words rep layout tower pre index variant H s d pub q domain encoder
  have qs := stage_queries27 H s d pub q variantTwo
  have joined := bytes_d_instance27 pivot g base words rep ext layout tower pre index variant
    allocateWeights allocateEvaluation (body27 H s d).2 q.op q.ready q.sem.helper
    (rep q.sem.lambda) (rep q.sem.chi) domain c s.publicInput H (nonceId d.coins.1) ctx seed
    rfl rfl geometry typed chart baseLimb (fun i => qs.2.2 i)
    (fun i _ => hencoder i) hhelper word evaluated
  have hjoined := joined
  have history1 : ∀ i, leafData8 (body27 H s d).2.priorResult.priorCall.privateRun.events .C1 (c.queries i) =
      leafData8 (bodyEvents3 s.publicInput H (input (nonceId d.coins.1) q.ready) 18) .C1 (c.queries i) :=
    fun i => (stage_original27 H s d pub q (c.queries i) (c.queries i/4)).1
  have history2 := fun i : Fin 22 => (stage_original27 H s d pub q (c.queries i) (c.queries i/4)).2.1
  simp only [enc,restrictReady,restrict_ready27] at history2
  have noFolded := fun i : Fin 22 => (stage_original27 H s d pub q (c.queries i) (c.queries i/4)).2.2
  have all := joined history1 history2 noFolded hn.2.2.2.1
  have hpub : pub = assemble8 (body27 H s d).2 q.op (List.ofFn c.queries) :=
    q.publication.trans (congrArg (fun qs => assemble8 (body27 H s d).2 q.op qs) qs.2.1.symm)
  dsimp only
  intro i
  exact ⟨(congrArg (fun p => openingPayload23 p i 0) hpub).trans (all i).1,
    (congrArg (fun p => openingPayload23 p i 1) hpub).trans (all i).2.1,
    (congrArg (fun p => openingPayload23 p i 2) hpub).trans (all i).2.2⟩

end ActualOpenings

section FullRecord
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

theorem source_typed27 (T : Columns F 10) (hT : T ∈ typedColumns base)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :
    sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T p.1 p.2 ∈ typedColumns base := by
  unfold sourceColumns
  apply (typedColumns base).add_mem
  · exact aColumns_typed base _ (balance_typed pivot base _ _ (ConcreteSources.aTyped_concrete base 10 p.1))
  · exact bColumns_typed base _ (balance_typed pivot base _ _ ((typedColumns base).add_mem hT
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) p.2)))

/-- All RecordBytes24 fields on the ACTUAL reached stage. Callback identities
are definitional at instance23; none assumes a desired byte/record equation. -/
theorem stage_record27 (H : Hash) (s : CallInputs7 (ArithmeticColumns23 F) (Columns F 10))
    (d : AttemptData) (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (a4 : s.arith4 = liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard))
    (a5 : s.arith5 = liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant
      g.node allocateWeights allocateEvaluation))
    (encoder : d.encoder = encoderC123 pivot g base layout words tower rep pre index variant domain)
    (enc : s.encodeC2 = fun r => encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r))
    (mask : s.maskSum = fun r hs => maskSum23 pivot g base layout words tower rep pre index variant (restrictReady21 r) hs)
    (helper : s.helper = helper23 pivot g layout rep pre index variant)
    (padding : s.padding = padding23 pivot g base layout words tower rep (restrictReady21 q.ready))
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (variantTwo : d.variant = 2)
    (p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some p)
    (hT : instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received ∈ typedColumns base)
    (geometry : geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    Nonempty (RecordBytes24 pivot g rep ext pub
      (sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received) p.1 p.2)
      (challengeOf22 g rep ext queryPoint foldPoint q.received) terminal domain) := by
  have ab := stage_bytes_ab27 pivot g base words rep ext layout tower pre index variant terminal
    H s d pub q queryPoint foldPoint earlyGuard a4 mask p sampled w26
  obtain ⟨root,h27,h28,h29,h30,h31⟩ := stage_bytes_c27 pivot g base words rep ext layout tower pre index variant
    allocateWeights allocateEvaluation H s d pub q queryPoint foldPoint a5 variantTwo p sampled
  have hC := stage_columns27 pivot g base words rep ext layout tower pre index variant H s d pub q
    queryPoint foldPoint p sampled
  have typed := source_typed27 pivot g base _ hT p
  have typed0 := typed
  rw [← hC] at typed0
  have opened := stage_bytes_d27 pivot g base words rep ext layout tower pre index variant allocateWeights allocateEvaluation
    H s d pub q domain queryPoint foldPoint a5 encoder enc helper padding terminalShape addLaw variantTwo
    geometry typed0 chart baseLimb
  dsimp only at ab h27 h28 h29 h30 h31 opened
  rw [hC] at opened
  refine ⟨{
    h14 := ?_
    hrounds := ?_
    h25 := ?_
    h26 := ?_
    h27 := h27
    h28 := h28
    h29 := h29
    root := root
    h30 := h30
    h31 := h31
    c1 := fun i => (opened i).1
    c2 := fun i => (opened i).2.1
    folded := fun i => (opened i).2.2 }⟩
  · simpa only [fullOf23,fullRecord,honest,lateMap,challengeOf22,AddMonoidHom.prod_apply,LinearMap.toAddMonoidHom_coe] using ab.1
  · simpa only [fullOf23,fullRecord,honest,lateMap,challengeOf22,AddMonoidHom.prod_apply,LinearMap.toAddMonoidHom_coe] using ab.2.1
  · simpa only [fullOf23,fullRecord,honest,lateMap,challengeOf22,AddMonoidHom.prod_apply,LinearMap.toAddMonoidHom_coe] using ab.2.2.1
  · simpa only [fullOf23,fullRecord,honest,lateMap,challengeOf22,AddMonoidHom.prod_apply,LinearMap.toAddMonoidHom_coe] using ab.2.2.2

/-- Native received-coordinate law. The actual prelude supplies the source
pair, and the actual stages supply every byte field; no nativeRecords or
sourceReceipt hypothesis is used. Global split coordinates are not identified
by this theorem. -/
theorem native_records27 (H : Hash) (s : CallInputs7 (ArithmeticColumns23 F) (Columns F 10))
    (d : AttemptData) (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (a4 : s.arith4 = liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard))
    (a5 : s.arith5 = liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant
      g.node allocateWeights allocateEvaluation))
    (encoder : d.encoder = encoderC123 pivot g base layout words tower rep pre index variant domain)
    (enc : s.encodeC2 = fun r => encodeC223 pivot g base layout words tower rep pre index variant domain (restrictReady21 r))
    (mask : s.maskSum = fun r hs => maskSum23 pivot g base layout words tower rep pre index variant (restrictReady21 r) hs)
    (helper : s.helper = helper23 pivot g layout rep pre index variant)
    (padding : s.padding = padding23 pivot g base layout words tower rep (restrictReady21 q.ready))
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (variantTwo : d.variant = 2)
    (nMask nD : Nat) (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
    (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64)
    (hT : instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received ∈ typedColumns base)
    (geometry : geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    ∃ (sec : Secrets) (a : ConcreteSources.A base 10) (b : BIndependent pivot g base (TraceModelP.elig pivot g)),
      getSecrets d.coins d.available = .ok sec ∧
      let ctx := preludeContext26 H ⟨s.publicInput,d.variant⟩ sec
      let ms := ComposeArithmetic17P.maskSeedOf17 H ctx sec
      let ds := ComposeArithmetic17P.dSeedOf17 H ctx sec
      jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower ms ds nMask nD
        (streamTape25 H false ms nMask,streamTape25 H true ds nD) = some (a,b) ∧
      readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some (a,b) ∧
      let y := valueT pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (challengeOf22 g rep ext queryPoint foldPoint q.received)
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received) hT (a,b)
      decodeRecords23 g base words rep ext pub = (y.1.val,y.2) := by
  have ha : (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted q.ready := q.accepted
  obtain ⟨sec,p,hsec,hjoint,hready⟩ := prelude_joint26 pivot g base layout words tower
    H d s.publicInput q.ready ha nMask nD hm hd bm bd
  obtain ⟨hbytes⟩ := stage_record27 pivot g base words rep ext layout tower pre index variant terminal
    allocateWeights allocateEvaluation H s d pub q domain queryPoint foldPoint earlyGuard
    a4 a5 encoder enc mask helper padding terminalShape w26 addLaw variantTwo p hready hT geometry chart baseLimb
  let ctx := preludeContext26 H ⟨s.publicInput,d.variant⟩ sec
  let ms := ComposeArithmetic17P.maskSeedOf17 H ctx sec
  let ds := ComposeArithmetic17P.dSeedOf17 H ctx sec
  obtain ⟨a,b,hj,hv⟩ := records_value_received24 pivot g base words rep ext layout tower pre index variant terminal
    queryPoint foldPoint ms ds nMask nD (streamTape25 H false ms nMask,streamTape25 H true ds nD)
    q.received p hjoint pub domain hT geometry chart baseLimb hbytes
  have hp : p = (a,b) := Option.some.inj (hjoint.symm.trans hj)
  rw [hp] at hready
  exact ⟨sec,a,b,hsec,hj,hready,hv⟩

end FullRecord

/-- Selection of the per-ready padding is attached to the actual accepted
prelude, including the salt restriction that the 21 interface erases. -/
theorem attempt_padding27 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat)
    (store : Store) (ready : Ready)
    (accepted : (preludeRun26 H (attemptInput27 H s k store)
      (attemptData7 (backbone21 s).data k store)).2.outcome = .Accepted ready) :
    (attemptInput27 H s k store).padding = s.padding (restrictReady21 ready) := by
  have ha : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome =
      .Accepted ready := accepted
  simp only [attemptInput27,paddingAt14m,selectPadding14m,backbone_public27,ha,padding21,restrictReady,restrict_ready27]

/-- Seed coordinates do not affect the numeric received-pair decoder, once
both fixed stream budgets meet the sampler's public bounds. This removes seed
names from sampler bookkeeping only; it is not a chronological tape split. -/
theorem joint_seed_independent27 (maskSeed dSeed maskSeed' dSeed' : State) (nMask nD : Nat)
    (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD) (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) :
    jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower maskSeed dSeed nMask nD =
    jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower maskSeed' dSeed' nMask nD := by
  unfold jointOf23
  rw [receivedPair_eq18 maskSeed dSeed nMask nD hm hd bm bd,
    receivedPair_eq18 maskSeed' dSeed' nMask nD hm hd bm bd]

section NativeInstance
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

/-- The native received-coordinate law with every callback identity removed
at instance23. Stage data are constructed from every actual publishing attempt
by stages27; no all-run success assumption occurs. -/
theorem native_instance27 (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool) (H : Hash)
    (s21 : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (k : Nat) (store : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s21 k store) (attemptData7 (backbone21 s21).data k store) pub)
    (installed : s21 = instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (nMask nD : Nat) (hm : 21375*16 ≤ 8*nMask) (hd : 4096*16 ≤ 8*nD)
    (bm : nMask ≤ 2^64) (bd : nD ≤ 2^64)
    (hT : instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received ∈ typedColumns base)
    (geometry : geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    let s := attemptInput27 H s21 k store
    let d := attemptData7 (backbone21 s21).data k store

    ∃ (sec : Secrets) (a : ConcreteSources.A base 10) (b : BIndependent pivot g base (TraceModelP.elig pivot g)),
      getSecrets d.coins d.available = .ok sec ∧
      let ctx := preludeContext26 H ⟨s.publicInput,d.variant⟩ sec
      let ms := ComposeArithmetic17P.maskSeedOf17 H ctx sec
      let ds := ComposeArithmetic17P.dSeedOf17 H ctx sec
      jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower ms ds nMask nD
        (streamTape25 H false ms nMask,streamTape25 H true ds nD) = some (a,b) ∧
      readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some (a,b) ∧
      let y := valueT pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (challengeOf22 g rep ext queryPoint foldPoint q.received)
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received) hT (a,b)
      decodeRecords23 g base words rep ext pub = (y.1.val,y.2) := by
  subst s21
  dsimp only
  let s21 := instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
    domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
  have hp := attempt_padding27 H s21 k store q.ready q.accepted
  exact native_records27 pivot g base words rep ext layout tower pre index variant terminal allocateWeights allocateEvaluation
    H (attemptInput27 H s21 k store) (attemptData7 (backbone21 s21).data k store) pub q
    domain queryPoint foldPoint earlyGuard rfl rfl rfl rfl rfl rfl hp terminalShape w26 addLaw rfl
    nMask nD hm hd bm bd hT geometry chart baseLimb

end NativeInstance

/-- Every native publishing receipt supplies the stage data consumed by
native_instance27, from the receipt's actual starting store. -/
theorem call_stages27 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts)
    (published : r.result.outcome = .published pub) :
    ∃ usedStore, eval H (attemptCode21 s r.index usedStore) = (r.reads,r.result) ∧
      Nonempty (Stage27 H (attemptInput27 H s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub) := by
  obtain ⟨usedStore,actual⟩ := honest_receipt24 H s store r member
  have hp : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .published pub := by
    rw [actual]
    exact published
  exact ⟨usedStore,actual,stages27 H s r.index usedStore pub hp⟩

/-- Off Alias, the actual fresh publishing receipt has a matching native
execution and the SAME complete reached stage data. This does not select any
ProductSplit coordinates or assume a records_value field. -/
theorem fresh_stages27 {A C D : Type} [Fintype A] (S : Finset A) (encode : Bytes → A)
    (s : CallInputs21 C D) (store : Store) (N : Nat) (capacity : N_call ≤ N)
    (tape : Fin N → State) (sigma : ↥S → State) (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (safe : (ComposeP.tapeEval S encode (fun _ => .renew) id (CallResult21.mk store .exhausted []) N
      (honestCallGuarded21 s store) (fun _ => none) tape sigma).aliased = false)
    (member : r ∈ (ComposeP.tapeEval S encode (fun _ => .renew) id (CallResult21.mk store .exhausted []) N
      (honestCallGuarded21 s store) (fun _ => none) tape sigma).output.attempts)
    (published : r.result.outcome = .published pub) :
    ∃ H usedStore,
      (eval H (honestCallGuarded21 s store)).2 =
        (ComposeP.tapeEval S encode (fun _ => .renew) id (CallResult21.mk store .exhausted []) N
          (honestCallGuarded21 s store) (fun _ => none) tape sigma).output ∧
      eval H (attemptCode21 s r.index usedStore) = (r.reads,r.result) ∧
      Nonempty (Stage27 H (attemptInput27 H s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub) := by
  obtain ⟨H,he⟩ := fresh_call_receipts25 S encode s store N capacity tape sigma safe
  have hm : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts := by
    rw [he]
    exact member
  obtain ⟨usedStore,actual,stages⟩ := call_stages27 H s store r pub hm published
  exact ⟨H,usedStore,he,actual,stages⟩

/-- A finite carrier for every challenge coordinate actually consumed by
challengeOf22. The fixed arrays retain all used early and later values. This
is a decoded-public carrier, not a ProductSplit or a uniform sampling claim. -/
structure ReceivedPublic27 where
  lambda : Q4
  chi : Q4
  later : Fin 13 → Q4
  alpha : Fin 10 → Q4
  z0 : Circle4
  z1 : Circle4
  gamma : E5
  kappa : E5
  alpha0 : E5
  alpha1 : E5
  queries : Fin 22 → Fin (2^18)
  rho : Q4

instance received_public_finite27 : Finite ReceivedPublic27 := by
  apply Finite.of_injective (fun c : ReceivedPublic27 =>
    (c.lambda,c.chi,c.later,c.alpha,c.z0,c.z1,c.gamma,c.kappa,c.alpha0,c.alpha1,c.queries,c.rho))
  intro c d he
  cases c
  cases d
  simpa only [ReceivedPublic27.mk.injEq,Prod.mk.injEq] using he

noncomputable instance received_public_fintype27 : Fintype ReceivedPublic27 := Fintype.ofFinite _

def unpack_public27 (c : ReceivedPublic27) : PublicChallenges7 :=
  ⟨c.lambda,c.chi,List.ofFn c.later,List.ofFn c.alpha,c.z0,c.z1,c.gamma,c.kappa,c.alpha0,c.alpha1,
    List.ofFn (fun i => (c.queries i).val),c.rho⟩

def pack_public27 (c : PublicChallenges7)
    (bounds : ∀ i : Fin 22, c.queries.getD i.val 0 < 2^18) : ReceivedPublic27 :=
  ⟨c.lambda,c.chi,(fun i => c.later.getD i.val Semantic.zero),(fun i => c.alpha.getD i.val Semantic.zero),
    c.z0,c.z1,c.gamma,c.kappa,c.alpha0,c.alpha1,(fun i => ⟨c.queries.getD i.val 0,bounds i⟩),c.rho⟩

/-- Bounded query coordinates and truncation of unused list suffixes preserve
exactly the actual issued Public and hence every valueT operand. -/
theorem public_coordinates27 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (c : PublicChallenges7) (bounds : ∀ i : Fin 22, c.queries.getD i.val 0 < 2^18) :
    challengeOf22 g rep ext queryPoint foldPoint (unpack_public27 (pack_public27 c bounds)) =
      challengeOf22 g rep ext queryPoint foldPoint c := by
  simp (disch := omega) only [challengeOf22,unpack_public27,pack_public27,semanticChallenges22,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left,Option.getD_some]

/-- A publishing attempt inhabits that finite public carrier with its actual
received challenge value. No independent query-position assumption occurs. -/
theorem stage_public_coordinates27 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) (variantTwo : d.variant = 2)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) :
    ∃ c : ReceivedPublic27,
      challengeOf22 g rep ext queryPoint foldPoint (unpack_public27 c) =
        challengeOf22 g rep ext queryPoint foldPoint q.received := by
  have bounds := (stage_queries27 H s d pub q variantTwo).2.2
  exact ⟨pack_public27 q.received bounds,public_coordinates27 g rep ext queryPoint foldPoint q.received bounds⟩

/-- The retained hT premise follows from the compiled pre-helper trace's
base typing; no sampled source or late challenge enters that condition. -/
theorem instance_witness_typed27 (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (c : PublicChallenges7)
    (hpre : pre ∈ typedColumns base) :
    instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint c ∈ typedColumns base := by
  change witnessAt23 pivot g pre index variant (rep c.lambda) (rep c.chi) ∈ typedColumns base
  exact witness_typed23 pivot g base pre index variant hpre (rep c.lambda) (rep c.chi)

/- Remaining boundary, per proof.
The complete RecordBytes24 construction is stage_record27. native_records27
uses the same prelude's joint source, and native_instance27 discharges every
callback/encoder/selected-padding identity at instance23. call_stages27 and
fresh_stages27 attach their stage data to native and off-Alias fresh receipts.
The law is at actual received coordinates, not at an arbitrary split sigma.
ReceivedPublic27 is finite and public_coordinates27 preserves the exact Public
consumed by valueT, including all 22 actual query coordinates. This constructs
a public carrier only. No bijection from the entire fresh tape to eight joint
attempt tapes, or equality with the consumer's cOf/issued/extension coordinates,
is asserted. joint_seed_independent27 removes only the seed names in the fixed
source sampler; it cannot supply such a bijection or independence.
Consequently the exact nativeRecords premise of records_value_field26 remains
open, and neither split_alignment27 nor records_value_instance27 is declared.

Public premises: TerminalShape, selected w26=0, geoBase and the public query
fibre chart; inherited physical/layout/OwnDictionary/count/zero-row source
attachments retain their earlier status. Arbitrary supplied public data can
fail them. The inherited joint public fixture is not a full native run.
Representation premises: CanonicalWords18/TowerBasis, rep/ext, native addition
representation and baseLimb. Arbitrary bijections can fail these laws. Native
operation/encoding, witness-to-pre, adjusted trace/free cells, physical row/
position/padding order, eligibility/dependent row and helper transcription
attachments to emitted code are still owed as before.
Per-run premises: publication/receipt membership and reached stage successes;
stages27/call_stages27/fresh_stages27 derive them on publishing runs, never on
all inputs. Source budgets/counter bounds are explicit public resource bounds.
The hT premise follows from typed pre by instance_witness_typed27. Exhaustion,
helper poles, refusals and terminal errors remain possible and distinct.
Factor/carrier/leakage/Alias mass, publication coverage and numerical security
obligations remain open. No source counterexample or complete native consumer
instance is asserted by this file. The target is not yet established.
-/

end PTOP.ComposeArithmetic27P


#print axioms PTOP.ComposeArithmetic27P.backbone_public27
#print axioms PTOP.ComposeArithmetic27P.backbone_history27
#print axioms PTOP.ComposeArithmetic27P.backbone_helper27
#print axioms PTOP.ComposeArithmetic27P.attemptInput27
#print axioms PTOP.ComposeArithmetic27P.body27
#print axioms PTOP.ComposeArithmetic27P.Stage27.mk
#print axioms PTOP.ComposeArithmetic27P.stages27
#print axioms PTOP.ComposeArithmetic27P.stage_sumcheck27
#print axioms PTOP.ComposeArithmetic27P.stage_opening27
#print axioms PTOP.ComposeArithmetic27P.stage_received27
#print axioms PTOP.ComposeArithmetic27P.opening_allocations27
#print axioms PTOP.ComposeArithmetic27P.opening_challenges27
#print axioms PTOP.ComposeArithmetic27P.circle_labels27
#print axioms PTOP.ComposeArithmetic27P.stage_earlier27
#print axioms PTOP.ComposeArithmetic27P.bytes_ab27
#print axioms PTOP.ComposeArithmetic27P.bytes_c27
#print axioms PTOP.ComposeArithmetic27P.bytes_c_instance27
#print axioms PTOP.ComposeArithmetic27P.bytes_d27
#print axioms PTOP.ComposeArithmetic27P.bytes_d_instance27
#print axioms PTOP.ComposeArithmetic27P.restrict_ready27
#print axioms PTOP.ComposeArithmetic27P.material_restrict27
#print axioms PTOP.ComposeArithmetic27P.arith_columns27
#print axioms PTOP.ComposeArithmetic27P.h14_27
#print axioms PTOP.ComposeArithmetic27P.stage_bytes_ab27
#print axioms PTOP.ComposeArithmetic27P.stage_columns27
#print axioms PTOP.ComposeArithmetic27P.opening_columns27
#print axioms PTOP.ComposeArithmetic27P.stage_bytes_c27
#print axioms PTOP.ComposeArithmetic27P.strip27
#print axioms PTOP.ComposeArithmetic27P.strip_append27
#print axioms PTOP.ComposeArithmetic27P.strip_reads27
#print axioms PTOP.ComposeArithmetic27P.strip_structured27
#print axioms PTOP.ComposeArithmetic27P.leaf_append27
#print axioms PTOP.ComposeArithmetic27P.leaf_relocate27
#print axioms PTOP.ComposeArithmetic27P.leaf_projected27
#print axioms PTOP.ComposeArithmetic27P.leaf_step27
#print axioms PTOP.ComposeArithmetic27P.leaf_rows27
#print axioms PTOP.ComposeArithmetic27P.leaf_run27
#print axioms PTOP.ComposeArithmetic27P.semantic_history27
#print axioms PTOP.ComposeArithmetic27P.call_leaf27
#print axioms PTOP.ComposeArithmetic27P.tree_leaf27
#print axioms PTOP.ComposeArithmetic27P.eval_bind_output27
#print axioms PTOP.ComposeArithmetic27P.record_output27
#print axioms PTOP.ComposeArithmetic27P.bind_call_leaf27
#print axioms PTOP.ComposeArithmetic27P.prefix_leaf27
#print axioms PTOP.ComposeArithmetic27P.prior_leaf27
#print axioms PTOP.ComposeArithmetic27P.stage_history27
#print axioms PTOP.ComposeArithmetic27P.or_right_none27
#print axioms PTOP.ComposeArithmetic27P.or_left_none27
#print axioms PTOP.ComposeArithmetic27P.stage_original27
#print axioms PTOP.ComposeArithmetic27P.c1_words27
#print axioms PTOP.ComposeArithmetic27P.stage_encoder27
#print axioms PTOP.ComposeArithmetic27P.zip_ofFn27
#print axioms PTOP.ComposeArithmetic27P.helper_column27
#print axioms PTOP.ComposeArithmetic27P.padded_helper27
#print axioms PTOP.ComposeArithmetic27P.semantic_helper_data27
#print axioms PTOP.ComposeArithmetic27P.stage_helper27
#print axioms PTOP.ComposeArithmetic27P.stage_queries27
#print axioms PTOP.ComposeArithmetic27P.stage_bytes_d27
#print axioms PTOP.ComposeArithmetic27P.source_typed27
#print axioms PTOP.ComposeArithmetic27P.stage_record27
#print axioms PTOP.ComposeArithmetic27P.native_records27
#print axioms PTOP.ComposeArithmetic27P.attempt_padding27
#print axioms PTOP.ComposeArithmetic27P.joint_seed_independent27
#print axioms PTOP.ComposeArithmetic27P.native_instance27
#print axioms PTOP.ComposeArithmetic27P.call_stages27
#print axioms PTOP.ComposeArithmetic27P.fresh_stages27
#print axioms PTOP.ComposeArithmetic27P.ReceivedPublic27.mk
#print axioms PTOP.ComposeArithmetic27P.unpack_public27
#print axioms PTOP.ComposeArithmetic27P.pack_public27
#print axioms PTOP.ComposeArithmetic27P.public_coordinates27
#print axioms PTOP.ComposeArithmetic27P.stage_public_coordinates27

#print axioms PTOP.ComposeArithmetic27P.received_public_finite27
#print axioms PTOP.ComposeArithmetic27P.received_public_fintype27

#print axioms PTOP.ComposeArithmetic27P.instance_witness_typed27
