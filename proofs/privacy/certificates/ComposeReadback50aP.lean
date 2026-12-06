import ComposeReadback49cP
/- Pass 36 pivot port of lean/ComposeReadback50a.lean (sha256 edbb9b597516c418): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-fourth pass (ComposeReadback50aP).  NEW file; imports ComposeReadback49cP only; no existing file edited.
(1) records_stage50 pivot: the explicit list equality for pub.records at a Stage27 (labels 14..31, payloads in decoded-record form).
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReadback50P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv

section Shape50

/-- A record list with pairwise distinct labels is the table of its own first-match lookups. -/
theorem records_shape50 : ∀ (ls : List PublishedRecord8) (L : List Nat),
    ls.map PublishedRecord8.row = L → L.Nodup →
    ls = L.map (fun r => PublishedRecord8.mk r
      (((ls.find? (fun z => z.row == r)).map PublishedRecord8.payload).getD [])) := by
  intro ls
  induction ls with
  | nil => intro L h _; simp only [List.map_nil] at h; subst h; rfl
  | cons z ls ih =>
    intro L h hnd
    simp only [List.map_cons] at h
    subst h
    rw [List.nodup_cons] at hnd
    obtain ⟨hz, hnd'⟩ := hnd
    have ih' := ih _ rfl hnd'
    simp only [List.map_cons, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
    refine congrArg₂ List.cons ?_ ?_
    · cases z; rfl
    · refine ih'.trans (List.map_congr_left (fun r hr => ?_))
      have hne : (z.row == r) = false := by
        rw [beq_eq_false_iff_ne]; intro e; exact hz (by rw [e]; exact hr)
      simp only [List.find?_cons, hne]

def L50 : List Nat :=
  [14] ++ List.ofFn (fun i : Fin 10 => 15+i.val) ++ [25,26,27,28,29,30,31]

theorem L50_nodup : L50.Nodup := by
  unfold L50
  simp [List.ofFn_succ]

theorem records_labels50 (o : Result6) (op : OpeningResult6) (qs : List Nat) (sc : SumResult4) (circ : CircleResult4)
    (b27 b28 b29 b30 : Block5) (qr : QueryReceipt5) (p14 : Bytes)
    (hsc : o.priorResult.sumcheck = some sc) (hcirc : o.priorResult.circle = some circ)
    (h14 : o.priorResult.priorCall.privateRun.events.filterMap row14Event26 = [⟨14,p14⟩])
    (first : op.first = [b27,b28,b29]) (second : op.second = some b30) (query : op.queries = some qr)
    (labels : sc.rows.map Row4.row = List.ofFn (fun i : Fin 10 => 15+i.val))
    (clabels : circ.rows.map Row4.row = List.ofFn (fun i : Fin 2 => 25+i.val))
    (r27 : b27.row = 27) (r28 : b28.row = 28) (r29 : b29.row = 29) (r30 : b30.row = 30) :
    (assemble8 o op qs).records.map PublishedRecord8.row = L50 := by
  have e : (assemble8 o op qs).records =
      (o.priorResult.priorCall.privateRun.events.filterMap row14Event26) ++
      (o.priorResult.rows.map (fun z => PublishedRecord8.mk z.row z.payload)) ++
      (op.first.map (fun z => PublishedRecord8.mk z.row z.payload) ++
       op.second.toList.map (fun z => PublishedRecord8.mk z.row z.payload) ++
       op.queries.toList.map (fun z => PublishedRecord8.mk 31 z.payload)) := rfl
  rw [e, h14]
  simp only [Result4.rows, hsc, hcirc, Option.map_some, Option.getD_some, first, second, query,
    List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, Option.toList_some,
    r27, r28, r29, r30]
  unfold L50
  rw [labels, clabels]
  simp [List.ofFn_succ]

end Shape50

#print axioms records_shape50
#print axioms L50_nodup
#print axioms records_labels50

section Ops50

/-- The opening material of a stage. -/
def mat50 {C D : Type} (s : CallInputs7 C D) (d : AttemptData) (ready : Ready) (sem : Semantic.Success)
    (sc : SumResult4) (circ : CircleResult4) : Material5 :=
  restrictMaterial5 ⟨restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩,sc.cursor.alpha,circ.z0,circ.z1⟩

theorem stage_ops50 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) (variantTwo : d.variant = 2) :
    ∃ (ctx : Context) (seed : State) (w : Vector5 1024) (word : Vector5 (2^18)),
      q.op = (eval H (openingCode s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput 2
        q.circ.state (nonceId d.coins.1) ctx seed)).2 ∧
      s.arith5.weights (restrictMaterial5 (mat50 s d q.ready q.sem q.sc q.circ))
        (ordinarySample5 (kBlock24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state).squeezed) = some w ∧
      s.arith5.evaluate (q1Vector24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state w) = some word ∧
      q.op.first = [gBlock24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state,
        kBlock24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state,
        a0Block24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state w] ∧
      q.op.second = some (a1Block24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state
        (nonceId d.coins.1) ctx seed w word) ∧
      q.op.queries = some (queryReceipt24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state
        (nonceId d.coins.1) ctx seed w word) ∧
      q.op.tree = foldedEvents6 s.publicInput H
        (foldedInput24 s.arith5 H (nonceId d.coins.1) ctx seed word) 18 := by
  obtain ⟨ctx,seed,hop⟩ := stage_opening27 H s d pub q
  change q.op = (eval H (openingCode s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput d.variant
    q.circ.state (nonceId d.coins.1) ctx seed)).2 at hop
  have hop := hop.trans (congrArg (fun v => (eval H (openingCode s.arith5 (mat50 s d q.ready q.sem q.sc q.circ)
    s.publicInput v q.circ.state (nonceId d.coins.1) ctx seed)).2) variantTwo)
  have hclosed := hop
  rw [openingCode_eval] at hclosed
  dsimp only at hclosed
  have success := (congrArg OpeningResult6.cut hclosed).symm.trans q.op_cut
  obtain ⟨w,word,hw,he⟩ := opening_allocations27 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H
    q.circ.state (nonceId d.coins.1) ctx seed success
  have hn := opening_normal24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state
    (nonceId d.coins.1) ctx seed w word hw he
  rw [← hop] at hn
  exact ⟨ctx,seed,w,word,hop,hw,he,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1⟩

end Ops50

#print axioms stage_ops50

section Labels50

theorem stage_labels50 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) (variantTwo : d.variant = 2) :
    pub.records.map PublishedRecord8.row = L50 := by
  obtain ⟨ctx,seed,w,word,hop,hw,he,hfirst,hsecond,hquery,htree⟩ := stage_ops50 H s d pub q variantTwo
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H s d q.ready q.sem q.sc q.circ q.accepted q.semantic q.body_cut
    q.sumcheck q.circle
  have labels := sumcheck_labels23 _ _ _ _ _ _ _ _ _ path cut
  simp only [Nat.add_zero] at labels
  have clabels := circle_labels27 s.arith4 (s.arith4.columns (restrictMaterial4 (restrictMaterial4
    ⟨s.publicInput,d.variant,d.witness,q.ready,q.sem⟩))) s.publicInput H q.sc.cursor
  rw [← hcirc] at clabels
  have hp := six_row14_bytes26 H s d q.ready q.sem q.accepted q.semantic
  rw [q.publication]
  exact records_labels50 (body27 H s d).2 q.op q.received.queries q.sc q.circ _ _ _ _ _ _
    q.sumcheck q.circle hp hfirst hsecond hquery labels clabels rfl rfl rfl rfl

end Labels50

#print axioms stage_labels50

section Payload50
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)

theorem enc_dec_Q50 (n : Nat) (P : Bytes) (hP : ∃ v : Values4 n, (encodeQ23 v).val = P) (f : Values4 n)
    (hf : ∀ k, f k = decodeQ23 n P k) : (encodeQ23 f).val = P := by
  have : f = decodeQ23 n P := funext hf
  rw [this]; exact canonQ49 n P hP

theorem enc_dec_E50 (n : Nat) (P : Bytes) (hP : ∃ v : Vector5 n, (encodeE23 v).val = P) (f : Vector5 n)
    (hf : ∀ k, f k = decodeE23 n P k) : (encodeE23 f).val = P := by
  have : f = decodeE23 n P := funext hf
  rw [this]; exact canonE49 n P hP

theorem wireValues_valuesWire50 {X : Type} (p : Fin 28 → X) : wireValues23 (valuesWire23 p) = p := by
  funext k
  by_cases h0 : k.val = 0
  · have hk : k = 0 := Fin.ext h0
    subst hk
    simp [wireValues23, valuesWire23]
  · by_cases h1 : k.val = 1
    · have hk : k = 1 := Fin.ext (by simpa using h1)
      subst hk
      simp [wireValues23, valuesWire23]
    · simp only [wireValues23, valuesWire23, h0, h1, if_false]
      congr 1; apply Fin.ext; simp only []; omega

theorem flatten_decoded50 (pub : Publication) :
    flattenClaims23 (decodedFull23 g base words rep ext pub).1.2.2 =
      fun k => rep (decodeQ23 116 (recordPayload23 pub 25) k) := by
  funext k
  unfold flattenClaims23
  by_cases h : k.val < 87
  · rw [dif_pos h]
    change rep (decodeQ23 116 (recordPayload23 pub 25) ⟨29*(k.val/29)+k.val%29,by omega⟩) = _
    congr 3; omega
  · rw [dif_neg h]
    change rep (decodeQ23 116 (recordPayload23 pub 25) ⟨87+(k.val-87),by omega⟩) = _
    congr 3; omega

/-- The C1 leaf bytes as a function of the decoded original values (limb = first coordinate of the representation). -/
def c1fromOrig50 (O : Originals F 22) (i : Fin 22) : Bytes :=
  (List.finRange 4).flatMap (fun s =>
    (List.finRange 26).flatMap (fun l => le ((rep.symm (O i s ⟨l.val,by omega⟩)) 0).val 4) ++
    rawQ23 (rep.symm (O i s 28)))

def c2fromOrig50 (O : Originals F 22) (i : Fin 22) : Bytes :=
  (List.finRange 4).flatMap (fun s => rawQ23 (rep.symm (O i s 26)) ++ rawQ23 (rep.symm (O i s 27)))

theorem c1_orig50 (C : Columns F 10) (domain : Nat → F × F)
    (c : Public F E (SemanticChallenges22 F) 10 64 22) (i : Fin 22)
    (hpoint : ∀ (s : Fin 4) (l : Fin 29),
      circleL (domain (4*c.queries i+s.val)).1 (domain (4*c.queries i+s.val)).2 (coefficient g.order (C l)) =
        originals c.order c.cx c.cy C i s l) :
    c1Bytes24 g rep C domain (c.queries i) = c1fromOrig50 rep (originals c.order c.cx c.cy C) i := by
  unfold c1Bytes24 c1fromOrig50
  simp only [hpoint]

theorem c2_orig50 (C : Columns F 10) (domain : Nat → F × F)
    (c : Public F E (SemanticChallenges22 F) 10 64 22) (i : Fin 22)
    (hpoint : ∀ (s : Fin 4) (l : Fin 29),
      circleL (domain (4*c.queries i+s.val)).1 (domain (4*c.queries i+s.val)).2 (coefficient g.order (C l)) =
        originals c.order c.cx c.cy C i s l) :
    c2Bytes24 g rep C domain (c.queries i) = c2fromOrig50 rep (originals c.order c.cx c.cy C) i := by
  unfold c2Bytes24 c2fromOrig50
  simp only [hpoint]

end Payload50

#print axioms enc_dec_Q50
#print axioms wireValues_valuesWire50
#print axioms flatten_decoded50
#print axioms c1_orig50
#print axioms c2_orig50

section PayloadD50
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)

abbrev DF50 (pub : Publication) : Full F E 10 64 22 := decodedFull23 g base words rep ext pub

/-- RecordBytes24 in decoded-record form: every record and opening payload is the canonical encoding of the
decoded field group.  Premises: those of decoded_full24 pivot (geometry, typed columns, chart, baseLimb, sameOrder,
sameEmbedding) and the byte receipts; nothing else. -/
theorem payload_D50 (pub : Publication) (C : Columns F 10)
    (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F) (domain : Nat → F × F)
    (sameOrder : c.order = g.order) (sameEmbedding : c.embedding = g.embedding)
    (chart : ∀ i : Fin 22, ∀ s : Fin 4, domain (4*c.queries i+s.val) = fibrePoint24 (c.cx i) (c.cy i) s)
    (geometry : geoBase base c) (typed : C ∈ typedColumns base)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (rb : RecordBytes24 pivot g rep ext pub C c terminal domain) :
    recordPayload23 pub 14 = (encodeQ23 (fun _ : Fin 1 => rep.symm (DF50 g base words rep ext pub).1.1)).val ∧
    (∀ i : Fin 10, recordPayload23 pub (15+i.val) = (encodeQ23 (fun k => rep.symm
      (wireValues23 ((DF50 g base words rep ext pub).1.2.1 i) k))).val) ∧
    recordPayload23 pub 25 = (encodeQ23 (fun k => rep.symm
      (flattenClaims23 (DF50 g base words rep ext pub).1.2.2 k))).val ∧
    recordPayload23 pub 26 = (encodeQ23 (fun l => rep.symm ((DF50 g base words rep ext pub).2.1 0 l))).val ∧
    recordPayload23 pub 27 = (encodeE23 (fun l => ext.symm
      (g.embedding ((DF50 g base words rep ext pub).2.1 1 l)))).val ∧
    recordPayload23 pub 28 = (encodeE23 (fun _ : Fin 1 => ext.symm (DF50 g base words rep ext pub).2.2.1)).val ∧
    recordPayload23 pub 29 = (encodeE23 (fun k => ext.symm ((DF50 g base words rep ext pub).2.2.2.2.1 k))).val ∧
    (recordPayload23 pub 30).drop 32 = (encodeE23 (fun k => ext.symm
      ((DF50 g base words rep ext pub).2.2.2.2.2.1 k))).val ∧
    recordPayload23 pub 31 = (encodeE23 (fun k => ext.symm ((DF50 g base words rep ext pub).2.2.2.2.2.2.1 k))).val ∧
    (∀ i : Fin 22, openingPayload23 pub i 0 = c1fromOrig50 rep (DF50 g base words rep ext pub).2.2.2.1 i) ∧
    (∀ i : Fin 22, openingPayload23 pub i 1 = c2fromOrig50 rep (DF50 g base words rep ext pub).2.2.2.1 i) ∧
    (∀ i : Fin 22, openingPayload23 pub i 2 = (encodeE23 (fun s : Fin 4 => ext.symm
      ((DF50 g base words rep ext pub).2.2.2.2.2.2.2 i s))).val) := by
  have hd := decode_d24 g base words rep ext pub C c domain sameOrder chart geometry typed baseLimb rb.c1 rb.c2 rb.folded
  have hu (x : F) : unembed23 g (g.embedding x) = x := Function.leftInverse_invFun g.embedding.injective x
  have hpoint (i : Fin 22) (s : Fin 4) (l : Fin 29) :
      circleL (domain (4*c.queries i+s.val)).1 (domain (4*c.queries i+s.val)).2 (coefficient g.order (C l)) =
        originals c.order c.cx c.cy C i s l := by
    rw [chart i s,← sameOrder]
    exact circle_fibre24 _ _ _ _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · symm
    refine enc_dec_Q50 1 _ ⟨_, rb.h14.symm⟩ _ (fun k => ?_)
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    exact rep.symm_apply_apply _
  · intro i
    symm
    refine enc_dec_Q50 28 _ ⟨_, (rb.hrounds i).symm⟩ _ (fun k => ?_)
    show rep.symm (wireValues23 (valuesWire23 (fun k => rep (decodeQ23 28 (recordPayload23 pub (15+i.val)) k))) k) = _
    rw [wireValues_valuesWire50]
    exact rep.symm_apply_apply _
  · symm
    refine enc_dec_Q50 116 _ ⟨_, rb.h25.symm⟩ _ (fun k => ?_)
    rw [flatten_decoded50]
    exact rep.symm_apply_apply _
  · symm
    refine enc_dec_Q50 29 _ ⟨_, rb.h26.symm⟩ _ (fun l => ?_)
    change rep.symm (if (0 : Fin 2) = 0 then rep (decodeQ23 29 (recordPayload23 pub 26) l) else
      unembed23 g (ext (decodeE23 29 (recordPayload23 pub 27) l))) = _
    rw [if_pos rfl]
    exact rep.symm_apply_apply _
  · symm
    have hE : ∀ l, decodeE23 29 (recordPayload23 pub 27) l =
        ext.symm (g.embedding (endpoints c.order c.zx c.zy C 1 l)) := by
      intro l; rw [rb.h27, decode_encodeE23, sameEmbedding]
    refine enc_dec_E50 29 _ ⟨_, rb.h27.symm⟩ _ (fun l => ?_)
    change ext.symm (g.embedding (if (1 : Fin 2) = 0 then rep (decodeQ23 29 (recordPayload23 pub 26) l) else
      unembed23 g (ext (decodeE23 29 (recordPayload23 pub 27) l)))) = _
    rw [if_neg (by decide), hE l, ext.apply_symm_apply, hu]
  · symm
    refine enc_dec_E50 1 _ ⟨_, rb.h28.symm⟩ _ (fun k => ?_)
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    exact ext.symm_apply_apply _
  · symm
    refine enc_dec_E50 7 _ ⟨_, rb.h29.symm⟩ _ (fun k => ?_)
    exact ext.symm_apply_apply _
  · have hl : (bytes rb.root).length = 32 := by simp [bytes]
    have hd30 : (recordPayload23 pub 30).drop 32 = (encodeE23 (fun k => ext.symm
        (row30 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) c.alpha0 k))).val := by
      rw [rb.h30, List.drop_left' hl]
    symm
    exact enc_dec_E50 7 _ ⟨_, hd30.symm⟩ _ (fun k => ext.symm_apply_apply _)
  · symm
    refine enc_dec_E50 64 _ ⟨_, rb.h31.symm⟩ _ (fun k => ?_)
    exact ext.symm_apply_apply _
  · intro i
    rw [hd.1, rb.c1 i]
    exact c1_orig50 g rep C domain c i (hpoint i)
  · intro i
    rw [hd.1, rb.c2 i]
    exact c2_orig50 g rep C domain c i (hpoint i)
  · intro i
    rw [hd.2]
    exact rb.folded i

end PayloadD50

#print axioms payload_D50

section Records50
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)

/-- The published record list as an explicit function of the decoded field groups and the folded root. -/
def recordsOf50 (D : Full F E 10 64 22) (root : State) : List PublishedRecord8 :=
  [PublishedRecord8.mk 14 (encodeQ23 (fun _ : Fin 1 => rep.symm D.1.1)).val] ++
  List.ofFn (fun i : Fin 10 => PublishedRecord8.mk (15+i.val)
    (encodeQ23 (fun k => rep.symm (wireValues23 (D.1.2.1 i) k))).val) ++
  [PublishedRecord8.mk 25 (encodeQ23 (fun k => rep.symm (flattenClaims23 D.1.2.2 k))).val,
   PublishedRecord8.mk 26 (encodeQ23 (fun l => rep.symm (D.2.1 0 l))).val,
   PublishedRecord8.mk 27 (encodeE23 (fun l => ext.symm (g.embedding (D.2.1 1 l)))).val,
   PublishedRecord8.mk 28 (encodeE23 (fun _ : Fin 1 => ext.symm D.2.2.1)).val,
   PublishedRecord8.mk 29 (encodeE23 (fun k => ext.symm (D.2.2.2.2.1 k))).val,
   PublishedRecord8.mk 30 (bytes root ++ (encodeE23 (fun k => ext.symm (D.2.2.2.2.2.1 k))).val),
   PublishedRecord8.mk 31 (encodeE23 (fun k => ext.symm (D.2.2.2.2.2.2.1 k))).val]

theorem records_list50 (pub : Publication) (root : State)
    (hlab : pub.records.map PublishedRecord8.row = L50)
    (h14 : recordPayload23 pub 14 = (encodeQ23 (fun _ : Fin 1 => rep.symm (DF50 g base words rep ext pub).1.1)).val)
    (hr : ∀ i : Fin 10, recordPayload23 pub (15+i.val) = (encodeQ23 (fun k => rep.symm
      (wireValues23 ((DF50 g base words rep ext pub).1.2.1 i) k))).val)
    (h25 : recordPayload23 pub 25 = (encodeQ23 (fun k => rep.symm
      (flattenClaims23 (DF50 g base words rep ext pub).1.2.2 k))).val)
    (h26 : recordPayload23 pub 26 = (encodeQ23 (fun l => rep.symm ((DF50 g base words rep ext pub).2.1 0 l))).val)
    (h27 : recordPayload23 pub 27 = (encodeE23 (fun l => ext.symm
      (g.embedding ((DF50 g base words rep ext pub).2.1 1 l)))).val)
    (h28 : recordPayload23 pub 28 = (encodeE23 (fun _ : Fin 1 => ext.symm (DF50 g base words rep ext pub).2.2.1)).val)
    (h29 : recordPayload23 pub 29 = (encodeE23 (fun k => ext.symm ((DF50 g base words rep ext pub).2.2.2.2.1 k))).val)
    (h30 : recordPayload23 pub 30 = bytes root ++ (encodeE23 (fun k => ext.symm
      ((DF50 g base words rep ext pub).2.2.2.2.2.1 k))).val)
    (h31 : recordPayload23 pub 31 = (encodeE23 (fun k => ext.symm
      ((DF50 g base words rep ext pub).2.2.2.2.2.2.1 k))).val) :
    pub.records = recordsOf50 g rep ext (DF50 g base words rep ext pub) root := by
  have shape : pub.records = L50.map (fun r => PublishedRecord8.mk r (recordPayload23 pub r)) :=
    records_shape50 pub.records L50 hlab L50_nodup
  rw [shape]
  unfold L50 recordsOf50
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_ofFn, Function.comp_def,
    h14, hr, h25, h26, h27, h28, h29, h30, h31]

end Records50

section RecordsStage50
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

/-- (1) records_stage50.  At a reached publishing stage of the installed arithmetic, the published record list is the
explicit list recordsOf50 of the decoded field groups and the folded root, and the folded tree events of the opening
are foldedEvents6 of the same folded input.  Premises: exactly those of stage_record27 pivot (no new premise). -/
theorem records_stage50 (H : Hash) (s : CallInputs7 (ArithmeticColumns23 F) (Columns F 10))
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
    ∃ (ctx : Context) (seed : State) (word : Vector5 (2^18)),
      pub.records = recordsOf50 g rep ext (DF50 g base words rep ext pub)
        (foldedRoot6 s.publicInput H (foldedInput24 s.arith5 H (nonceId d.coins.1) ctx seed word) 18) ∧
      q.op.tree = foldedEvents6 s.publicInput H (foldedInput24 s.arith5 H (nonceId d.coins.1) ctx seed word) 18 := by
  obtain ⟨rb⟩ := stage_record27 pivot g base words rep ext layout tower pre index variant terminal allocateWeights
    allocateEvaluation H s d pub q domain queryPoint foldPoint earlyGuard a4 a5 encoder enc mask helper padding
    terminalShape w26 addLaw variantTwo p sampled hT geometry chart baseLimb
  have typed := source_typed27 pivot g base _ hT p
  have P := payload_D50 pivot g base words rep ext pub _ (challengeOf22 g rep ext queryPoint foldPoint q.received)
    terminal domain rfl rfl chart geometry typed baseLimb rb
  obtain ⟨ctx,seed,w,word,hop,hw,he,hfirst,hsecond,hquery,htree⟩ := stage_ops50 H s d pub q variantTwo
  have hlab := stage_labels50 H s d pub q variantTwo
  have late := assemble_late24 (body27 H s d).2 q.op q.received.queries _ _ _ _ _ hfirst hsecond hquery
    ⟨rfl,rfl,rfl,rfl⟩ (stage_earlier27 H s d pub q)
  have hp30 : recordPayload23 pub 30 = bytes (foldedRoot6 s.publicInput H
      (foldedInput24 s.arith5 H (nonceId d.coins.1) ctx seed word) 18) ++
      (s.arith5.encode (s.arith5.round (q1Vector24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H
        q.circ.state w) (w1Vector24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H
        q.circ.state w))).val := by
    exact (congrArg (fun p => recordPayload23 p 30) q.publication).trans late.2.2.2.1
  have hl : (bytes (foldedRoot6 s.publicInput H
      (foldedInput24 s.arith5 H (nonceId d.coins.1) ctx seed word) 18)).length = 32 := by simp [bytes]
  have hdrop : (recordPayload23 pub 30).drop 32 = (s.arith5.encode (s.arith5.round
      (q1Vector24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state w)
      (w1Vector24 s.arith5 (mat50 s d q.ready q.sem q.sc q.circ) s.publicInput H q.circ.state w))).val := by
    rw [hp30, List.drop_left' hl]
  have h30 : recordPayload23 pub 30 = bytes (foldedRoot6 s.publicInput H
      (foldedInput24 s.arith5 H (nonceId d.coins.1) ctx seed word) 18) ++ (encodeE23 (fun k => ext.symm
        ((DF50 g base words rep ext pub).2.2.2.2.2.1 k))).val := by
    rw [← P.2.2.2.2.2.2.2.1, hdrop]; exact hp30
  exact ⟨ctx,seed,word,records_list50 g base words rep ext pub _ hlab P.1 P.2.1 P.2.2.1 P.2.2.2.1
    P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2.1 h30 P.2.2.2.2.2.2.2.2.1,htree⟩

end RecordsStage50

#print axioms records_stage50

end PTOP.ComposeReadback50P
end
