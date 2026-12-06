import ComposeArithmetic23P
/- Pass 36 pivot port of lean/ComposeArithmetic24.lean (sha256 72f544dde05b48f4): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof record equations for the salt-free 21 program. Sampled cells
use layout.phys; coefficient operands use g.order. Source receipt attachments
are explicit and pointwise. The final byte parser boundary remains separate. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeArithmetic24P
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P LinkModel LinkModelPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false
local infix:25 " ≃ₑ " => _root_.Equiv

/-- Selection from concatenated histories stops at an actual hit. -/
theorem leaf_append_left24 (xs ys : List SEvent) (t : Tree) (i : Nat)
    (v : OpenedLeaf8) (hit : leafData8 xs t i = some v) :
    leafData8 (xs++ys) t i = some v := by
  simp only [leafData8,List.findSome?_append] at hit ⊢
  rw [hit]; rfl

theorem leaf_append_right24 (xs ys : List SEvent) (t : Tree) (i : Nat)
    (miss : leafData8 xs t i = none) :
    leafData8 (xs++ys) t i = leafData8 ys t i := by
  simp only [leafData8,List.findSome?_append] at miss ⊢
  rw [miss]; rfl

/-- The four physical circle points in one C1/C2 leaf. This public chart is
independent of either the physical TRACE chart or its coefficient chart. -/
def fibrePoint24 {F : Type} [Field F] (x y : F) (s : Fin 4) : F × F :=
  if s = 0 then (x,y) else if s = 1 then (x,-y)
  else if s = 2 then (-x,-y) else (-x,y)

theorem circle_fibre24 {F : Type} [Field F] {n : Nat}
    (q : Vec F (4*n)) (x y : F) (s : Fin 4) :
    circleEval q (fibrePoint24 x y s).1 (fibrePoint24 x y s).2 =
      circleFibre q x y s := by
  have hn : 2*(-x)*(-x)-1 = 2*x*x-1 := by ring
  fin_cases s <;> simp [fibrePoint24,circleEval,circleFibre,phiInverse,circleChannels,hn] <;> ring

variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)

/-- Complete row27--31 decoder join. The five byte receipts are individually
attachable to blockAnswers5; no decoder/valueT pivot equality is a premise. Row30's
32-byte root is retained and skipped only when decoding its seven coefficients. -/
theorem decode_c24 (pub : Publication) (C : Columns F 10)
    (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (sameEmbedding : c.embedding = g.embedding)
    (h27 : recordPayload23 pub 27 = (encodeE23 (fun l => ext.symm
      (c.embedding (endpoints c.order c.zx c.zy C 1 l)))).val)
    (h28 : recordPayload23 pub 28 = (encodeE23 (fun _ : Fin 1 => ext.symm
      (columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C))).val)
    (h29 : recordPayload23 pub 29 = (encodeE23 (fun k => ext.symm
      (row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) k))).val)
    (root : State)
    (h30 : recordPayload23 pub 30 = bytes root ++ (encodeE23 (fun k => ext.symm
      (row30 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) c.alpha0 k))).val)
    (h31 : recordPayload23 pub 31 = (encodeE23 (fun k => ext.symm
      (row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 k))).val) :
    (fun l => (decodedFull23 g base words rep ext pub).2.1 1 l) = endpoints c.order c.zx c.zy C 1 ∧
    (decodedFull23 g base words rep ext pub).2.2.1 = columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.1 = row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.2.1 = row30 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) c.alpha0 ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.2.2.1 = row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 := by
  have hi : Function.Injective g.embedding := g.embedding.injective
  have hu (x : F) : unembed23 g (g.embedding x) = x := Function.leftInverse_invFun hi x
  have hd : (bytes root).drop 32 = [] := by simp [bytes]
  have hl : (bytes root).length = 32 := by simp [bytes]
  simp only [decodedFull23,h27,h28,h29,h30,h31,List.drop_append,hd,hl,Nat.sub_self,
    List.drop_zero,List.nil_append,decode_encodeE23,ext.apply_symm_apply,
    show (1 : Fin 2) ≠ 0 from by decide,ite_false]
  rw [sameEmbedding]
  exact ⟨funext (fun l => hu _),True.intro,True.intro,True.intro,True.intro⟩

/-- Point-major raw C1 word, after sampling and balancing, indexed by
coefficient order inside each polynomial. -/
def c1Bytes24 (C : Columns F 10) (domain : Nat → F × F) (i : Nat) : Bytes :=
  (List.finRange 4).flatMap (fun s =>
    (List.finRange 26).flatMap (fun l =>
      le ((rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2
        (coefficient g.order (C ⟨l.val,by omega⟩)))) 0).val 4) ++
    rawQ23 (rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2
      (coefficient g.order (C 28)))))

/-- Parsing every base limb of a C1 point uses two symbolic chunk extractions. -/
theorem c1_base_decode24 (C : Columns F 10) (domain : Nat → F × F)
    (i : Nat) (s : Fin 4) (l : Fin 26) :
    decodeLimb23 (((c1Bytes24 g rep C domain i).drop (120*s.val+4*l.val)).take 4) =
      (rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2
        (coefficient g.order (C ⟨l.val,by omega⟩)))) 0 := by
  let v : Fin 4 → Fin 26 → Fin 2147483647 := fun s l =>
    (rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2
      (coefficient g.order (C ⟨l.val,by omega⟩)))) 0
  let d : Fin 4 → Q4 := fun s => rep.symm (circleL (domain (4*i+s.val)).1
    (domain (4*i+s.val)).2 (coefficient g.order (C 28)))
  let b : Fin 4 → Bytes := fun s => (List.finRange 26).flatMap (fun l => le (v s l).val 4) ++ rawQ23 (d s)
  have hb (s : Fin 4) : (b s).length = 120 := by simp [b,rawQ23,le,List.length_flatMap]
  have h : (((c1Bytes24 g rep C domain i).drop (120*s.val)).take 120) = b s := by
    simpa only [c1Bytes24,List.ofFn_eq_map,List.flatMap_map,Function.comp_def,id_eq,b,v,d] using (chunk_at23 b 120 hb 4 id s)
  have hl (a : Fin 2147483647) : (le a.val 4).length = 4 := by simp [le]
  have hbase := chunk_at23 (fun a : Fin 2147483647 => le a.val 4) 4 hl 26 (v s) l
  have hlen : ((List.finRange 26).flatMap (fun l => le (v s l).val 4)).length = 104 := by
    simp [le,List.length_flatMap]
  have he := congrArg (fun bs : Bytes => (bs.drop (4*l.val)).take 4) h
  simp only [List.drop_take,List.take_take] at he
  have hmin : min (4:Nat) (120-4*l.val) = 4 := by have := l.isLt; omega
  rw [hmin] at he
  have ht : ((b s).drop (4*l.val)).take 4 = le (v s l).val 4 := by
    dsimp only [b]
    rw [List.drop_append,List.take_append]
    have hleft : (((List.finRange 26).flatMap (fun l => le (v s l).val 4)).drop (4*l.val)).take 4 = le (v s l).val 4 := by
      simpa only [List.ofFn_eq_map,List.flatMap_map,Function.comp_def] using hbase
    rw [hleft]
    have hh : 4 ≤ 104-4*l.val := by have := l.isLt; omega
    simp only [List.length_drop,hlen,Nat.sub_eq_zero_of_le hh,List.take_zero,List.append_nil]
  change decodeLimb23 _ = v s l
  rw [← List.drop_drop,he,ht,decode_limb23]


/-- The four-limb D value follows exactly 26 base limbs in each C1 point. -/
theorem c1_d_decode24 (C : Columns F 10) (domain : Nat → F × F)
    (i : Nat) (s : Fin 4) :
    decodeRawQ23 (((c1Bytes24 g rep C domain i).drop (120*s.val+104)).take 16) =
      rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2
        (coefficient g.order (C 28))) := by
  let b : Fin 4 → Bytes := fun s => (List.finRange 26).flatMap (fun l =>
    le ((rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2
      (coefficient g.order (C ⟨l.val,by omega⟩)))) 0).val 4) ++
    rawQ23 (rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2 (coefficient g.order (C 28))))
  have hb (s : Fin 4) : (b s).length = 120 := by simp [b,rawQ23,le,List.length_flatMap]
  have h : (((c1Bytes24 g rep C domain i).drop (120*s.val)).take 120) = b s := by
    simpa only [c1Bytes24,List.ofFn_eq_map,List.flatMap_map,Function.comp_def,id_eq,b] using (chunk_at23 b 120 hb 4 id s)
  have he := congrArg (fun bs : Bytes => (bs.drop 104).take 16) h
  simp only [List.drop_take,List.take_take,show min (16:Nat) (120-104)=16 from rfl] at he
  have ht : ((b s).drop 104).take 16 = rawQ23 (rep.symm (circleL
      (domain (4*i+s.val)).1 (domain (4*i+s.val)).2 (coefficient g.order (C 28)))) := by
    simp [b,le,List.drop_append,List.length_flatMap,rawQ23]
  rw [← List.drop_drop,he,ht,decode_rawQ23]

def c2Bytes24 (C : Columns F 10) (domain : Nat → F × F) (i : Nat) : Bytes :=
  (List.finRange 4).flatMap (fun s =>
    rawQ23 (rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2 (coefficient g.order (C 26)))) ++
    rawQ23 (rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2 (coefficient g.order (C 27)))))

theorem c2_decode24 (C : Columns F 10) (domain : Nat → F × F)
    (i : Nat) (s : Fin 4) :
    rep (decodeRawQ23 (((c2Bytes24 g rep C domain i).drop (32*s.val)).take 16)) =
      circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2 (coefficient g.order (C 26)) ∧
    rep (decodeRawQ23 (((c2Bytes24 g rep C domain i).drop (32*s.val+16)).take 16)) =
      circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2 (coefficient g.order (C 27)) := by
  let v : Fin 4 → Q4 × Q4 := fun s =>
    (rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2 (coefficient g.order (C 26))),
     rep.symm (circleL (domain (4*i+s.val)).1 (domain (4*i+s.val)).2 (coefficient g.order (C 27))))
  have hb : c2Bytes24 g rep C domain i = (List.ofFn v).flatMap (fun p => rawQ23 p.1 ++ rawQ23 p.2) := by
    simp only [c2Bytes24,List.ofFn_eq_map,List.flatMap_map,Function.comp_def]; rfl
  rw [hb]
  have h := decode_pairs23 4 v s
  exact ⟨(congrArg rep h.1).trans (rep.apply_symm_apply _),
    (congrArg rep h.2).trans (rep.apply_symm_apply _)⟩

/-- All 22 opening decoder equations. Base identification is a representation
law on base elements; geoBase and typed columns supply its domain. The domain
chart is PUBLIC, for every selected query, with no sampled operand in it. -/
theorem decode_d24 (pub : Publication) (C : Columns F 10)
    (c : Public F E (SemanticChallenges22 F) 10 64 22) (domain : Nat → F × F)
    (sameOrder : c.order = g.order)
    (chart : ∀ i : Fin 22, ∀ s : Fin 4,
      domain (4*c.queries i+s.val) = fibrePoint24 (c.cx i) (c.cy i) s)
    (geometry : geoBase base c) (typed : C ∈ typedColumns base)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (c1 : ∀ i, openingPayload23 pub i 0 = c1Bytes24 g rep C domain (c.queries i))
    (c2 : ∀ i, openingPayload23 pub i 1 = c2Bytes24 g rep C domain (c.queries i))
    (folded : ∀ i, openingPayload23 pub i 2 = (encodeE23 (fun s : Fin 4 => ext.symm
      (foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0
        (batchedLift c.order c.embedding c.gamma C)) i s))).val) :
    (decodedFull23 g base words rep ext pub).2.2.2.1 = originals c.order c.cx c.cy C ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.2.2.2 =
      foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0 (batchedLift c.order c.embedding c.gamma C)) := by
  have hpoint (i : Fin 22) (s : Fin 4) (l : Fin 29) :
      circleL (domain (4*c.queries i+s.val)).1 (domain (4*c.queries i+s.val)).2
        (coefficient g.order (C l)) = originals c.order c.cx c.cy C i s l := by
    rw [chart i s,← sameOrder]
    exact circle_fibre24 _ _ _ _
  constructor
  · funext i s l
    dsimp only [decodedFull23]
    by_cases hl : l.val < 26
    · simp only [hl,ite_true,c1]
      have he : (⟨l.val,by omega⟩ : Fin 29) = l := Fin.ext rfl
      rw [c1_base_decode24 g rep C domain (c.queries i) s ⟨l.val,hl⟩,he,hpoint]
      exact baseLimb _ (opening_base base c geometry (C l) (typed l hl) i s)
    · simp only [hl,ite_false]
      by_cases hd : l = 28
      · subst l
        simp only [ite_true,c1]
        rw [c1_d_decode24 g rep C domain (c.queries i) s,rep.apply_symm_apply,hpoint]
      · have h26 : l = 26 ∨ l = 27 := by have := l.isLt; omega
        rcases h26 with h26 | h27
        · subst l
          simp only [show (26:Fin 29) ≠ 28 from by decide,ite_false,c2]
          change rep (decodeRawQ23 (((c2Bytes24 g rep C domain (c.queries i)).drop (32*s.val)).take 16)) = _
          simpa only [hpoint] using
            (c2_decode24 g rep C domain (c.queries i) s).1
        · subst l
          simp only [show (27:Fin 29) ≠ 28 from by decide,ite_false,c2]
          change rep (decodeRawQ23 (((c2Bytes24 g rep C domain (c.queries i)).drop (32*s.val+16)).take 16)) = _
          simpa only [hpoint] using
            (c2_decode24 g rep C domain (c.queries i) s).2
  · funext i s
    change ext (decodeE23 4 (openingPayload23 pub i 2) s) = _
    rw [folded i,decode_encodeE23,ext.apply_symm_apply]


/-- Publication lookup after the already emitted beforeRows. -/
theorem payload_append24 (before after : List PublishedRecord8) (row : Nat)
    (noneBefore : ∀ z ∈ before, z.row ≠ row) :
    (((before++after).find? (fun z => z.row == row)).map PublishedRecord8.payload).getD [] =
    ((after.find? (fun z => z.row == row)).map PublishedRecord8.payload).getD [] := by
  have hn : before.find? (fun z => z.row == row) = none := by
    apply List.find?_eq_none.mpr
    intro z hz
    simpa only [beq_iff_eq] using noneBefore z hz
  rw [List.find?_append,hn]; rfl

/-- Full assembled row27--31 selection. Only labels of earlier rows occur in
these premises, never their field values. -/
theorem assemble_late24 (o : Result6) (op : OpeningResult6) (qs : List Nat)
    (b27 b28 b29 b30 : Block5) (qr : QueryReceipt5)
    (first : op.first = [b27,b28,b29]) (second : op.second = some b30)
    (query : op.queries = some qr)
    (labels : b27.row = 27 ∧ b28.row = 28 ∧ b29.row = 29 ∧ b30.row = 30)
    (earlier : ∀ z ∈ o.priorResult.rows, z.row < 27) :
    recordPayload23 (assemble8 o op qs) 27 = b27.payload ∧
    recordPayload23 (assemble8 o op qs) 28 = b28.payload ∧
    recordPayload23 (assemble8 o op qs) 29 = b29.payload ∧
    recordPayload23 (assemble8 o op qs) 30 = b30.payload ∧
    recordPayload23 (assemble8 o op qs) 31 = qr.payload := by
  let beforeRows := o.priorResult.priorCall.privateRun.events.filterMap fun e => match e with
    | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
        if r = 14 then some (PublishedRecord8.mk r p) else none
    | _ => none
  have hp : ∀ z ∈ beforeRows, z.row = 14 := by
    intro z hz
    obtain ⟨e,he,hz⟩ := List.mem_filterMap.mp hz
    split at hz <;> try contradiction
    split at hz <;> try contradiction
    rename_i h
    cases hz
    exact h
  have hrow (r : Nat) (hr : 27 ≤ r) :
      ∀ z ∈ beforeRows ++ o.priorResult.rows.map (fun z => PublishedRecord8.mk z.row z.payload), z.row ≠ r := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rw [hp z hz]; omega
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      have := earlier y hy
      dsimp only; omega
  have hlookup (r : Nat) (hr : 27 ≤ r) : recordPayload23 (assemble8 o op qs) r =
      (([PublishedRecord8.mk 27 b27.payload,⟨28,b28.payload⟩,⟨29,b29.payload⟩,
         ⟨30,b30.payload⟩,⟨31,qr.payload⟩].find? (fun z => z.row == r)).map PublishedRecord8.payload).getD [] := by
    unfold recordPayload23 assemble8
    simp only [first,second,query,List.map_cons,List.map_nil,Option.toList_some,List.append_assoc]
    rw [← List.append_assoc]
    change (((beforeRows ++ o.priorResult.rows.map (fun z => PublishedRecord8.mk z.row z.payload) ++ _).find? _).map _).getD [] = _
    rw [payload_append24 _ _ r (hrow r hr)]
    rcases labels with ⟨h27,h28,h29,h30⟩
    simp only [h27,h28,h29,h30]
    rfl
  constructor
  · rw [hlookup 27 (by omega)]; rfl
  constructor
  · rw [hlookup 28 (by omega)]; rfl
  constructor
  · rw [hlookup 29 (by omega)]; rfl
  constructor
  · rw [hlookup 30 (by omega)]; rfl
  · rw [hlookup 31 (by omega)]; rfl

/-- All 22 opening payloads are selected in query order from the concatenated
retained histories. The first C1/C2 hits survive the folded suffix; folded
selection skips the earlier history. No sibling/salt/root is substituted. -/
theorem assembled_openings24 (o : Result6) (op : OpeningResult6)
    (qs : Fin 22 → Nat) (v1 v2 vf : Fin 22 → OpenedLeaf8)
    (c1 : ∀ i, leafData8 o.priorResult.priorCall.privateRun.events .C1 (qs i) = some (v1 i))
    (c2 : ∀ i, leafData8 o.priorResult.priorCall.privateRun.events .C2 (qs i) = some (v2 i))
    (noFolded : ∀ i, leafData8 o.priorResult.priorCall.privateRun.events .folded (qs i/4) = none)
    (folded : ∀ i, leafData8 op.tree .folded (qs i/4) = some (vf i)) :
    ∀ i : Fin 22,
      openingPayload23 (assemble8 o op (List.ofFn qs)) i 0 = (v1 i).payload ∧
      openingPayload23 (assemble8 o op (List.ofFn qs)) i 1 = (v2 i).payload ∧
      openingPayload23 (assemble8 o op (List.ofFn qs)) i 2 = (vf i).payload := by
  intro i
  have h1 := leaf_append_left24 _ op.tree _ _ _ (c1 i)
  have h2 := leaf_append_left24 _ op.tree _ _ _ (c2 i)
  have hf := leaf_append_right24 _ op.tree _ _ (noFolded i)
  rw [folded i] at hf
  simp only [openingPayload23,assemble8,List.getElem?_map,List.getElem?_ofFn,
    dif_pos i.isLt,Option.map_some,Option.getD_some]
  rw [openingData8_leaf _ _ _ _ h1,openingData8_leaf _ _ _ _ h2,openingData8_leaf _ _ _ _ hf]
  exact ⟨rfl,rfl,rfl⟩


section OperationalOpening
variable {D : Type} (a : Arith5 D) (m : Material5) (x : AspisRR.Public) (H : Hash)
    (st : State) (attempt : Nat) (ctx : Context) (seed : State)

def gBlock24 (a : Arith5 D) (m : Material5) (x : AspisRR.Public) (H : Hash) (st : State) : Block5 := blockAnswers5 H (H (OpeningFrame5.start 2 st).address) 27
  (a.encode (a.y1 (a.columns (restrictMaterial5 m)) m.z1)).val

def qVector24 : Vector5 1024 := a.batch (a.columns (restrictMaterial5 m))
  (gammaSample5 (gBlock24 a m x H st).squeezed)

def kBlock24 : Block5 := blockAnswers5 H (gBlock24 a m x H st).advanced 28
  (a.encode (fun _ : Fin 1 => a.inactive (qVector24 a m x H st) (restrictMaterial5 m))).val

def a0Block24 (w : Vector5 1024) : Block5 := blockAnswers5 H (kBlock24 a m x H st).advanced 29
  (a.encode (a.round (qVector24 a m x H st) w)).val

def q1Vector24 (w : Vector5 1024) : Vector5 256 := a.fold (qVector24 a m x H st)
  (ordinarySample5 (a0Block24 a m x H st w).squeezed) false

def w1Vector24 (w : Vector5 1024) : Vector5 256 := a.fold w
  (ordinarySample5 (a0Block24 a m x H st w).squeezed) true

def foldedInput24 (word : Vector5 (2^18)) : PModel.Input :=
  ⟨attempt,fun i => (foldedPayload5 a word i).val,
    answerAt ((List.range (2^18)).map fun i => answer H (saltFrame H ctx seed 0x72 i))⟩

def a1Block24 (w : Vector5 1024) (word : Vector5 (2^18)) : Block5 :=
  blockAnswers5 H (a0Block24 a m x H st w).advanced 30
    (bytes (foldedRoot6 x H (foldedInput24 a H attempt ctx seed word) 18) ++
      (a.encode (a.round (q1Vector24 a m x H st w) (w1Vector24 a m x H st w))).val)

def finalVector24 (w : Vector5 1024) (word : Vector5 (2^18)) : Vector5 64 :=
  a.fold (q1Vector24 a m x H st w)
    (ordinarySample5 (a1Block24 a m x H st attempt ctx seed w word).squeezed) false

def queryReceipt24 (w : Vector5 1024) (word : Vector5 (2^18)) : QueryReceipt5 :=
  queryAnswers5 H (a1Block24 a m x H st attempt ctx seed w word).advanced
    (a.encode (finalVector24 a m x H st attempt ctx seed w word)).val

/-- Exact successful-allocation normal form of the actual opening program.
Query exhaustion is preserved and also has its row31 receipt. -/
theorem opening_normal24 (w : Vector5 1024) (word : Vector5 (2^18))
    (hw : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (he : a.evaluate (q1Vector24 a m x H st w) = some word) :
    let op := (eval H (openingCode a m x 2 st attempt ctx seed)).2
    op.first = [gBlock24 a m x H st,kBlock24 a m x H st,a0Block24 a m x H st w] ∧
    op.second = some (a1Block24 a m x H st attempt ctx seed w word) ∧
    op.queries = some (queryReceipt24 a m x H st attempt ctx seed w word) ∧
    op.tree = foldedEvents6 x H (foldedInput24 a H attempt ctx seed word) 18 ∧
    op.q1 = some (q1Vector24 a m x H st w) ∧
    op.finalMessage = some (finalVector24 a m x H st attempt ctx seed w word) := by
  dsimp only
  rw [openingCode_eval]
  unfold closedOpening6
  simp only [ne_eq,not_true_eq_false,ite_false]
  dsimp only [gBlock24,kBlock24,qVector24,a0Block24,q1Vector24,w1Vector24,
    a1Block24,finalVector24,queryReceipt24,foldedInput24] at hw he ⊢
  simp only [restrictMaterial5] at hw he ⊢
  simp only [hw]
  simp only [he]
  generalize hqr : queryAnswers5 H _ _ = qr
  cases hs : qr.outcome <;> simp only [hs] <;> exact ⟨rfl,True.intro,True.intro,True.intro,True.intro,True.intro⟩

end OperationalOpening


/-- Decode the flattened row25 chart, including all three shifted claims and
29 coefficient-side extras. -/
theorem decode_claims24 (pub : Publication) (claims : Claims F)
    (hp : recordPayload23 pub 25 = (encodeQ23 (fun k => rep.symm (flattenClaims23 claims k))).val) :
    (decodedFull23 g base words rep ext pub).1.2.2 = claims := by
  have hval (i : Fin 116) : rep (decodeQ23 116 (recordPayload23 pub 25) i) = flattenClaims23 claims i := by
    rw [hp,decode_encodeQ23,rep.apply_symm_apply]
  apply Prod.ext
  · funext point lane
    change rep (decodeQ23 116 (recordPayload23 pub 25) ⟨29*point.val+lane.val,by omega⟩) = _
    rw [hval]
    have hp : 29*point.val+lane.val < 87 := by have := point.isLt; have := lane.isLt; omega
    simp only [flattenClaims23,dif_pos hp]
    have hdiv : (⟨(29*point.val+lane.val)/29,by omega⟩ : Fin 3) = point := by apply Fin.ext; dsimp; omega
    have hmod : (⟨(29*point.val+lane.val)%29,by omega⟩ : Fin 29) = lane := by apply Fin.ext; dsimp; omega
    rw [hdiv,hmod]
  · funext lane
    change rep (decodeQ23 116 (recordPayload23 pub 25) ⟨87+lane.val,by omega⟩) = _
    rw [hval]
    simp only [flattenClaims23,show ¬87+lane.val<87 from by omega,dite_false,Nat.add_sub_cancel_left]

/-- Structural recombination of the four field groups, with no quotient or
UT pivot proof data removed beyond the existing recordCoordinates23 projection. -/
theorem full_ext24 (a b : Full F E 10 64 22)
    (early : (a.1.1,a.1.2.1) = (b.1.1,b.1.2.1))
    (claims : a.1.2.2 = b.1.2.2)
    (endpoint0 : a.2.1 0 = b.2.1 0) (endpoint1 : a.2.1 1 = b.2.1 1)
    (inactive : a.2.2.1 = b.2.2.1) (original : a.2.2.2.1 = b.2.2.2.1)
    (round0 : a.2.2.2.2.1 = b.2.2.2.2.1) (round1 : a.2.2.2.2.2.1 = b.2.2.2.2.2.1)
    (final : a.2.2.2.2.2.2.1 = b.2.2.2.2.2.2.1)
    (opened : a.2.2.2.2.2.2.2 = b.2.2.2.2.2.2.2) : a = b := by
  have ep : a.2.1 = b.2.1 := by
    funext i
    fin_cases i
    · exact endpoint0
    · exact endpoint1
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg (fun p : F × Rounds F 10 => p.1) early
    · exact Prod.ext (congrArg (fun p : F × Rounds F 10 => p.2) early) claims
  · exact Prod.ext ep (Prod.ext inactive (Prod.ext original (Prod.ext round0
      (Prod.ext round1 (Prod.ext final opened)))))

/-- Complete field decoder equation, before the source/valueT join. The
individual receipt operands are explicit to make source attachment auditable. -/
theorem decoded_full24 (pub : Publication) (C : Columns F 10)
    (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (domain : Nat → F × F)
    (sameOrder : c.order = g.order) (sameEmbedding : c.embedding = g.embedding)
    (chart : ∀ i : Fin 22, ∀ s : Fin 4,
      domain (4*c.queries i+s.val) = fibrePoint24 (c.cx i) (c.cy i) s)
    (geometry : geoBase base c) (typed : C ∈ typedColumns base)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (h14 : recordPayload23 pub 14 = (encodeQ23 (fun _ : Fin 1 => rep.symm
      (row14 c.w (extraCoefficients c.order c.first) C))).val)
    (hrounds : ∀ i : Fin 10, recordPayload23 pub (15+i.val) =
      (encodeQ23 (fun k => rep.symm (wireValues23
        ((honest (canonicalEncode c.nodes) c.alpha c.w (extraCoefficients c.order c.first)
          c.shift terminal c.challenge c.eta C).2.1 i) k))).val)
    (h25 : recordPayload23 pub 25 = (encodeQ23 (fun i => rep.symm
      (flattenClaims23 (row25 (extraCoefficients c.order c.first) c.shift (List.ofFn c.alpha) C) i))).val)
    (h26 : recordPayload23 pub 26 = (encodeQ23 (fun l => rep.symm
      (endpoints c.order c.zx c.zy C 0 l))).val)
    (h27 : recordPayload23 pub 27 = (encodeE23 (fun l => ext.symm
      (c.embedding (endpoints c.order c.zx c.zy C 1 l)))).val)
    (h28 : recordPayload23 pub 28 = (encodeE23 (fun _ : Fin 1 => ext.symm
      (columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C))).val)
    (h29 : recordPayload23 pub 29 = (encodeE23 (fun k => ext.symm
      (row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) k))).val)
    (root : State)
    (h30 : recordPayload23 pub 30 = bytes root ++ (encodeE23 (fun k => ext.symm
      (row30 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) c.alpha0 k))).val)
    (h31 : recordPayload23 pub 31 = (encodeE23 (fun k => ext.symm
      (row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 k))).val)
    (c1 : ∀ i, openingPayload23 pub i 0 = c1Bytes24 g rep C domain (c.queries i))
    (c2 : ∀ i, openingPayload23 pub i 1 = c2Bytes24 g rep C domain (c.queries i))
    (folded : ∀ i, openingPayload23 pub i 2 = (encodeE23 (fun s : Fin 4 => ext.symm
      (foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0
        (batchedLift c.order c.embedding c.gamma C)) i s))).val) :
    decodedFull23 g base words rep ext pub =
    fullRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa
      c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w terminal c.challenge c.eta C := by
  have ha := decode_early23 g base words rep ext pub
    (row14 c.w (extraCoefficients c.order c.first) C)
    ((honest (canonicalEncode c.nodes) c.alpha c.w (extraCoefficients c.order c.first)
      c.shift terminal c.challenge c.eta C).2.1) h14 hrounds
  have hb := decode_claims24 g base words rep ext pub _ h25
  have hc := decode_c24 pivot g base words rep ext pub C c sameEmbedding h27 h28 h29 root h30 h31
  have hd := decode_d24 g base words rep ext pub C c domain sameOrder chart geometry typed baseLimb c1 c2 folded
  unfold SpecAttemptPivot.weights at hc
  apply full_ext24
  · simpa only [decodeRecords23,coordinates_early23,fullRecord,EarlyRows.honest] using ha
  · simpa only [fullRecord,EarlyRows.honest] using hb
  · funext l
    change rep (decodeQ23 29 (recordPayload23 pub 26) l) = _
    rw [h26,decode_encodeQ23,rep.apply_symm_apply]
    simp [fullRecord,lateMap]
  · simpa [fullRecord,lateMap] using hc.1
  · simpa [fullRecord,lateMap] using hc.2.1
  · simpa [fullRecord,lateMap] using hd.1
  · simpa [fullRecord,lateMap,foldStack,roundMap,row29] using hc.2.2.1
  · simpa [fullRecord,lateMap,foldStack,roundMap,foldMap,row30Map,row30,q1] using hc.2.2.2.1
  · simpa [fullRecord,lateMap,foldStack,roundMap,row30Map,row31Map,foldedRecordMap,foldedOpeningMap,foldMap,SpecAttemptPivot.weights,row29,row30,row31,q1] using hc.2.2.2.2
  · simpa [fullRecord,lateMap,foldStack,roundMap,row30Map,row31Map,foldedRecordMap,foldedOpeningMap,foldMap,SpecAttemptPivot.weights,row29,row30,row31,q1] using hd.2


/-- Individual byte receipts of a source run. This is an attachment interface,
not a proof that a native execution supplies them. Each member is exposed
separately; in particular it contains no decodeRecords/valueT pivot equation. -/
structure RecordBytes24 (pub : Publication) (C : Columns F 10)
    (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (domain : Nat → F × F) where
  h14 : recordPayload23 pub 14 = (encodeQ23 (fun _ : Fin 1 => rep.symm
      (row14 c.w (extraCoefficients c.order c.first) C))).val
  hrounds : ∀ i : Fin 10, recordPayload23 pub (15+i.val) =
      (encodeQ23 (fun k => rep.symm (wireValues23
        ((honest (canonicalEncode c.nodes) c.alpha c.w (extraCoefficients c.order c.first)
          c.shift terminal c.challenge c.eta C).2.1 i) k))).val
  h25 : recordPayload23 pub 25 = (encodeQ23 (fun i => rep.symm
      (flattenClaims23 (row25 (extraCoefficients c.order c.first) c.shift (List.ofFn c.alpha) C) i))).val
  h26 : recordPayload23 pub 26 = (encodeQ23 (fun l => rep.symm
      (endpoints c.order c.zx c.zy C 0 l))).val
  h27 : recordPayload23 pub 27 = (encodeE23 (fun l => ext.symm
      (c.embedding (endpoints c.order c.zx c.zy C 1 l)))).val
  h28 : recordPayload23 pub 28 = (encodeE23 (fun _ : Fin 1 => ext.symm
      (columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C))).val
  h29 : recordPayload23 pub 29 = (encodeE23 (fun k => ext.symm
      (row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) k))).val
  root : State
  h30 : recordPayload23 pub 30 = bytes root ++ (encodeE23 (fun k => ext.symm
      (row30 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) c.alpha0 k))).val
  h31 : recordPayload23 pub 31 = (encodeE23 (fun k => ext.symm
      (row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 k))).val
  c1 : ∀ i, openingPayload23 pub i 0 = c1Bytes24 g rep C domain (c.queries i)
  c2 : ∀ i, openingPayload23 pub i 1 = c2Bytes24 g rep C domain (c.queries i)
  folded : ∀ i, openingPayload23 pub i 2 = (encodeE23 (fun s : Fin 4 => ext.symm
      (foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0
        (batchedLift c.order c.embedding c.gamma C)) i s))).val

section Instance
variable
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)

/-- Whole record equation in valueT coordinates at W22/challengeOf22 and the
23 joint decoder. Receipt transcriptions remain explicit, rather than being
silently inferred from publication success. The conclusion has the consumer's
joint-tape existential form; only UT's proof is erased. -/
theorem records_value_received24 (maskSeed dSeed : State) (nMask nD : Nat)
    (t : ReceivedTape18 nMask nD) (received : PublicChallenges7)
    (p : ConcreteSources.A base 10 × LinkModelPivot.BIndependent pivot g base (TraceModelP.elig pivot g))
    (joint : jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      maskSeed dSeed nMask nD t = some p)
    (pub : Publication) (domain : Nat → F × F)
    (hT : instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received ∈ typedColumns base)
    (geometry : geoBase base (challengeOf22 g rep ext queryPoint foldPoint received))
    (chart : ∀ i : Fin 22, ∀ s : Fin 4,
      domain (4*(challengeOf22 g rep ext queryPoint foldPoint received).queries i+s.val) =
        fibrePoint24 ((challengeOf22 g rep ext queryPoint foldPoint received).cx i)
          ((challengeOf22 g rep ext queryPoint foldPoint received).cy i) s)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (receipts : RecordBytes24 pivot g rep ext pub
      (sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received) p.1 p.2)
      (challengeOf22 g rep ext queryPoint foldPoint received) terminal domain) :
    ∃ a b,
      jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
        maskSeed dSeed nMask nD t = some (a,b) ∧
      let y := valueT pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (challengeOf22 g rep ext queryPoint foldPoint received)
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received) hT (a,b)
      decodeRecords23 g base words rep ext pub = (y.1.val,y.2) := by
  let c := challengeOf22 g rep ext queryPoint foldPoint received
  let T := instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint received
  let C := sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) T p.1 p.2
  have ht : C ∈ typedColumns base := by
    unfold C LateRowsPivot.sourceColumns
    apply (typedColumns base).add_mem
    · exact aColumns_typed base _ (balance_typed pivot base _ _ (ConcreteSources.aTyped_concrete base 10 p.1))
    · exact bColumns_typed base _ (balance_typed pivot base _ _ ((typedColumns base).add_mem hT
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) p.2)))
  have hf := decoded_full24 pivot g base words rep ext pub C c terminal domain rfl rfl chart geometry ht baseLimb
    receipts.h14 receipts.hrounds receipts.h25 receipts.h26 receipts.h27 receipts.h28 receipts.h29
    receipts.root receipts.h30 receipts.h31 receipts.c1 receipts.c2 receipts.folded
  refine ⟨p.1,p.2,joint,?_⟩
  change recordCoordinates23 (decodedFull23 g base words rep ext pub) = _
  rw [hf]
  exact value_coordinates23 pivot g base terminal c T hT p

end Instance


section LateCallbacks
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

/-- The chosen arithmetic callbacks supply ALL late-row operands. No
publication byte identity is assumed here. Endpoints/batching/folds use c.order;
the inactive functional sums physical rows, transported by rawVector. -/
theorem late_callbacks24 (C : Columns F 10) (m : OpeningMaterial21)
    (gamma kappa alpha0 alpha1 : E5) :
    let a := arithmetic523 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation
    let c0 := openingPublic23 g rep m (ext kappa)
    let c := {c0 with gamma := ext gamma,alpha0 := ext alpha0,alpha1 := ext alpha1}
    let q := batchedLift c.order c.embedding c.gamma C
    let w := SpecAttemptPivot.weights pivot c
    let qe : Vector5 1024 := fun i => ext.symm (q i)
    let we : Vector5 1024 := fun i => ext.symm (w i)
    ((fun l => ext (a.y1 C m.z1 l)),ext (a.inactive (a.batch C gamma) m),
      ((fun k => ext (a.round qe we k)),
       ((fun k => ext (a.round (a.fold (n:=256) qe alpha0 false) (a.fold (n:=256) we alpha0 true) k)),
        fun k => ext (a.fold (n:=64) (a.fold (n:=256) qe alpha0 false) alpha1 false k)))) =
    ((fun l => c.embedding (endpoints c.order c.zx c.zy C 1 l)),
      columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C,
      (row29 (n:=64) w q,(row30 (n:=64) w q c.alpha0,row31 (n:=64) q c.alpha0 c.alpha1))) := by
  dsimp only
  apply Prod.ext
  · funext l
    simpa [openingPublic23,endpoints] using
      endpoint1_value23 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation C m.z1 l
  · apply Prod.ext
    · exact inactive_value23 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation C gamma m
    · exact fold_pipeline23 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation _ _ alpha0 alpha1

end LateCallbacks


/-- Rows27--31, from the evaluated opening program through assemble8 to the
fullRecord decoder. The five operand identities are callback identities, not
publication identities; late_callbacks24 pivot supplies them at arithmetic523. -/
theorem records_value_c24 {D : Type} (a : Arith5 D) (m : Material5)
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
    (fun l => (decodedFull23 g base words rep ext pub).2.1 1 l) = endpoints c.order c.zx c.zy C 1 ∧
    (decodedFull23 g base words rep ext pub).2.2.1 = columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.1 = row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.2.1 = row30 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) c.alpha0 ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.2.2.1 = row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 := by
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
  exact decode_c24 pivot g base words rep ext _ C c sameEmbedding h27 h28 h29 _ h30 h31

/-- All 22 assembled openings. The leaf payload attachments are kept separate
from the history selector, public fibre chart, base representation and typing.
Retained-tree equations c1_leaf_value23 pivot/opened_c2_values23 pivot/queried_folded_value23 pivot
supply these payloads, rather than assuming a decoder/valueT pivot equation. -/
theorem records_value_d24 (o : Result6) (op : OpeningResult6)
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
    (decodedFull23 g base words rep ext pub).2.2.2.1 = originals c.order c.cx c.cy C ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.2.2.2 =
      foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0 (batchedLift c.order c.embedding c.gamma C)) := by
  dsimp only
  have h := assembled_openings24 o op c.queries v1 v2 vf c1 c2 noFolded folded
  apply decode_d24 g base words rep ext _ C c domain sameOrder chart geometry typed baseLimb
  · intro i; exact (h i).1.trans (payload1 i)
  · intro i; exact (h i).2.1.trans (payload2 i)
  · intro i; exact (h i).2.2.trans (payloadF i)


/-- The 21 program's exact outcomes are retained across the one-transaction
post-processor; a terminal result is not converted into a retry. -/
inductive PublishedBytesResult24 where
  | stopped (call : CallResult21)
  | packFailure (call : CallResult21) (why : PackError13p)
  | published (call : CallResult21) (attempt : Nat) (publication : Publication) (body : Bytes)

def honestPublishedBytes24 {C D : Type} (s : CallInputs21 C D) (a : ArithFinal13p)
    (store : Store) : Program Bytes State PublishedBytesResult24 :=
  bind (honestCallGuarded21 s store) fun call =>
  match call.outcome with
  | .published k pub => bind (packPost13p a s.publicInput pub) fun packed =>
      match packed with
      | .error13p why => .done (.packFailure call why)
      | .packed13p cert slots => .done (.published call k pub
          (encodeSummed12c s.publicInput pub (.packed13p cert slots)))
  | _ => .done (.stopped call)

theorem honestPublishedBytes_eval24 {C D : Type} (s : CallInputs21 C D) (a : ArithFinal13p)
    (store : Store) (H : Hash) (k : Nat) (pub : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p)
    (call : (eval H (honestCallGuarded21 s store)).2.outcome = .published k pub)
    (packed : (eval H (packPost13p a s.publicInput pub)).2 = .packed13p cert slots) :
    eval H (honestPublishedBytes24 s a store) =
      ((eval H (honestCallGuarded21 s store)).1 ++ (eval H (packPost13p a s.publicInput pub)).1,
       .published (eval H (honestCallGuarded21 s store)).2 k pub
        (encodeSummed12c s.publicInput pub (.packed13p cert slots))) := by
  simp [honestPublishedBytes24,eval_bind,call,packed,eval]

/-- Expand the stored 16-byte quartic values to the logical zero-high words. -/
def expandWide24 (bs : Bytes) : Bytes :=
  (List.range (bs.length/16)).flatMap (fun i => (bs.drop (16*i)).take 16 ++ List.replicate 16 0)

/-- Arithmetic readback only. Authentication metadata is not consumed by
this decoder; its separate checks and slot reconstruction are not asserted. -/
def storedPublication24 (body : Bytes) (semantic : List Bytes) : Publication :=
  let record : Nat → Bytes := fun r =>
    if r < 27 then (semantic.getD r []).drop 5 else
    if r = 27 then expandWide24 ((body.drop 7031).take 464) else
    if r = 28 then (body.drop 7495).take 32 else
    if r = 29 then (body.drop 7527).take 224 else
    if r = 30 then (body.drop 7751).take 256 else (body.drop 8007).take 2048
  let leaf : Bytes → OpenedLeaf8 := fun bs => ⟨0,bs,PVSim.Causal.zero,PVSim.Causal.zero⟩
  ⟨(PVSim.Causal.zero,PVSim.Causal.zero,PVSim.Causal.zero),
   (List.range 18).map (fun i => ⟨14+i,record (14+i)⟩),[],
   (List.range 22).map (fun i =>
     let start := 10055+832*i
     ⟨0,⟨.C1,0,leaf ((body.drop start).take 480),[]⟩,
        ⟨.C2,0,leaf ((body.drop (start+480)).take 128),[]⟩,
        ⟨.folded,0,leaf ((body.drop (start+672)).take 128),[]⟩⟩)⟩

def decodeStoredRecords24 (body : Bytes) : Option (URecord F 22 × V F E 10 64 22) :=
  (AspisOneTx.parseSummed body).map (fun parsed =>
    decodeRecords23 g base words rep ext (storedPublication24 body parsed.semantic))

/-- EXACT residual at the published-byte boundary. Its first conjunct is the
existing RoundTrip14m instance. The second is the arithmetic readback of those
parsed fields (compact/expand plus field normalization), not a security claim.
No theorem in this file asserts either conjunct without hypotheses. -/
def PublishedBytesJoinResidual24 (x : AspisRR.Public) (pub : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p) : Prop :=
  AspisOneTx.parseSummed (encodeSummed12c x pub (.packed13p cert slots)) =
    some (parsedFields12c x pub (.packed13p cert slots)) ∧
  decodeRecords23 g base words rep ext
    (storedPublication24 (encodeSummed12c x pub (.packed13p cert slots))
      (parsedFields12c x pub (.packed13p cert slots)).semantic) =
    decodeRecords23 g base words rep ext pub

/-- Once the explicitly stated residual is attached, the record read from
55,815 published bytes is exactly the same record consumed above. -/
theorem published_bytes_join24 (x : AspisRR.Public) (pub : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p)
    (residual : PublishedBytesJoinResidual24 g base words rep ext x pub cert slots) :
    (encodeSummed12c x pub (.packed13p cert slots)).length = 55815 ∧
    decodeStoredRecords24 g base words rep ext (encodeSummed12c x pub (.packed13p cert slots)) =
      some (decodeRecords23 g base words rep ext pub) := by
  refine ⟨encodeSummed_length12c x pub cert slots,?_⟩
  simp only [decodeStoredRecords24,residual.1,Option.map_some,residual.2]

/-- The parser obligation is precisely the retained round-trip target, under
its original well-formedness and slot hypotheses. The three named outstanding
families remain ScanGoal14m, SemanticRowsGoal14m, FieldNormalizationGoal14m. -/
theorem published_parser_residual24 (roundTrip : RoundTrip14m) (x : AspisRR.Public)
    (pub : Publication) (cert : Certificate13p) (slots : MergedSlots13p)
    (wellFormed : WellFormedPublication12c pub) (fits : slotFits12c pub)
    (successful : SuccessfulPack12c pub (.packed13p cert slots)) :
    AspisOneTx.parseSummed (encodeSummed12c x pub (.packed13p cert slots)) =
      some (parsedFields12c x pub (.packed13p cert slots)) :=
  roundTrip x pub (.packed13p cert slots) wellFormed fits successful





/-- Successful query selection supplies exactly 22 positions and every stored
position is in the retained-tree range. There is no separate length/range
assumption on a successful scanner. -/
theorem query_selection24 (qr : QueryReceipt5) (qs : List Nat) (selected : State)
    (accepted : qr.outcome = .accepted qs selected) :
    List.ofFn (fun i : Fin 22 => qs.getD i.val 0) = qs ∧
    ∀ i : Fin 22, qs.getD i.val 0 < 2^18 ∧ qs.getD i.val 0 / 4 < 2^16 := by
  have hlen : qs.length = 22 := scanPairs5_accepted_length qr.pairs [] qs qr.absorbed selected accepted
  have hlist : List.ofFn (fun i : Fin 22 => qs.getD i.val 0) = qs := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,hlen]
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  refine ⟨hlist,?_⟩
  intro i
  have hi : i.val < qs.length := by rw [hlen]; exact i.isLt
  have hm : qs.getD i.val 0 ∈ qr.outcome.positions := by
    rw [accepted]
    change qs.getD i.val 0 ∈ qs
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  exact published_query_bound9 qr _ hm


theorem encoded_vector24 {n : Nat} (v : Vector5 n) (q : Vec E n)
    (hv : (fun i => ext (v i)) = q) : v = fun i => ext.symm (q i) := by
  funext i
  apply ext.injective
  rw [ext.apply_symm_apply]
  exact congrFun hv i

section ConcreteLate
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

/-- Concrete instance of the assembled late-row join. The only public
attachment identifies the received challenges; every arithmetic operand and
encoder identity is discharged at the selected arithmetic523 pivot callbacks. -/
theorem records_value_c_instance24 (m : Material5) (x : AspisRR.Public) (H : Hash)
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
    (fun l => (decodedFull23 g base words rep ext pub).2.1 1 l) = endpoints c.order c.zx c.zy C 1 ∧
    (decodedFull23 g base words rep ext pub).2.2.1 = columnDotLift c.embedding c.gamma (inactiveLAt pivot c.inactive) C ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.1 = row29 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.2.1 = row30 (n:=64) (SpecAttemptPivot.weights pivot c) (batchedLift c.order c.embedding c.gamma C) c.alpha0 ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.2.2.1 = row31 (n:=64) (batchedLift c.order c.embedding c.gamma C) c.alpha0 c.alpha1 := by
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
  apply records_value_c24 pivot g base words rep ext a m x H st attempt ctx seed w word hw he o qs earlier C c rfl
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

end ConcreteLate


section LeafAttachments
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)

/-- C1's actual encoder agrees with the 22-query decoder's point-major word.
Only the unused helper lane changes with lambda/chi; no base-value or domain
hypothesis is needed for this byte identity. -/
theorem c1_payload24 (domain : Nat → F × F) (r : Ready21) (lambda chi : F) (i : Nat) :
    (c1Leaf23 pivot g base layout words tower rep pre index variant domain r i).val =
      c1Bytes24 g rep (columnsAt23 pivot g base layout words tower pre index variant r lambda chi) domain i := by
  dsimp only [c1Leaf23,c1Bytes24]
  apply congrArg (fun f : Fin 4 → Bytes => (List.finRange 4).flatMap f)
  funext s
  apply congrArg₂ List.append
  · apply congrArg (fun f : Fin 26 → Bytes => (List.finRange 26).flatMap f)
    funext l
    rw [columns_off_helper23 pivot g base layout words tower pre index variant r lambda chi ⟨l.val,by omega⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; have := l.isLt; omega)]
  · rw [columns_off_helper23 pivot g base layout words tower pre index variant r lambda chi 28 (by decide)]

/-- C2 uses the same successfully padded helper cells, indexed physically.
Its polynomial conversion uses g.order, independently of that physical index. -/
theorem c2_payload24 (domain : Nat → F × F) (r : Ready21) (hs : List Q4)
    (lambda chi : F) (i : Nat)
    (helperCells : ∀ row : TraceRows, rep (hs.getD (layout.phys.symm row).val Semantic.zero) =
      columnsAt23 pivot g base layout words tower pre index variant r lambda chi 26 row) :
    encodeC223 pivot g base layout words tower rep pre index variant domain r hs i =
      c2Bytes24 g rep (columnsAt23 pivot g base layout words tower pre index variant r lambda chi) domain i := by
  have hh : (fun row : TraceRows => rep (hs.getD (layout.phys.symm row).val Semantic.zero)) =
      columnsAt23 pivot g base layout words tower pre index variant r lambda chi 26 := funext helperCells
  dsimp only [encodeC223,c2Bytes24]
  rw [hh,columns_off_helper23 pivot g base layout words tower pre index variant r lambda chi 27 (by decide)]

end LeafAttachments


section ConcreteOpenings
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

theorem folded_payload24 (q1 : Vector5 256) (word : Vector5 (2^18)) (i : Nat) (hi : i < 2^16)
    (evaluated : (arithmetic523 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation).evaluate q1 = some word) :
    (foldedPayload5 (liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant g.node allocateWeights allocateEvaluation)) word i).val =
    (encodeE23 (fun s : Fin 4 => ext.symm (lineEval (fun k => ext (q1 k)) (g.node (4*i+s.val))))).val := by
  change (if allocateEvaluation q1 then
    some (fun j => ext.symm (lineEval (fun k => ext (q1 k)) (g.node j.val))) else none) = some word at evaluated
  split at evaluated
  · have hw := Option.some.inj evaluated
    rw [← hw]
    simp only [foldedPayload5,dite_eq_left hi,liftArith521,arithmetic523]
  · cases evaluated

/-- Concrete retained-tree opening join, before native trace-history
transcription. The three history identifications select ACTUAL trees, not
assumed field values. The C1 encoder, padded helper, evaluation allocation,
public domain/base chart and both source row charts remain explicit. -/
theorem records_value_d_instance24 (o : Result6) (op : OpeningResult6)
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
    (decodedFull23 g base words rep ext pub).2.2.2.1 = originals c.order c.cx c.cy C ∧
    (decodedFull23 g base words rep ext pub).2.2.2.2.2.2.2 =
      foldedOpenings c.node c.queries (ProtocolRecords.fold c.alpha0 (batchedLift c.order c.embedding c.gamma C)) := by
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
  apply records_value_d24 g base words rep ext o op C c domain sameOrder chart geometry typed baseLimb v1 v2 vf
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

end ConcreteOpenings


/-- Prefix/circle assembly lookup, using only row metadata. The byte operands
remain generic, so the arithmetic equations from the earlier pass can be
attached without adding an assumed full-record equation. -/
theorem assemble_early24 (o : Result6) (op : OpeningResult6) (qs : List Nat)
    (sc : SumResult4) (circ : CircleResult4) (p14 : Bytes) (v : Fin 10 → Bytes) (b : Fin 2 → Bytes)
    (hsc : o.priorResult.sumcheck = some sc) (hcirc : o.priorResult.circle = some circ)
    (prefixRows : (o.priorResult.priorCall.privateRun.events.filterMap fun e => match e with
      | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
          if r = 14 then some (PublishedRecord8.mk r p) else none
      | _ => none) = [⟨14,p14⟩])
    (scLabels : sc.rows.map Row4.row = List.ofFn (fun i : Fin 10 => 15+i.val))
    (scValues : sc.rows.map Row4.payload = List.ofFn v)
    (circleLabels : circ.rows.map Row4.row = List.ofFn (fun i : Fin 2 => 25+i.val))
    (circleValues : circ.rows.map Row4.payload = List.ofFn b) :
    recordPayload23 (assemble8 o op qs) 14 = p14 ∧
    (∀ i : Fin 10, recordPayload23 (assemble8 o op qs) (15+i.val) = v i) ∧
    recordPayload23 (assemble8 o op qs) 25 = b 0 ∧
    recordPayload23 (assemble8 o op qs) 26 = b 1 := by
  have ht := row_table23 10 15 sc.rows v scLabels scValues
  have hb := row_table23 2 25 circ.rows b circleLabels circleValues
  have hrecords : (assemble8 o op qs).records = [⟨14,p14⟩] ++
      List.ofFn (fun i : Fin 10 => PublishedRecord8.mk (15+i.val) (v i)) ++
      List.ofFn (fun i : Fin 2 => PublishedRecord8.mk (25+i.val) (b i)) ++
      (op.first.map (fun z => PublishedRecord8.mk z.row z.payload) ++
       op.second.toList.map (fun z => PublishedRecord8.mk z.row z.payload) ++
       op.queries.toList.map (fun z => PublishedRecord8.mk 31 z.payload)) := by
    unfold assemble8
    simp only [Result4.rows,hsc,hcirc,Option.map_some,Option.getD_some,List.map_append,ht,hb,List.append_assoc]
    exact congrArg₂ List.append prefixRows rfl
  have hskip (r : Nat) (hr : 25 ≤ r) :
      (List.ofFn (fun i : Fin 10 => PublishedRecord8.mk (15+i.val) (v i))).find? (fun z => z.row == r) = none := by
    apply List.find?_eq_none.mpr
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    simp only [beq_iff_eq]
    have := i.isLt
    omega
  constructor
  · unfold recordPayload23
    rw [hrecords]; rfl
  constructor
  · intro i
    unfold recordPayload23
    rw [hrecords]
    simp only [List.find?_append,List.find?_cons,List.find?_nil,
      show (14 == 15+i.val) = false from by simp; omega,ite_false,find_table23]
    rfl
  have hlate (i : Fin 2) : recordPayload23 (assemble8 o op qs) (25+i.val) = b i := by
    unfold recordPayload23
    rw [hrecords]
    simp only [List.find?_append,List.find?_cons,List.find?_nil,
      show (14 == 25+i.val) = false from by simp; omega,ite_false,hskip (25+i.val) (by omega),find_table23]
    rfl
  exact ⟨hlate 0,hlate 1⟩


/-- Successful sumcheck paths determine their final alpha length; it is not
an additional success hypothesis of the record decoder. -/
theorem sumcheck_length24 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (cursor : Cursor4) (sc : SumResult4)
    (path : SumPath4 a columns sem x H n r cursor sc) (success : sc.cut = none) :
    sc.cursor.alpha.length = cursor.alpha.length+n := by
  have hr := congrArg List.length (sumcheck_labels23 a columns sem x H n r cursor sc path success)
  simp only [List.length_map,List.length_ofFn] at hr
  have ha := sumcheck_readback4 a columns sem x H n r cursor sc path
  rw [ha,List.length_append,List.length_map,hr]

section ConcreteEarly
variable (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)

/-- The previously compiled groups(a)/(b), now through the actual publication
assembly and decoder. The prefix transcription contains the program's maskSum
bytes, not an assumed specification field. -/
theorem records_value_ab24 (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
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
    earlyPair23 (decodeRecords23 g base words rep ext pub) = (full.1.1,full.1.2.1) ∧
    (decodedFull23 g base words rep ext pub).1.2.2 = full.1.2.2 ∧
    (decodedFull23 g base words rep ext pub).2.1 0 = full.2.1 0 := by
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
  have hd := decode_early23 g base words rep ext (assemble8 o op qs) full.1.1 full.1.2.1 h14 hp.2.1
  refine ⟨hd,?_,?_⟩
  · exact decode_claims24 g base words rep ext (assemble8 o op qs) full.1.2.2 hp.2.2.1
  · funext l
    change rep (decodeQ23 29 (recordPayload23 (assemble8 o op qs) 26) l) = _
    rw [hp.2.2.2]
    change rep (decodeQ23 29 (encodeQ23 (fun l => rep.symm (full.2.1 0 l))).val l) = _
    rw [decode_encodeQ23,rep.apply_symm_apply]

end ConcreteEarly


/-- The record residual is about bytes produced by the 21 call itself after
packPost13p. This joins the readback equation to the actual program outcome,
including both programs' chronological reads. -/
theorem published_bytes_record_eval24 {C D : Type} (s : CallInputs21 C D)
    (a : ArithFinal13p) (store : Store) (H : Hash) (k : Nat) (pub : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p)
    (call : (eval H (honestCallGuarded21 s store)).2.outcome = .published k pub)
    (packed : (eval H (packPost13p a s.publicInput pub)).2 = .packed13p cert slots)
    (residual : PublishedBytesJoinResidual24 g base words rep ext s.publicInput pub cert slots) :
    ∃ body : Bytes,
      eval H (honestPublishedBytes24 s a store) =
        ((eval H (honestCallGuarded21 s store)).1 ++ (eval H (packPost13p a s.publicInput pub)).1,
          .published (eval H (honestCallGuarded21 s store)).2 k pub body) ∧
      body.length = 55815 ∧
      decodeStoredRecords24 g base words rep ext body = some (decodeRecords23 g base words rep ext pub) := by
  have hb := published_bytes_join24 g base words rep ext s.publicInput pub cert slots residual
  exact ⟨encodeSummed12c s.publicInput pub (.packed13p cert slots),
    honestPublishedBytes_eval24 s a store H k pub cert slots call packed,hb⟩


/-- Post-query guards only select the already assembled publication. -/
theorem postQuery_published24 {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7)
    (assembled pub : Publication) (published : postQuery21 s c assembled = .published pub) :
    pub = assembled := by
  unfold postQuery21 at published
  split at published
  · cases published
  · split at published
    · cases published
    · split at published
      · cases published; rfl
      · cases published

/-- Successful 21 continuation exposes the exact assembler input. This is an
all-input model fact; it assumes no arithmetic byte/specification equality. -/
theorem finish_published24 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) (pub : Publication)
    (published : (finishAttempt21 s d pad rs o).outcome = .published pub) :
    ∃ (ready : Ready) (run : Semantic.Run) (sem : Semantic.Success)
      (sc : SumResult4) (circ : CircleResult4) (op : OpeningResult6) (c : PublicChallenges7),
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome = .Accepted ready ∧
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).2 = some run ∧
      run.outcome = .success sem ∧ o.priorResult.cut = .success ∧
      o.priorResult.sumcheck = some sc ∧ o.priorResult.circle = some circ ∧
      o.opening = some op ∧ op.cut = .success ∧ challenges7 sem sc circ op = some c ∧
      pub = assemble8 o op c.queries := by
  unfold finishAttempt21 at published
  dsimp only at published
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ho : p.1.outcome with
  | Rejected why => cases why <;> simp [ho,preludeFailure21] at published
  | Accepted ready =>
    cases hr : p.2 with
    | none => simp [ho,hr] at published
    | some run =>
      cases hs : run.outcome with
      | stopped why =>
        cases why with
        | prelude why => cases why <;> simp [ho,hr,hs,semanticFailure21,preludeFailure21] at published
        | helper why => cases why <;> simp [ho,hr,hs,semanticFailure21] at published
        | padding => simp [ho,hr,hs,semanticFailure21] at published
        | helperLength => simp [ho,hr,hs,semanticFailure21] at published
        | helperSum => simp [ho,hr,hs,semanticFailure21] at published
      | success sem =>
        simp only [ho,hr,hs] at published
        cases cut : o.priorResult.cut with
        | «prefix» => simp [cut] at published
        | sumcheck why => cases why <;> simp [cut] at published
        | equalCirclePoints => simp [cut] at published
        | success =>
          simp only [cut] at published
          cases hop : o.opening with
          | none => simp [hop] at published
          | some op =>
            simp only [hop] at published
            cases ocut : op.cut <;> try simp [ocut] at published
            cases hsc : o.priorResult.sumcheck with
            | none => simp [hsc] at published
            | some sc =>
              cases hcir : o.priorResult.circle with
              | none => simp [hsc,hcir] at published
              | some circ =>
                simp only [hsc,hcir] at published
                cases hc : challenges7 sem sc circ op with
                | none => simp [hc] at published
                | some c =>
                  simp only [hc] at published
                  exact ⟨ready,run,sem,sc,circ,op,c,rfl,rfl,hs,rfl,rfl,rfl,rfl,ocut,hc,
                    postQuery_published24 s c (assemble8 o op c.queries) pub published⟩


/-- Every reached receipt comes from an actual attempt with the retained
store of that attempt. Refused attempts change the store, not this identity. -/
theorem call_receipt24 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (store : Store) (r : AttemptReceipt21)
    (member : r ∈ (eval H (callCode21 s n k store)).2.attempts) :
    ∃ usedStore : Store, eval H (attemptCode21 s r.index usedStore) = (r.reads,r.result) := by
  induction n generalizing k store with
  | zero => simp [callCode21,eval] at member
  | succ n ih =>
    simp only [callCode21,eval_bind,record_eval] at member
    generalize ha : eval H (attemptCode21 s k store) = av at member
    cases ho : av.2.outcome with
    | refused why =>
      simp only [ho,eval_bind,eval,prependAttempt21,List.mem_cons] at member
      rcases member with he | ht
      · subst r
        exact ⟨store,ha⟩
      · exact ih (k+1) av.2.store ht
    | terminal why =>
      simp only [ho,eval,terminalCall21,List.mem_singleton] at member
      subst r
      exact ⟨store,ha⟩
    | published pub =>
      simp only [ho,eval,terminalCall21,List.mem_singleton] at member
      subst r
      exact ⟨store,ha⟩

theorem honest_receipt24 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (r : AttemptReceipt21)
    (member : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts) :
    ∃ usedStore : Store, eval H (attemptCode21 s r.index usedStore) = (r.reads,r.result) := by
  unfold honestCallGuarded21 at member
  split at member
  · exact call_receipt24 H s 8 0 store r member
  · simp [eval] at member


/-- Published attempts select the actual after-prelude result and assembler.
No whole-record or source-byte equality is assumed in this extraction. -/
theorem attempt_published24 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (pub : Publication)
    (published : (eval H (attemptCode21 s k store)).2.outcome = .published pub) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let r := (eval H (record (preludeProgram14m d s.publicInput))).2
    let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
    let q := (eval H (record (afterPrelude614m d s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5 r))).2
    ∃ (sem : Semantic.Success) (sc : SumResult4) (circ : CircleResult4)
      (op : OpeningResult6) (c : PublicChallenges7),
      q.2.priorResult.sumcheck = some sc ∧ q.2.priorResult.circle = some circ ∧
      q.2.opening = some op ∧ op.cut = .success ∧ challenges7 sem sc circ op = some c ∧
      pub = assemble8 q.2 op c.queries := by
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let r := (eval H (record (preludeProgram14m d s.publicInput))).2
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  let q := (eval H (record (afterPrelude614m d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5 r))).2
  have hp : (finishAttempt21 s d pad (r.1++q.1) q.2).outcome = .published pub := by
    simpa only [attemptCode21,eval_bind,eval,List.append_nil] using published
  obtain ⟨ready,run,sem,sc,circ,op,c,hready,hrun,hsem,hcut,hsc,hcirc,hop,hoc,hc,he⟩ :=
    finish_published24 s d pad (r.1++q.1) q.2 pub hp
  exact ⟨sem,sc,circ,op,c,hsc,hcirc,hop,hoc,hc,he⟩

section ConsumerField
variable
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)

/-- Consumer field for the evaluated 21 call, using one received tape per
attempt. `sourceReceipt` is the explicit remaining run/source transcription:
accepted words, witness/public challenge extraction and individual byte
receipts must be attached on each reached publication. It does NOT contain
a decoder/valueT pivot equation. This theorem is conditional on that attachment;
it does not construct ComposeObligations20 pivot or a fresh-oracle factorization. -/
theorem records_value24 [Fintype F] (H : Hash) (store : Store)
    (maskSeed dSeed : State) (nMask nD : Nat)
    (tapeOf : AttemptReceipt21 → ReceivedTape18 nMask nD)
    (publicOf : AttemptReceipt21 → PublicChallenges7)
    (i : Fin 8) (r : AttemptReceipt21) (pub : Publication)
    (member : r ∈ (eval H (honestCallGuarded21
        (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
          domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation) store)).2.attempts)
    (receiptIndex : r.index = i.val) (published : r.result.outcome = .published pub)
    (witnessTyped : instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint (publicOf r) ∈ typedColumns base)
    (geometry : geoBase base (challengeOf22 g rep ext queryPoint foldPoint (publicOf r)))
    (chart : ∀ i : Fin 22, ∀ s : Fin 4,
      domain (4*(challengeOf22 g rep ext queryPoint foldPoint (publicOf r)).queries i+s.val) =
        fibrePoint24 ((challengeOf22 g rep ext queryPoint foldPoint (publicOf r)).cx i)
          ((challengeOf22 g rep ext queryPoint foldPoint (publicOf r)).cy i) s)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (sourceReceipt : ∀ usedStore : Store,
      eval H (attemptCode21
        (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
          domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
        r.index usedStore) = (r.reads,r.result) →
      r.result.outcome = .published pub →
      ∃ p : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g),
        jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
          maskSeed dSeed nMask nD (tapeOf r) = some p ∧
        Nonempty (RecordBytes24 pivot g rep ext pub
          (sourceColumns pivot g.inactive (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint (publicOf r)) p.1 p.2)
          (challengeOf22 g rep ext queryPoint foldPoint (publicOf r)) terminal domain)) :
    ∃ a b,
        jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
          maskSeed dSeed nMask nD (tapeOf r) = some (a,b) ∧
        aOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
          maskSeed dSeed nMask nD (tapeOf r) = some a ∧
        bOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
          maskSeed dSeed nMask nD (tapeOf r) = some b ∧
        let y := valueT pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
          (challengeOf22 g rep ext queryPoint foldPoint (publicOf r))
          (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint (publicOf r)) witnessTyped (a,b)
        decodeRecords23 g base words rep ext pub = (y.1.val,y.2) := by
  obtain ⟨usedStore,actual⟩ := honest_receipt24 H
    (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation) store r member
  obtain ⟨p,hp,⟨hbytes⟩⟩ := sourceReceipt usedStore actual published
  obtain ⟨a,b,hjoint,hvalue⟩ := records_value_received24 pivot g base words rep ext layout tower pre index variant
    terminal queryPoint foldPoint maskSeed dSeed nMask nD (tapeOf r) (publicOf r) p hp pub domain
    witnessTyped geometry chart baseLimb hbytes
  have hm := joint_marginals23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
    maskSeed dSeed nMask nD (tapeOf r)
  rw [hjoint] at hm
  exact ⟨a,b,hjoint,hm.1.symm,hm.2.symm,hvalue⟩

end ConsumerField


/-! Satisfiability / premise inventory (per proof)

The logical premises of records_value24, including the expanded receipt
structure, have the following status. Data arguments are listed separately.
No package-wide success, all-oracle success, factorization or native refinement
is asserted. In particular sourceReceipt is a REAL remaining attachment, not a
premise discharged merely by putting the byte equations into RecordBytes24.

* Field F/E and Fintype F: representation hypotheses / mathematical law data.
  Intended finite source fields can meet them; arbitrary representations need
  not describe native arithmetic. base, CanonicalWords18, TowerBasis, rep/ext
  and baseLimb are representation hypotheses. baseLimb is explicitly on base
  elements only; arbitrary bijections can fail it. Native maps remain to attach.
* g and layout: public-shape data (eligibility, dependent rows, position,
  physical chart/padding scan, coefficient chart and the S2 dictionary).
  No equality of phys with c.order occurs. Invalid supplied geometry can fail.
* geometry and chart: public-shape facts on this receipt's decoded public.
  They contain no source operand. The pinned domain transcription must attach
  the four signs fibrePoint24; arbitrary domain/c charts can fail these facts.
* witnessTyped: pointwise typing condition. witness_typed23 pivot derives it from
  typed pre-helper columns; arbitrary pre can fail it. pre/index/variant,
  terminal, guards, allocations and statement/history are program input data.
* member, receiptIndex, published: per-run success/receipt conditions, not
  universal claims. honest_receipt24 extracts the actual attempt/store;
  attempt_published24/finish_published24 extract its actual assembled output.
* tapeOf and publicOf: transcriptions to attach, named TapeReceipt24 and
  ChallengeReceipt24. They must identify the SAME received stream/public
  challenges as the attempt, including the retained unread tape suffix.
* sourceReceipt: per-reached-attempt transcription to attach. Its joint
  success is a per-run success condition; sampler exhaustion still exists.
  Its expanded byte fields are the following named transcriptions:
  h14 / hrounds: Semantic14Receipt24 / SumcheckReceipt24 (a; phys on cells,
  c.order on D extras). records_value_ab24 pivot composes the actual a/b programs.
  h25: ClaimsReceipt24 (physical MLE claims, c.order extras).
  h26: Endpoint0Receipt24 (c.order).
  h27: Endpoint1Receipt24 (c.order, embedding into E).
  h28: InactiveReceipt24 (physical inactive sum, coefficient batching).
  h29: Round0Receipt24 (c.order coefficient indices).
  root / h30: FoldedRootReceipt24 / Round1Receipt24 (actual retained root
  followed by coefficient-side round; no root/authentication equality erased).
  h31: FinalReceipt24 (coefficient indices).
  c1: C1HistoryReceipt24; c2: C2HistoryReceipt24; folded: FoldedHistoryReceipt24.
  records_value_c_instance24 pivot supplies the late arithmetic without callback
  equality premises. records_value_d_instance24 pivot supplies all opening operands
  from actual retained trees, C1 encoder, padded helper cells and evaluation.
  History selection and padded-helper attachment remain transcriptions, not
  cryptographic assumptions. sumcheck_length24 removes the separate alpha
  length premise; challenge_receipt24/opening_query_success24/published_queries24
  and challenge_queries24 attach all22 query coordinates and their bounds to
  the actual successful opening and challengeOf22, via query_selection24.

The receipt fields can fail for arbitrary publication/tape/public maps. A
complete real-client sourceReceipt conjunction is NOT asserted satisfiable or
attached here; native field/encoder/helper/history transcriptions must establish
it. Consequently records_value24 pivot is a conditional consumer equation, not an
unconditional discharge of the records_value field or a ComposeObligations20 pivot
instance. Its quantified evaluation is the consistent-Hash 21 model; transport
to the fresh tape evaluator remains with the outstanding execution attachment.
No all-run premise has been added to hide that boundary.

The published-byte join is likewise explicitly residual: RoundTrip14m retains
ScanGoal14m, SemanticRowsGoal14m and FieldNormalizationGoal14m; the second
conjunct of PublishedBytesJoinResidual24 states the exact compact/expand and
field readback equation for storedPublication24. None is asserted proved.
The 21 call's twenty terminal tags and nine refusal tags are unchanged; no
terminal exclusion or implicit retry of a terminal result follows here.
-/


/-- Events of a differently tagged retained tree cannot shadow this leaf. -/
theorem retag_miss24 (es : List SEvent) (t u : Tree) (tag : Fin 256) (i : Nat) (different : u ≠ t) :
    leafData8 (es.map (retag11 t tag)) u i = none := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simpa [leafData8,retag11,different] using ih

theorem body_miss24 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (h i : Nat)
    (u : Tree) (different : u ≠ .C1) : leafData8 (bodyEvents3 x H d h) u i = none := by
  simp [leafData8,bodyEvents3,PModel.closed,List.findSome?_append,List.findSome?_map,
    findSome_flatMap9,PModel.leafEvent,PModel.nodeEvent,PModel.leaf,different]

theorem c2_miss24 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (h i : Nat)
    (u : Tree) (different : u ≠ .C2) : leafData8 (Semantic.tree x H d h) u i = none := by
  rw [← body_c2_events3]
  have hm (es : List SEvent) : leafData8 (es.map Semantic.c2Event) u i = none := by
    induction es with
    | nil => rfl
    | cons e es ih => cases e <;> simpa [leafData8,Semantic.c2Event,different] using ih
  exact hm _

/-- Selection of BOTH original trees and absence of folded leaves from an
ordered earlier history. Only no-hit conditions on the intervening non-tree
blocks occur; no assumed opening payload or field equation occurs. -/
theorem original_history24 (x : AspisRR.Public) (H : Hash) (d1 d2 : PModel.Input)
    (before between after : List SEvent) (i j : Nat)
    (b1 : leafData8 before .C1 i = none) (b2 : leafData8 before .C2 i = none)
    (bf : leafData8 before .folded j = none)
    (m2 : leafData8 between .C2 i = none) (mf : leafData8 between .folded j = none)
    (af : leafData8 after .folded j = none) (hi : i < 2^18) :
    let es := before ++ bodyEvents3 x H d1 18 ++ between ++ Semantic.tree x H d2 18 ++ after
    leafData8 es .C1 i = leafData8 (bodyEvents3 x H d1 18) .C1 i ∧
    leafData8 es .C2 i = leafData8 (Semantic.tree x H d2 18) .C2 i ∧
    leafData8 es .folded j = none := by
  dsimp only
  have h1 := body_leaf_readback8 x H d1 18 i (by simpa [PModel.width] using hi)
  have h2 := c2_retained_leaf11 x H d2 18 i (by simpa [PModel.width] using hi)
  have hall (a b : List SEvent) (t : Tree) (k : Nat) :
      leafData8 (a++b) t k = (leafData8 a t k).or (leafData8 b t k) := by
    simp only [leafData8,List.findSome?_append]
  simp only [List.append_assoc,hall,b1,b2,bf,m2,mf,af,h1,h2,
    body_miss24 x H d1 18 i .C2 (by decide),body_miss24 x H d1 18 j .folded (by decide),
    c2_miss24 x H d2 18 j .folded (by decide)]
  exact ⟨rfl,rfl,rfl⟩


/-- Source of every public challenge passed to the specification: the actual
received squeeze receipts, including the scanner's retained positions. -/
theorem challenge_receipt24 (sem : Semantic.Success) (sc : SumResult4) (circ : CircleResult4)
    (op : OpeningResult6) (pubc : PublicChallenges7)
    (attached : challenges7 sem sc circ op = some pubc) :
    ∃ (gb kb ab bb : Block5) (qr : QueryReceipt5) (rho : Block5),
      op.first[0]? = some gb ∧ op.first[1]? = some kb ∧ op.first[2]? = some ab ∧
      op.second = some bb ∧ op.queries = some qr ∧ op.rho = some rho ∧
      pubc = ⟨sem.lambda,sem.chi,sem.later,sc.cursor.alpha,circ.z0,circ.z1,
        gammaSample5 gb.squeezed,ordinarySample5 kb.squeezed,ordinarySample5 ab.squeezed,
        ordinarySample5 bb.squeezed,qr.outcome.positions,Semantic.sample rho.squeezed⟩ := by
  unfold challenges7 at attached
  cases hg : op.first[0]? with
  | none => simp [hg] at attached
  | some gb =>
    cases hk : op.first[1]? with
    | none => simp [hg,hk] at attached
    | some kb =>
      cases ha : op.first[2]? with
      | none => simp [hg,hk,ha] at attached
      | some ab =>
        cases hb : op.second with
        | none => simp [hg,hk,ha,hb] at attached
        | some bb =>
          cases hq : op.queries with
          | none => simp [hg,hk,ha,hb,hq] at attached
          | some qr =>
            cases hr : op.rho with
            | none => simp [hg,hk,ha,hb,hq,hr] at attached
            | some rho =>
              simp [hg,hk,ha,hb,hq,hr] at attached
              exact ⟨gb,kb,ab,bb,qr,rho,rfl,rfl,rfl,rfl,rfl,rfl,attached.symm⟩


/-- A successful opening's query receipt is accepted, so its 22-query table
comes from the successful scanner rather than an independent shape premise. -/
theorem opening_query_success24 {D : Type} (a : Arith5 D) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (v : Fin 256) (s : State) (attempt : Nat)
    (ctx : Context) (seed : State)
    (success : (closedOpening6 a m x H v s attempt ctx seed).cut = .success) :
    ∃ (qr : QueryReceipt5) (qs : List Nat) (selected : State),
      (closedOpening6 a m x H v s attempt ctx seed).queries = some qr ∧
      qr.outcome = .accepted qs selected ∧ qs.length = 22 := by
  unfold closedOpening6 at success ⊢
  try dsimp only at success ⊢
  split at success
  · simp_all [emptyOpening6]
  · simp_all only [ite_false]
    try dsimp only at success ⊢
    split at success
    · simp_all
    · try simp_all only
      try dsimp only at success ⊢
      split at success
      · simp_all
      · try simp_all only
        try dsimp only at success ⊢
        generalize hqr : queryAnswers5 H _ _ = qr at success ⊢
        cases hscan : qr.outcome with
        | exhausted qs => simp only [hscan] at success; cases success
        | accepted qs selected =>
          simp only [hscan]
          exact ⟨qr,qs,selected,rfl,hscan,
            scanPairs5_accepted_length qr.pairs [] qs qr.absorbed selected hscan⟩


/-- The published public's query list is the successful opening scanner's
actual 22-position table, with bounds at every decoder coordinate. -/
theorem published_queries24 {D : Type} (a : Arith5 D) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (v : Fin 256) (s : State) (attempt : Nat)
    (ctx : Context) (seed : State) (sem : Semantic.Success) (sc : SumResult4)
    (circ : CircleResult4) (pubc : PublicChallenges7)
    (success : (closedOpening6 a m x H v s attempt ctx seed).cut = .success)
    (attached : challenges7 sem sc circ (closedOpening6 a m x H v s attempt ctx seed) = some pubc) :
    pubc.queries.length = 22 ∧
    List.ofFn (fun i : Fin 22 => pubc.queries.getD i.val 0) = pubc.queries ∧
    ∀ i : Fin 22, pubc.queries.getD i.val 0 < 2^18 ∧ pubc.queries.getD i.val 0 / 4 < 2^16 := by
  obtain ⟨qr,qs,selected,hqr,hscan,hlen⟩ := opening_query_success24 a m x H v s attempt ctx seed success
  obtain ⟨gb,kb,ab,bb,qr',rho,hg,hk,ha,hb,hq,hr,hpublic⟩ :=
    challenge_receipt24 sem sc circ (closedOpening6 a m x H v s attempt ctx seed) pubc attached
  have hqeq : qr' = qr := Option.some.inj (hq.symm.trans hqr)
  subst qr'
  rw [hpublic]
  change qr.outcome.positions.length = 22 ∧
    List.ofFn (fun i : Fin 22 => qr.outcome.positions.getD i.val 0) = qr.outcome.positions ∧
    ∀ i : Fin 22, qr.outcome.positions.getD i.val 0 < 2^18 ∧ qr.outcome.positions.getD i.val 0 / 4 < 2^16
  rw [hscan]
  have ht := query_selection24 qr qs selected hscan
  exact ⟨hlen,ht.1,ht.2⟩


/-- The exact finite query chart consumed by valueT is the published list,
with automatic retained-tree bounds at all 22 decoder coordinates. -/
theorem challenge_queries24 {D : Type} (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (a : Arith5 D) (m : Material5) (x : AspisRR.Public) (H : Hash) (v : Fin 256)
    (s : State) (attempt : Nat) (ctx : Context) (seed : State) (sem : Semantic.Success)
    (sc : SumResult4) (circ : CircleResult4) (pubc : PublicChallenges7)
    (success : (closedOpening6 a m x H v s attempt ctx seed).cut = .success)
    (attached : challenges7 sem sc circ (closedOpening6 a m x H v s attempt ctx seed) = some pubc) :
    List.ofFn (challengeOf22 g rep ext queryPoint foldPoint pubc).queries = pubc.queries ∧
    ∀ i : Fin 22,
      (challengeOf22 g rep ext queryPoint foldPoint pubc).queries i < 2^18 ∧
      (challengeOf22 g rep ext queryPoint foldPoint pubc).queries i / 4 < 2^16 := by
  have hp := published_queries24 a m x H v s attempt ctx seed sem sc circ pubc success attached
  exact ⟨hp.2.1,hp.2.2⟩

end PTOP.ComposeArithmetic24P

#print axioms PTOP.ComposeArithmetic24P.leaf_append_left24
#print axioms PTOP.ComposeArithmetic24P.leaf_append_right24
#print axioms PTOP.ComposeArithmetic24P.fibrePoint24
#print axioms PTOP.ComposeArithmetic24P.circle_fibre24
#print axioms PTOP.ComposeArithmetic24P.decode_c24
#print axioms PTOP.ComposeArithmetic24P.c1Bytes24
#print axioms PTOP.ComposeArithmetic24P.c1_base_decode24
#print axioms PTOP.ComposeArithmetic24P.c1_d_decode24
#print axioms PTOP.ComposeArithmetic24P.c2Bytes24
#print axioms PTOP.ComposeArithmetic24P.c2_decode24
#print axioms PTOP.ComposeArithmetic24P.decode_d24
#print axioms PTOP.ComposeArithmetic24P.payload_append24
#print axioms PTOP.ComposeArithmetic24P.assemble_late24
#print axioms PTOP.ComposeArithmetic24P.assembled_openings24
#print axioms PTOP.ComposeArithmetic24P.gBlock24
#print axioms PTOP.ComposeArithmetic24P.qVector24
#print axioms PTOP.ComposeArithmetic24P.kBlock24
#print axioms PTOP.ComposeArithmetic24P.a0Block24
#print axioms PTOP.ComposeArithmetic24P.q1Vector24
#print axioms PTOP.ComposeArithmetic24P.w1Vector24
#print axioms PTOP.ComposeArithmetic24P.foldedInput24
#print axioms PTOP.ComposeArithmetic24P.a1Block24
#print axioms PTOP.ComposeArithmetic24P.finalVector24
#print axioms PTOP.ComposeArithmetic24P.queryReceipt24
#print axioms PTOP.ComposeArithmetic24P.opening_normal24
#print axioms PTOP.ComposeArithmetic24P.decode_claims24
#print axioms PTOP.ComposeArithmetic24P.full_ext24
#print axioms PTOP.ComposeArithmetic24P.decoded_full24
#print axioms PTOP.ComposeArithmetic24P.RecordBytes24
#print axioms PTOP.ComposeArithmetic24P.records_value_received24
#print axioms PTOP.ComposeArithmetic24P.late_callbacks24
#print axioms PTOP.ComposeArithmetic24P.records_value_c24
#print axioms PTOP.ComposeArithmetic24P.records_value_d24
#print axioms PTOP.ComposeArithmetic24P.PublishedBytesResult24
#print axioms PTOP.ComposeArithmetic24P.honestPublishedBytes24
#print axioms PTOP.ComposeArithmetic24P.honestPublishedBytes_eval24
#print axioms PTOP.ComposeArithmetic24P.expandWide24
#print axioms PTOP.ComposeArithmetic24P.storedPublication24
#print axioms PTOP.ComposeArithmetic24P.decodeStoredRecords24
#print axioms PTOP.ComposeArithmetic24P.PublishedBytesJoinResidual24
#print axioms PTOP.ComposeArithmetic24P.published_bytes_join24
#print axioms PTOP.ComposeArithmetic24P.published_parser_residual24
#print axioms PTOP.ComposeArithmetic24P.query_selection24
#print axioms PTOP.ComposeArithmetic24P.encoded_vector24
#print axioms PTOP.ComposeArithmetic24P.records_value_c_instance24
#print axioms PTOP.ComposeArithmetic24P.c1_payload24
#print axioms PTOP.ComposeArithmetic24P.c2_payload24
#print axioms PTOP.ComposeArithmetic24P.folded_payload24
#print axioms PTOP.ComposeArithmetic24P.records_value_d_instance24
#print axioms PTOP.ComposeArithmetic24P.assemble_early24
#print axioms PTOP.ComposeArithmetic24P.sumcheck_length24
#print axioms PTOP.ComposeArithmetic24P.records_value_ab24
#print axioms PTOP.ComposeArithmetic24P.published_bytes_record_eval24
#print axioms PTOP.ComposeArithmetic24P.postQuery_published24
#print axioms PTOP.ComposeArithmetic24P.finish_published24
#print axioms PTOP.ComposeArithmetic24P.call_receipt24
#print axioms PTOP.ComposeArithmetic24P.honest_receipt24
#print axioms PTOP.ComposeArithmetic24P.attempt_published24
#print axioms PTOP.ComposeArithmetic24P.records_value24
#print axioms PTOP.ComposeArithmetic24P.retag_miss24
#print axioms PTOP.ComposeArithmetic24P.body_miss24
#print axioms PTOP.ComposeArithmetic24P.c2_miss24
#print axioms PTOP.ComposeArithmetic24P.original_history24
#print axioms PTOP.ComposeArithmetic24P.challenge_receipt24
#print axioms PTOP.ComposeArithmetic24P.opening_query_success24
#print axioms PTOP.ComposeArithmetic24P.published_queries24
#print axioms PTOP.ComposeArithmetic24P.challenge_queries24
