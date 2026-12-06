import AspisPrivacyCertificate63_70gv
import AspisPrivacyCertificate63_70gy

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 PVSim.Causal.c2Code3 PVSim.Semantic.c2Input





open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP

open PTOP.ComposeReplayX PTOP.ComposeChallenge40P


open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic22P PTOP.ComposeSplit28P

/-- All twenty-seven actual semantic phase-zero inputs of the publishing
attempt are carried reads. Arithmetic payloads and original row slots are
joined internally to the publication before concluding address publicity. -/
theorem native_published_semantic_consumer_public70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub)
    (a : (Occurrence33 × Bytes) × State) (read_added : a ∈ nativeHistory68 s0 store x u)
    (row : Nat) (bound_added : row < 27)
    (site_added : callSite36s a.1.1 = (k.val,Site33.semantic row 0)) :
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a.1.2 := by
  by_cases prefix_added : row < 15
  · exact native_published_prefix_consumer_public70 s0 store publish0 x u guard_added c2width_added
      k pub published_added a read_added row prefix_added site_added
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  let tc := nativeReader62 (nativeHistory68 s0 store x u) k.val
  let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
  obtain ⟨precheck,target,reached,⟨stage⟩⟩ := native_published_stage63 s store H k.val pub published_added
  have valid := native_ordinals68 s store (cut38 store) (fun j => u (.inl j))
    (fun _ => x (anchor57 s0 store)) guard_added precheck c2width_added a read_added
  have coordinate : a.1.1 = (k.val,transcriptCoordinateX (1+3*row)) :=
    Prod.ext (congrArg (fun st : Nat × Site33 => st.1) site_added)
      (semantic_absorb_site_coordinate70 a.1.1.2.1 a.1.1.2.2 row valid bound_added (congrArg Prod.snd site_added))
  have coordinate' : a.1.1 = (k.val,Block33.arithmetic,3*(row-15)) := by
    simpa only [transcriptCoordinateX,if_neg (by omega : 1+3*row ≠ 0),
      if_pos (by omega : 1+3*row ≤ 81),show (1+3*row-1)/3=row by omega,
      show (1+3*row-1)%3=0 by omega,if_neg prefix_added,Nat.add_zero] using coordinate
  have finish (j : Nat) (jb : j < 12) (z : Row4)
      (seen : (stage.sc.rows ++ stage.circ.rows)[j]? = some z)
      (payload : semanticPayload10 g (15+j) = (z.tag,z.payload)) (index : 15+j=row) :
      ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a.1.2 := by
    let e := rowSlotRead36s s.publicInput z (⟨0,by omega⟩ : Fin 3)
    have slot : (nativeAfterBlock36s H s k.val target .arithmetic)[3*j]? = some e := by
      change (sourceArithmetic36s H s k.val target).1[3*j]? = some e
      rw [stage_arithmetic_rowsX H s k.val target pub stage]
      have count := List.getElem?_eq_some_iff.mp seen |>.1
      have hit : (stage.sc.rows ++ stage.circ.rows)[j]'count = z :=
        Option.some.inj ((List.getElem?_eq_getElem count).symm.trans seen)
      rw [show 3*j=3*j+0 by omega,flatmap_fixed_slot36s _ 3 (fun _ => rfl) _ j 0 count (by omega),hit]
      exact row_slot_read36s s.publicInput z (⟨0,by omega⟩ : Fin 3)
    have coord : a.1.1 = (k.val,Block33.arithmetic,3*j) := by
      simpa only [← index,Nat.add_sub_cancel_left] using coordinate'
    have original := native_slot63 H s store precheck k.val target reached .arithmetic (Or.inr (Or.inl rfl))
      (3*j) e slot
    have same := label_eq_of_nodup62 (fun b => b.1.1) _
      (eval_roles_nodup33 _ _ (guarded_range33 s store).2) a
      (((k.val,Block33.arithmetic,3*j),e.1),e.2) read_added original coord
    have inner : e ∈ (semanticRow10 g (15+j)).reads s0.publicInput := by
      change e ∈ (semanticRow10 g (15+j)).reads s.publicInput
      have reads := native_arithmetic_reads63 H s store precheck k.val target reached pub stage j jb z seen payload
      change (semanticRow10 g (15+j)).reads s.publicInput = z.reads s.publicInput at reads
      rw [reads]
      exact List.mem_of_getElem? (row_slot_read36s s.publicInput z (⟨0,by omega⟩ : Fin 3))
    have member : e ∈ transcriptReads10 s0.publicInput g := by
      have rows : e ∈ (List.range 27).flatMap (fun r => (semanticRow10 g r).reads s0.publicInput) :=
        List.mem_flatMap.mpr ⟨15+j,List.mem_range.mpr (by omega),inner⟩
      simp only [transcriptReads10,List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rows))))
    rw [congrArg (fun b => b.1.2) same]
    apply published_replay_not_hidden70 s0 store publish0 x u k pub published_added e
    change e ∈ transcriptLogX s0.publicInput pub tc ++ _ ++ _ ++ _
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
  by_cases round : row < 25
  · let i : Fin 10 := ⟨row-15,by omega⟩
    obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k.val target)
      (attemptData7 (backbone21 s).data k.val target) stage.ready stage.sem stage.sc stage.circ
      stage.accepted stage.semantic stage.body_cut stage.sumcheck stage.circle
    have len : stage.sc.rows.length = 10 := by
      have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
      simpa only [cut,sumCount4] using count
    have ib : i.val < stage.sc.rows.length := by omega
    let z := stage.sc.rows[i.val]'ib
    have seen : stage.sc.rows[i.val]? = some z := List.getElem?_eq_getElem ib
    have allseen : (stage.sc.rows ++ stage.circ.rows)[i.val]? = some z := by
      rw [List.getElem?_append_left ib]
      exact seen
    have shapes := sumcheck_row_shapes35 _ _ _ _ _ _ _ _ _ path z (List.mem_of_getElem? seen)
    have tag : z.tag = 2 := shapes.2.2.1
    have pp := published_round_payloadX H s k.val target pub stage i
    rw [seen] at pp
    simp only [Option.map_some, Option.getD_some] at pp
    have pay : g.payload10 (15+i.val) = z.payload := by
      have pred : (fun p : PublishedRecord8 => decide (p.row = 15+i.val)) = (fun p => p.row == 15+i.val) := by
        funext p
        by_cases eq : p.row = 15+i.val <;> simp [eq]
      change ((pub.records.find? (fun p => decide (p.row = 15+i.val))).map PublishedRecord8.payload).getD [] = _
      rw [pred]
      exact pp
    have payload : semanticPayload10 g (15+i.val) = (z.tag,z.payload) := by
      simp only [semanticPayload10, show 15+i.val ≠ 2 by omega, if_false,
        show 15+i.val ≠ 14 by omega, show 15 ≤ 15+i.val ∧ 15+i.val ≤ 24 by omega, if_true, tag, pay, true_and]
    exact finish i.val (by omega) z allseen payload (by dsimp [i]; omega)
  · let i : Fin 2 := ⟨row-25,by omega⟩
    obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k.val target)
      (attemptData7 (backbone21 s).data k.val target) stage.ready stage.sem stage.sc stage.circ
      stage.accepted stage.semantic stage.body_cut stage.sumcheck stage.circle
    have len : stage.sc.rows.length = 10 := by
      have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
      simpa only [cut,sumCount4] using count
    have rows := congrArg CircleResult4.rows hcirc
    rw [circleCode_eval] at rows
    have clen : stage.circ.rows.length = 2 := by rw [rows]; rfl
    have ib : i.val < stage.circ.rows.length := by omega
    let z := stage.circ.rows[i.val]'ib
    have seen : stage.circ.rows[i.val]? = some z := List.getElem?_eq_getElem ib
    have allseen : (stage.sc.rows ++ stage.circ.rows)[10+i.val]? = some z := by
      rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
      exact seen
    have tag : z.tag = if i.val = 0 then 4 else 5 := by
      have tags : stage.circ.rows.map Row4.tag = [4,5] := by rw [rows]; rfl
      have hit := congrArg (fun l : List (Fin 256) => l[i.val]?) tags
      rw [List.getElem?_map, seen] at hit
      by_cases iz : i.val = 0
      · simpa only [iz,List.getElem?_cons_zero,Option.map_some,Option.some.injEq,ite_true] using hit
      · have io : i.val = 1 := by omega
        simpa only [io,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.some.injEq,
          show ¬(1:Nat)=0 by decide,ite_false] using hit
    have pp := published_circle_payloadX H s k.val target pub stage i
    rw [seen] at pp
    simp only [Option.map_some, Option.getD_some] at pp
    have pay : g.payload10 (25+i.val) = z.payload := by
      have pred : (fun p : PublishedRecord8 => decide (p.row = 25+i.val)) = (fun p => p.row == 25+i.val) := by
        funext p
        by_cases eq : p.row = 25+i.val <;> simp [eq]
      change ((pub.records.find? (fun p => decide (p.row = 25+i.val))).map PublishedRecord8.payload).getD [] = _
      rw [pred]
      exact pp
    have payload : semanticPayload10 g (15+(10+i.val)) = (z.tag,z.payload) := by
      have index : 15+(10+i.val)=25+i.val := by omega
      rw [index]
      by_cases iz : i.val = 0
      · have pay25 : g.payload10 25 = z.payload := by simpa only [iz,Nat.add_zero] using pay
        have tag4 : z.tag = 4 := by simpa only [iz,ite_true] using tag
        simp only [iz,Nat.add_zero]
        norm_num only [semanticPayload10]
        exact Prod.ext tag4.symm pay25
      · have io : i.val = 1 := by omega
        have pay26 : g.payload10 26 = z.payload := by simpa only [io] using pay
        have tag5 : z.tag = 5 := by simpa only [io,show ¬(1:Nat)=0 by decide,ite_false] using tag
        rw [io]
        norm_num only [semanticPayload10]
        exact Prod.ext tag5.symm pay26
    exact finish (10+i.val) (by omega) z allseen payload (by dsimp [i]; omega)

#print axioms native_published_semantic_consumer_public70
/-- Every arithmetic operand window containing an original prefix advance
is row15 phase zero of the same attempt, with row14 as its producer. -/
theorem semantic_advance_arith_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i : Nat) (bound_added : i < p.cap) (prefix_added : i < 15)
    (q : ArithPoint36s (sourceHash35 s store cut u sigma) s store)
    (window_added : sourceHash35 s store cut u sigma
      (advanceInput (sourceHash35 s store cut u sigma (semanticAbsorb36s p i))) ∈
      windows56 s.publicInput.pubBytes.length (arithPointAddress36s q)) :
    p.attempt = q.attempt ∧ q.row = 0 ∧ i = 14 ∧ q.phase.val = 0 := by
  let H := sourceHash35 s store cut u sigma
  let point : TranscriptPoint70 H s store (sourceWhole35 s store cut u sigma) :=
    ⟨advanceInput (H (semanticAbsorb36s p i)),.advance,trivial,advance_shape35 _ _,(p.reads.2 i bound_added).2⟩
  have member := List.mem_of_getElem? q.seen
  have answers := row_chain_answers35 s.publicInput H 15 _ _
    (arithmetic_rows_chain35 H s q.attempt q.target q.pre) q.z member
  have shape := arith_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape] at window_added
  unfold arithPointKind36s at window_added
  rw [winOff_rawPhase56 _ _ (winOff_semanticKind56 _ _) q.phase] at window_added
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton] at window_added
  have zero : q.phase.val = 0 := by
    by_contra nonzero
    have bounds := arithmetic_rows_bounds35 H s q.attempt q.target q.pre q.z member
    have width := arithmetic_rows_width36s H s q.attempt q.target q.pre q.z member
    have exclude := transcript_other_answer_ne70 s store cut u sigma guard_added safe_added point _
      (source_arithmetic_rows_domain35 s store cut u sigma precheck_added q.attempt q.target q.reached q.pre q.z member).1
      (semanticKind35 q.z.row) (by change semanticKind35 q.z.row ≠ .advance; unfold semanticKind35; split_ifs <;> decide)
      (semantic_shape35 _ _ _ _ _ bounds.2 width)
    have value : H (transcriptPointAddress70 point) = q.z.absorbed := by
      by_cases one : q.phase.val = 1
      · simpa only [H,point,transcriptPointAddress70,arithPointAddress36s,rowSlotRead36s,if_neg nonzero,if_pos one,squeeze_state_read56] using window_added
      · simpa only [H,point,transcriptPointAddress70,arithPointAddress36s,rowSlotRead36s,if_neg nonzero,if_neg one,advance_state_read56] using window_added
    exact exclude (value.trans answers.1)
  have value : H (advanceInput (H (semanticAbsorb36s p i))) = q.z.before := by
    simpa only [H,point,transcriptPointAddress70,arithPointAddress36s,rowSlotRead36s,if_pos zero,semantic_state_read56] using window_added
  have keys := semantic_advance_arith_before70 s store cut u sigma guard_added precheck_added safe_added p i
    bound_added prefix_added q value
  exact ⟨keys.1,keys.2.1,keys.2.2,zero⟩

#print axioms semantic_advance_arith_consumer70

end PTOP.AspisPrivacyCertificate62

#print axioms PTOP.AspisPrivacyCertificate62.semantic_absorb_coordinate_site70
#print axioms PTOP.AspisPrivacyCertificate62.semantic_absorb_site_coordinate70
#print axioms PTOP.AspisPrivacyCertificate62.native_published_prefix_consumer_public70
#print axioms PTOP.AspisPrivacyCertificate62.arithmetic_entry_rail70
#print axioms PTOP.AspisPrivacyCertificate62.semantic_advance_arith_entry70
#print axioms PTOP.AspisPrivacyCertificate62.semantic_advance_arith_before70
