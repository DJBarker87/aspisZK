import AspisPrivacyCertificate63_70jh
import AspisPrivacyCertificate63_70iu
import AspisPrivacyCertificate63_70jk
import AspisPrivacyCertificate63_70ci
import AspisPrivacyCertificate63_70cp
import AspisPrivacyCertificate63_70cl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeFactor38P PTOP.ComposeWidths35P PTOP.ComposeReadback49cP
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P
open PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P PTOP.ComposeObligations26P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P PTOP.ComposeReadback47P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false
attribute [local irreducible] sim62 guarded33 site33 PVSim.Causal.c2Code3 PVSim.Semantic.c2Input

/-- Literal original source-slot attachment for the ENTIRE chronological
chain. All family calculations stay inside this one lemma. No Good, stability,
nonselection, cross-run equality or construction premise occurs. -/
theorem native_published_chain_slots70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    let g : GamePublication := ⟨pub,transcriptAnswersX
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∀ t : Fin 115,
      (nativeAfterBlock36s H s k target (transcriptCoordinateX t.val).1)[(transcriptCoordinateX t.val).2]? =
        some (transcriptChainAddress70 s.publicInput g t,g.answer10 t.val) := by
  intro g
  have roundRows (i : Fin 10) : ∃ z : Row4,
      (stage_added.sc.rows ++ stage_added.circ.rows)[i.val]? = some z ∧
      (semanticRow10 g (15+i.val)).reads s.publicInput = z.reads s.publicInput := by
    obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) stage_added.ready stage_added.sem stage_added.sc stage_added.circ
      stage_added.accepted stage_added.semantic stage_added.body_cut stage_added.sumcheck stage_added.circle
    have len : stage_added.sc.rows.length = 10 := by
      have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
      simpa only [cut,sumCount4] using count
    have ib : i.val < stage_added.sc.rows.length := by omega
    let z := stage_added.sc.rows[i.val]'ib
    have seen : stage_added.sc.rows[i.val]? = some z := List.getElem?_eq_getElem ib
    have allseen : (stage_added.sc.rows ++ stage_added.circ.rows)[i.val]? = some z := by
      rw [List.getElem?_append_left ib]
      exact seen
    have shapes := sumcheck_row_shapes35 _ _ _ _ _ _ _ _ _ path z (List.mem_of_getElem? seen)
    have tag : z.tag = 2 := shapes.2.2.1
    have pp := published_round_payloadX H s k target pub stage_added i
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
    exact ⟨z,allseen,native_arithmetic_reads63 H s store precheck_added k target reached_added pub stage_added i.val (by omega) z allseen payload⟩
  have circleRows (i : Fin 2) : ∃ z : Row4,
      (stage_added.sc.rows ++ stage_added.circ.rows)[10+i.val]? = some z ∧
      (semanticRow10 g (25+i.val)).reads s.publicInput = z.reads s.publicInput := by
    obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) stage_added.ready stage_added.sem stage_added.sc stage_added.circ
      stage_added.accepted stage_added.semantic stage_added.body_cut stage_added.sumcheck stage_added.circle
    have len : stage_added.sc.rows.length = 10 := by
      have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
      simpa only [cut,sumCount4] using count
    have rows := congrArg CircleResult4.rows hcirc
    rw [circleCode_eval] at rows
    have clen : stage_added.circ.rows.length = 2 := by rw [rows]; rfl
    have ib : i.val < stage_added.circ.rows.length := by omega
    let z := stage_added.circ.rows[i.val]'ib
    have seen : stage_added.circ.rows[i.val]? = some z := List.getElem?_eq_getElem ib
    have allseen : (stage_added.sc.rows ++ stage_added.circ.rows)[10+i.val]? = some z := by
      rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
      exact seen
    have tag : z.tag = if i.val = 0 then 4 else 5 := by
      have tags : stage_added.circ.rows.map Row4.tag = [4,5] := by rw [rows]; rfl
      have hit := congrArg (fun l : List (Fin 256) => l[i.val]?) tags
      rw [List.getElem?_map, seen] at hit
      fin_cases i <;> simpa using hit
    have pp := published_circle_payloadX H s k target pub stage_added i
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
      fin_cases i <;> simp_all [semanticPayload10]
    have index : 15+(10+i.val) = 25+i.val := by omega
    exact ⟨z,allseen,by simpa only [index] using native_arithmetic_reads63 H s store precheck_added k target reached_added pub stage_added (10+i.val) (by omega) z allseen payload⟩
  have firstSlots (i : Fin 3) (ph : Fin 3) :
      (nativeAfterBlock36s H s k target .opening)[1+3*i.val+ph.val]? =
        ((openingRow10 g (27+i.val)).reads)[ph.val]? := by
    obtain ⟨b0,b1,b2,start,first,facts⟩ := native_opening_first_answers63 H s store precheck_added k target reached_added pub stage_added
    let b := if i.val = 0 then b0 else if i.val = 1 then b1 else b2
    have f := facts i
    change b.row = 27+i.val ∧ g.payload10 (27+i.val) = b.payload ∧
      b.before = g.answer10 (82+3*i.val) ∧ b.absorbed = g.answer10 (83+3*i.val) ∧
      b.squeezed = g.answer10 (84+3*i.val) ∧ b.advanced = g.answer10 (85+3*i.val) at f
    have e0 : (if 27+i.val = 27 then 82 else 3*(27+i.val)+1) = 82+3*i.val := by
      fin_cases i <;> decide
    have e1 : 3*(27+i.val)+2 = 83+3*i.val := by omega
    have e2 : 3*(27+i.val)+3 = 84+3*i.val := by omega
    have e3 : 3*(27+i.val)+4 = 85+3*i.val := by omega
    have equal : (openingRow10 g (27+i.val)).reads = b.reads := by
      simp only [openingRow10,Block5.reads,e0,e1,e2,e3, ← f.2.1,
        ← f.2.2.1, ← f.2.2.2.1, ← f.2.2.2.2.1, ← f.2.2.2.2.2]
      rw [f.1]
    rw [equal]
    change (sourceOpening36s H s k target).1[_]? = _
    rw [stage_opening_readsX H s k target pub stage_added]
    simp only [OpeningResult6.reads,start,first,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.cons_append]
    fin_cases i <;> fin_cases ph <;> rfl
  have thirtySlots (ph : Fin 3) :
      (nativeAfterBlock36s H s k target .opening)[B40+9+ph.val]? =
        ((openingRow10 g 30).reads)[ph.val]? := by
    have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
    obtain ⟨b0,b1,b2,b3,start,first,salts,tree,second,row,before,payload⟩ :=
      opening_thirty_blockX H s k target pub stage_added variant
    obtain ⟨c0,c1,c2,st0,first',facts⟩ := native_opening_first_answers63 H s store precheck_added k target reached_added pub stage_added
    have eqs := first.symm.trans first'
    have eq2 : b2 = c2 := by
      have h := congrArg (fun l : List Block5 => l[2]?) eqs
      simpa using h
    have c2facts := facts ⟨2,by omega⟩
    change c2.row = 29 ∧ g.payload10 29 = c2.payload ∧ c2.before = g.answer10 88 ∧
      c2.absorbed = g.answer10 89 ∧ c2.squeezed = g.answer10 90 ∧ c2.advanced = g.answer10 91 at c2facts
    have hbefore : b3.before = g.answer10 91 := before.trans (eq2 ▸ c2facts.2.2.2.2.2)
    have pay : g.payload10 30 = b3.payload := by
      have pred : (fun p : PublishedRecord8 => decide (p.row = 30)) = (fun p => p.row == 30) := by
        funext p; by_cases eq : p.row = 30 <;> simp [eq]
      change ((pub.records.find? (fun p => decide (p.row = 30))).map PublishedRecord8.payload).getD [] = _
      rw [pred]
      exact payload
    have firstLen : stage_added.op.first.length = 3 := by rw [first]; rfl
    have vals : ∀ p : Fin 3, ∃ e : Bytes × State, b3.reads[p.val]? = some e ∧ e.2 = g.answer10 (92+p.val) := by
      intro p
      obtain ⟨e,read,ans,_⟩ := native_opening_thirty_phase63 H s store precheck_added k target reached_added pub stage_added b3 start firstLen salts tree second p
      exact ⟨e,read,ans⟩
    obtain ⟨e0,r0,v0⟩ := vals ⟨0,by omega⟩
    obtain ⟨e1,r1,v1⟩ := vals ⟨1,by omega⟩
    obtain ⟨e2,r2,v2⟩ := vals ⟨2,by omega⟩
    have x0 := congrArg (Option.map Prod.snd) r0
    have x1 := congrArg (Option.map Prod.snd) r1
    have x2 := congrArg (Option.map Prod.snd) r2
    simp only [Block5.reads,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.some.injEq] at x0 x1 x2
    have absorbed : b3.absorbed = g.answer10 92 := by simpa [Block5.reads] using x0.trans v0
    have squeezed : b3.squeezed = g.answer10 93 := by simpa [Block5.reads] using x1.trans v1
    have advanced : b3.advanced = g.answer10 94 := by simpa [Block5.reads] using x2.trans v2
    have equal : (openingRow10 g 30).reads = b3.reads := by
      simp only [openingRow10,Block5.reads,show (30:Nat) ≠ 27 by omega,if_false,
        ← hbefore, ← pay, ← absorbed, ← squeezed, ← advanced, row]
    rw [equal]
    exact opening_thirty_slotX H s k target pub stage_added b3 start firstLen salts tree second ph
  have rhoSlots (ph : Fin 3) :
      (nativeAfterBlock36s H s k target .opening)[B40+29+ph.val]? =
        ((rhoRow10 g).reads)[ph.val]? := by
    have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
    obtain ⟨b,qr,start,first,salts,tree,second,query,before,pairs,qlen,payload,accepted⟩ :=
      opening_query_receiptX H s k target pub stage_added variant
    obtain ⟨rho,hrho,row,pay,hbefore⟩ := native_stage_rho63 H s store precheck_added k target reached_added pub stage_added
    have vals : ∀ p : Fin 3, ∃ e : Bytes × State, rho.reads[p.val]? = some e ∧ e.2 = g.answer10 (112+p.val) := by
      intro p
      obtain ⟨e,rd,ans,_⟩ := native_rho_phase63 H s store precheck_added k target reached_added pub stage_added b qr rho start first salts tree second query qlen hrho p
      exact ⟨e,rd,ans⟩
    obtain ⟨e0,r0,v0⟩ := vals ⟨0,by omega⟩
    obtain ⟨e1,r1,v1⟩ := vals ⟨1,by omega⟩
    obtain ⟨e2,r2,v2⟩ := vals ⟨2,by omega⟩
    have x0 := congrArg (Option.map Prod.snd) r0
    have x1 := congrArg (Option.map Prod.snd) r1
    have x2 := congrArg (Option.map Prod.snd) r2
    simp only [Block5.reads,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.some.injEq] at x0 x1 x2
    have absorbed : rho.absorbed = g.answer10 112 := by simpa using x0.trans v0
    have squeezed : rho.squeezed = g.answer10 113 := by simpa using x1.trans v1
    have advanced : rho.advanced = g.answer10 114 := by simpa using x2.trans v2
    change rho.before = (match (scanner10 g).outcome with | .accepted _ state => state | .exhausted _ => zero) at hbefore
    have equal : (rhoRow10 g).reads = rho.reads := by
      simp only [rhoRow10,Block5.reads, ← pay, ← absorbed, ← squeezed, ← advanced, row]
      cases hs : (scanner10 g).outcome <;> simp only [hs] at hbefore ⊢ <;> rw [hbefore]
    rw [equal]
    exact opening_rho_slotX H s k target pub stage_added b qr rho start first salts tree second query qlen hrho ph
  have querySlots (n : Nat) (hn : n < 17) :
      (nativeAfterBlock36s H s k target .opening)[B40+12+n]? = ((scanner10 g).reads)[n]? := by
    have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
    obtain ⟨b,qr,start,first,salts,tree,second,query,before,pairs,qlen,payload,accepted⟩ :=
      opening_query_receiptX H s k target pub stage_added variant
    have scanner := native_scanner_receipt63 H s store precheck_added k target reached_added pub stage_added
    have eq : qr = scanner10 g := Option.some.inj (query.symm.trans scanner)
    rw [← eq]
    exact opening_query_slotX H s k target pub stage_added b qr start first salts tree second query n (by omega)
  have prefixSlots (row : Nat) (hr : row < 15) (ph : Fin 3) :
      (nativeAfterBlock36s H s k target .prefixTranscript)[posPrefix40 row ph.val]? =
        ((semanticRow10 g row).reads s.publicInput)[ph.val]? := by
    let d := attemptData7 (backbone21 s).data k target
    let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) stage_added.ready stage_added.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))) 18)).2.1
    let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady stage_added.ready) stage_added.sem.helper)
    let root := startAddrX H s k target stage_added.ready
    rw [prefix_rail_readbackX s.publicInput H root messages g
      (native_start_value63 H s store precheck_added k target reached_added pub stage_added)
      (native_prefix_answers63 H s store precheck_added k target reached_added pub stage_added)
      (semantic_prefix_payloadsX H s k target pub stage_added (transcriptAnswersX
        (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k))) row hr ph]
    change (sourceTranscript36s H s k target).1[_]? = _
    by_cases early : row < 2
    · have ae (r0 : Fin 2) (p0 : Fin 3) :
          earlyAddrX H s k target stage_added.ready r0.val p0 = semanticRowAddress36s H root messages r0.val p0 := by
        fin_cases r0 <;> fin_cases p0 <;> rfl
      have addr := ae (⟨row,early⟩ : Fin 2) ph
      have slot := prefix_early_slotX H s k target stage_added.ready stage_added.accepted ⟨row,early⟩ ph
      rw [addr] at slot
      simpa only [posPrefix40,if_pos early] using slot
    · have slot := semantic_later_slotsX H s k target pub stage_added (row-2) (by omega) ph
      rw [show 2+(row-2)=row by omega] at slot
      simpa only [posPrefix40,if_neg early] using slot
  have arithmeticSlots (j : Nat) (hj : j < 12) (ph : Fin 3) :
      (nativeAfterBlock36s H s k target .arithmetic)[3*j+ph.val]? =
        ((semanticRow10 g (15+j)).reads s.publicInput)[ph.val]? := by
    have row : ∃ z : Row4, (stage_added.sc.rows ++ stage_added.circ.rows)[j]? = some z ∧
        (semanticRow10 g (15+j)).reads s.publicInput = z.reads s.publicInput := by
      by_cases small : j < 10
      · exact roundRows ⟨j,small⟩
      · have rr := circleRows ⟨j-10,by omega⟩
        simpa only [show 10+(j-10)=j by omega,show 25+(j-10)=15+j by omega] using rr
    obtain ⟨z,seen,equal⟩ := row
    have bound := (List.getElem?_eq_some_iff.mp seen).1
    have hit : (stage_added.sc.rows ++ stage_added.circ.rows)[j] = z :=
      Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans seen)
    rw [equal]
    change (sourceArithmetic36s H s k target).1[_]? = _
    rw [stage_arithmetic_rowsX H s k target pub stage_added,
      flatmap_fixed_slot36s _ 3 (fun _ => rfl) _ j ph.val bound ph.isLt,hit]
  intro t
  rw [← transcript_chain_read_form70]
  have tb := t.isLt
  by_cases zero : t.val = 0
  · have slot := prefix_start_slotX H s k target stage_added.ready stage_added.accepted
    have root : pub.roots.1 = PModel.foldRow s.publicInput H
        (input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready) 18 0 := by
      have p := congrArg (fun p : Publication => p.roots.1) stage_added.publication
      exact p.trans (c1_events47 H s k target pub stage_added).1
    have start := native_start_value63 H s store precheck_added k target reached_added pub stage_added
    change g.answer10 0 = _ at start
    simp only [transcriptCoordinateX,transcriptChainRead70,if_pos zero,Prod.fst,Prod.snd]
    change (sourceTranscript36s H s k target).1[2*2^18-1]? = _
    have index : 2*2^18-1 = PModel.offset 18 19 := by have := height18_count36s; omega
    rw [index,root,start]
    exact slot
  by_cases semantic : t.val ≤ 81
  · let r := (t.val-1)/3
    let ph : Fin 3 := ⟨(t.val-1)%3,by omega⟩
    simp only [transcriptCoordinateX,transcriptChainRead70,if_neg zero,if_pos semantic]
    change (nativeAfterBlock36s H s k target (if r < 15 then (Block33.prefixTranscript,posPrefix40 r ph.val)
      else (Block33.arithmetic,3*(r-15)+ph.val)).1)[(if r < 15 then (Block33.prefixTranscript,posPrefix40 r ph.val)
      else (Block33.arithmetic,3*(r-15)+ph.val)).2]? = ((semanticRow10 g r).reads s.publicInput)[ph.val]?
    by_cases early : r < 15
    · simpa only [if_pos early] using prefixSlots r early ph
    · have slots := arithmeticSlots (r-15) (by dsimp [r] at *; omega) ph
      rw [show 15+(r-15)=r by omega] at slots
      simpa only [if_neg early] using slots
  by_cases start : t.val = 82
  · have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
    obtain ⟨b0,b1,b2,st,first,rest⟩ := opening_first_blocksX H s k target pub stage_added variant
    have slot : (sourceOpening36s H s k target).1[0]? =
        some ((OpeningFrame5.start 2 stage_added.circ.state).address,H (OpeningFrame5.start 2 stage_added.circ.state).address) := by
      rw [stage_opening_readsX H s k target pub stage_added]
      simp only [OpeningResult6.reads,st,List.cons_append,List.getElem?_cons_zero]
    have value := (native_opening_start63 H s store precheck_added k target reached_added pub stage_added).1
    have final := native_arithmetic_final63 H s store precheck_added k target reached_added pub stage_added
    change g.answer10 82 = _ at value
    change g.answer10 81 = _ at final
    simp only [transcriptCoordinateX,transcriptChainRead70,if_neg zero,if_neg semantic,if_pos start,Prod.fst,Prod.snd,value,final]
    exact slot
  by_cases opening : t.val ≤ 94
  · let j := (t.val-83)/3
    let ph : Fin 3 := ⟨(t.val-83)%3,by omega⟩
    have lower : 83 ≤ t.val := by omega
    have jb : j < 4 := by dsimp [j]; omega
    simp only [transcriptCoordinateX,transcriptChainRead70,if_neg zero,if_neg semantic,if_neg start,if_pos opening]
    by_cases early : j < 3
    · have small : t.val-83 < 9 := by dsimp [j] at early; omega
      simp only [if_pos small,Prod.fst,Prod.snd]
      rw [show 1+(t.val-83)=1+3*j+ph.val by dsimp [j,ph]; omega]
      change (nativeAfterBlock36s H s k target .opening)[1+3*j+ph.val]? =
        ((openingRow10 g (j+27)).reads)[ph.val]?
      rw [Nat.add_comm j 27]
      exact firstSlots ⟨j,early⟩ ph
    · have large : ¬t.val-83 < 9 := by dsimp [j] at early; omega
      have jj : j = 3 := by omega
      simp only [if_neg large,Prod.fst,Prod.snd]
      rw [show t.val-83-9=ph.val by dsimp [j,ph] at *; omega]
      change (nativeAfterBlock36s H s k target .opening)[B40+9+ph.val]? =
        ((openingRow10 g (j+27)).reads)[ph.val]?
      rw [jj]
      exact thirtySlots ph
  by_cases query : t.val ≤ 111
  · have lower : 95 ≤ t.val := by omega
    have coord : transcriptCoordinateX t.val = (.opening,B40+12+(t.val-95)) := by
      simp only [transcriptCoordinateX,if_neg zero,if_neg semantic,if_neg start,if_neg opening]
      split_ifs <;> congr 1 <;> omega
    rw [coord]
    simp only [transcriptChainRead70,if_neg zero,if_neg semantic,if_neg start,if_neg opening,if_pos query]
    exact querySlots (t.val-95) (by omega)
  · simp only [transcriptCoordinateX,transcriptChainRead70,if_neg zero,if_neg semantic,if_neg start,if_neg opening,
      if_neg (by omega : t.val ≠ 95),if_neg query,Prod.fst,Prod.snd]
    exact rhoSlots ⟨t.val-112,by omega⟩

#print axioms native_published_chain_slots70
end PTOP.AspisPrivacyCertificate62
