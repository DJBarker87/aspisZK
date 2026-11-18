import AspisRR98CutOrigins

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round98
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace Round77 Round51
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable
theorem query_squeeze_read (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase (pf 31) = .payload b) (d : Nat) (hd : d < 8) :
    let a := Fixed.challengeInput (queryState D H x pf b d)
    (a,H a) ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf 31).toProgram).1 := by
  intro a
  apply pair_of_read
  have chain : (LiteralByteProtocol.protocol D).chain H x pf 31 =
      LiteralByteSampler.samp 31 ((LiteralByteProtocol.protocol D).transcript H x pf 31) (pf 31) := rfl
  rw [chain,sampler_erased 31 _ _ b shape,LiteralByteSampler.eval_eq]
  simp only [mapView,List.map_map,Function.comp_def]
  unfold LiteralTranscript.samp
  simp only [LiteralTranscript.erase]
  rw [UnifiedSampler.row_query]
  let P := LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H x pf 31)
  let ab := UnifiedSampler.absorb SelectedTranscriptParams.params 31 P b
  have pair := (QuerySamplerBridge.reads_pairs SelectedTranscriptParams.params
    (fun a => H a.toBytes) ab (UnifiedSampler.liftQuery (Cv := LiteralTranscript.E)) d hd).1
  obtain ⟨av,mem,eq⟩ := List.mem_map.mp pair
  refine List.mem_map.mpr ⟨av,mem,?_⟩
  change av.1.toBytes = a
  rw [eq,squeezeA,Addr.toBytes_ofBytes]
  simp only [ab,P,OraclePortFrameShapesC6.absorb_bytes]
  rfl


/-- Same-candidate first-definition attachment, with replay transported back
to the actual interpreter's cut list. The root frame precedes that definition. -/
theorem candidate_first_decoder (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    let J := Round56.oracle z
    (eval H (erase T)).2.2 = true →
    Round56.Candidate D z p q kind k v →
    firstReads emptyTable z.1 ≤ Q → ¬ Round56.Collision iv Q z →
    ∃ (i : Nat) (f : Round72.QueryCut), (Round72.cuts H T [] [])[i]? = some f ∧
      f.address = actualQueryInput D J z.2.1.1.forgery 0 ∧
      f.beforeLog.length = i ∧
      (∀ j, j < i → ∀ value, z.1[j]? ≠ some (f.address,value)) ∧
      decodeRoot f.beforeLog f.address kind = some (committedRoot p kind) ∧
      ∃ frame, Read z.1 frame ∧
        inputRoot frame = some (committedRoot p kind,kind) ∧
        firstIdx frame z.1 < firstIdx f.address z.1 := by
  intro T z J accepted candidate budget noCollision
  have sameRun : run J T = z := Round37.replay_run T H
  have proj := run_projection J T
  rw [sameRun] at proj
  let P := erase G
  let F := forgeryProgram P
  have full : AspisR33.Run.run40 D F J = (z.1,(z.2.1.1.forgery,z.2.1.2)) := by
    rw [AspisRR.Round51.accepted_projection]
    rw [← erase_experiment]
    exact congrArg (fun r => (r.1,(r.2.1.forgery,r.2.2))) proj.symm
  have inputEq : AspisR33.Run.input F J = z.2.1.1.forgery := by
    have out : (eval J P).2 = z.2.1.1 := by
      have h := congrArg (fun r => r.2.1) proj.symm
      simpa only [T,erase_experiment,AspisRR.experiment,eval_bind,eval,P] using h
    simpa only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval,out]
  have acceptJ : (AspisR33.Run.run40 D F J).2.2 = true := by
    rw [full]
    have ph := run_projection H T
    exact (congrArg (fun r => r.2.2) ph).trans accepted
  obtain ⟨_,_,p',q',ii,hp,hq,_,_,_⟩ := AspisR33.accepted_detailsSR33 _ _ _ J
    (AspisR33.Run.accepted40 D F J acceptJ)
  have psame : p' = p := by
    apply Option.some.inj
    have parse := (AspisOneTx.parsedS _ _ p' hp).1
    rw [inputEq] at parse
    exact parse.symm.trans candidate.1
  subst p'
  have qsame : q' = q := by
    apply Option.some.inj
    have decoded : Round56.queries D z = some q' := by
      simpa only [Round56.queries,J,← inputEq] using hq
    exact decoded.symm.trans candidate.2.1
  subst q'
  obtain ⟨c,word,b,initial,payload,_⟩ := accepted_prefix D F J acceptJ
  have queryRead := query_squeeze_read D J (AspisR33.Run.input F J).statement
    (AspisR33.Run.input F J).proof (b 31) (payload 31 (by omega) (by omega)) 0 (by omega)
  have payloadEq : queryPayload (AspisR33.Run.input F J).proof = b 31 := by
    simp only [queryPayload,payload 31 (by omega) (by omega)]
  have read : Read z.1 (actualQueryInput D J z.2.1.1.forgery 0) := by
    have inRun := actual_row_inclusion D F J 31 (by omega) _ queryRead
    rw [full] at inRun
    have addr : Fixed.challengeInput (queryState D J (AspisR33.Run.input F J).statement
        (AspisR33.Run.input F J).proof (b 31) 0) = actualQueryInput D J z.2.1.1.forgery 0 := by
      rw [← inputEq]
      simp only [actualQueryInput,payloadEq]
    exact List.mem_map.mpr ⟨_,inRun,addr⟩
  obtain ⟨value,atFirst⟩ := Round95.firstIdx_read z.1 _ read
  obtain ⟨f,atCut,fa,fv,len,origin,⟨tail,split⟩,calls⟩ :=
    Round73.read_attachment H T (firstIdx _ z.1) _ value atFirst
  have replayCuts := cuts_run_eq J H T (sameRun.trans rfl) [] []
  have decoded := accepted_decoder D F J iv Q acceptJ p q hp hq
    (by rw [full]; exact budget) (by
      change ¬ BinCombinedMerkleCollision.Coll iv Q (z.1,())
      exact noCollision) f.beforeLog tail value (by rw [full,inputEq]; simpa only [fa,fv] using split)
    ⟨kind,candidate.2.2.1⟩
  have fresh := Round95.firstIdx_fresh z.1 (actualQueryInput D J z.2.1.1.forgery 0)
  refine ⟨_,f,atCut,fa,len,?_,?_,?_⟩
  · intro j earlier w hit
    exact fresh j earlier (f.address,w) (by simpa only [fa] using hit) (by simp [fa])
  · simpa only [inputEq,fa] using decoded.1
  · obtain ⟨frame,answer,prior,parsed⟩ := decoded.2
    have mem : (frame,answer) ∈ z.1 := by rw [split]; exact List.mem_append_left _ prior
    obtain ⟨j,atFrame⟩ := List.mem_iff_getElem?.mp prior
    have bound := (List.getElem?_eq_some_iff.mp atFrame).1
    have atWhole : z.1[j]? = some (frame,answer) := by
      have looked := congrArg (fun xs : List (Bytes × State) => xs[j]?) split
      rw [List.getElem?_append_left bound] at looked
      rw [looked]; exact atFrame
    refine ⟨frame,List.mem_map.mpr ⟨_,mem,rfl⟩,parsed,?_⟩
    have first := Round95.firstIdx_le_at z.1 frame answer j atWhole
    rw [fa]
    omega

#print axioms query_squeeze_read
#print axioms candidate_first_decoder
end AspisRR.Round98
end
