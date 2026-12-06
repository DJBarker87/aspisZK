import AspisPrivacyCertificate63_70hi

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P PTOP.ComposeChallenge40P PTOP.ComposeReadback47P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Fixed lengths of the ENTIRE post-prelude publishing chain, including
its interleaved forests. Only the original reached-stage and public variant
facts are used. No rejection-stream count or predecessor offset is assumed. -/
theorem transcript_chain_block_lengths70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (pub : Publication)
    (stage : Stage27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target) pub)
    (variant_added : (attemptData7 (backbone21 s).data k target).variant = 2)
    (precheck_added : publicPrecheck21 s = true)
    (reached_added : Reached35 H s 8 0 store k target) :
    (nativeAfterBlock36s H s k target .prefixTranscript).length = B40+44 ∧
    (nativeAfterBlock36s H s k target .arithmetic).length = 36 ∧
    (nativeAfterBlock36s H s k target .opening).length = B40+32 := by
  let d := attemptData7 (backbone21 s).data k target
  have T := prefix_accepted_reads36s H d s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) d)
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (preludeProgram14m d s.publicInput)) stage.ready stage.accepted
  have semantic := stage.semantic
  rw [sem_run40] at semantic
  obtain ⟨hs,hhs,reads⟩ := semantic_success_reads47 _ _ _ _ _ _ _ _ _ _ _ _ _ semantic
  subst hs
  have c2Count : (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) stage.ready stage.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady stage.ready))) 18)).1.length = PModel.offset 18 19 :=
    native_tree_count36s s.publicInput H
      (Semantic.c2Input (nonceId d.coins.1) stage.ready stage.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady stage.ready))) .c2 18
  have prefixLength : (nativeAfterBlock36s H s k target .prefixTranscript).length = B40+44 := by
    change (sourceTranscript36s H s k target).1.length = B40+44
    change (sourceTranscript36s H s k target).1 = _ at T
    rw [T,reads]
    simp only [List.length_append,rowsCode3_slots]
    rw [c2Count,c1_full_count36s]
    change (PModel.offset 18 19+1)+(6+PModel.offset 18 19+39) = B40+44
    have bb := B40_eq
    have count := height18_count36s
    omega
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k target)
    (attemptData7 (backbone21 s).data k target) stage.ready stage.sem stage.sc stage.circ
    stage.accepted stage.semantic stage.body_cut stage.sumcheck stage.circle
  have scLength : stage.sc.rows.length = 10 := by
    have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
    simpa only [cut,sumCount4] using count
  have circRows := congrArg CircleResult4.rows hcirc
  rw [circleCode_eval] at circRows
  have circLength : stage.circ.rows.length = 2 := by rw [circRows]; rfl
  have arithmeticLength : (nativeAfterBlock36s H s k target .arithmetic).length = 36 := by
    change (sourceArithmetic36s H s k target).1.length = 36
    rw [stage_arithmetic_rowsX H s k target pub stage,
      flatMap_const_lengthX _ _ 3 (fun _ => rfl),List.length_append,scLength,circLength]
  obtain ⟨b,qr,start,first,salts,tree,second,query,before,pairs,qlen,payload,accepted⟩ :=
    opening_query_receiptX H s k target pub stage variant_added
  obtain ⟨rho,rhoSeen,_,_,_⟩ := native_stage_rho63 H s store precheck_added k target reached_added pub stage
  have firstCount : (stage.op.first.flatMap Block5.reads).length = 9 := by
    rw [flatMap_const_lengthX stage.op.first Block5.reads 3 (fun _ => rfl),first]
  have openingLength : (nativeAfterBlock36s H s k target .opening).length = B40+32 := by
    change (sourceOpening36s H s k target).1.length = B40+32
    rw [stage_opening_readsX H s k target pub stage]
    simp only [OpeningResult6.reads,second,query,rhoSeen,Option.map_some,Option.getD_some,
      List.length_append,firstCount,start,salts,tree,qlen,
      Block5.reads,List.length_cons,List.length_nil]
    have bb := B40_eq
    have count := height18_count36s
    omega
  exact ⟨prefixLength,arithmeticLength,openingLength⟩

#print axioms transcript_chain_block_lengths70
end PTOP.AspisPrivacyCertificate62
