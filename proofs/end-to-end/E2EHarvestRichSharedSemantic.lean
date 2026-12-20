import E2EHarvestRichSharedFinish
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

theorem shared_semantic (H K : Oracle) (pub : Join.Public) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (v : verifier.View) (p : r1_wire.Prefix)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (path : packedParsePath proof (v,p))
    (raw : rawAgreement H K mpub (codecModelBytes proof) (abstractPackedParsed proof (v,p))) :
    r1_semantic.verify_unobserved (dig K) pub v.semantic () =
    r1_semantic.verify_unobserved (dig H) pub v.semantic () := by
  let b := codecModelBytes proof
  have root : FinalRows.stateOfBytes p.c1_root = rootState b :=
    root_state_of_bytes _ _ (packed_parse_path_root proof (v,p) path)
  have hp := (packed_parse_path_iff proof (abstractPackedParsed proof (v,p))).mp ⟨(v,p),path,rfl⟩
  have agree := records_match H K mpub b p hp raw
  let init := H (RawTranscriptFrameBytes.publicInit mpub.pubBytes (rootState b))
  let t : T := ⟨bytesOf init,(),0#u8⟩
  have zero : alignedAt H p init 0 t := by
    refine ⟨rfl,?_⟩
    rw [recordState]
    exact FinalRows.state_roundtrip init
  obtain ⟨ch,out,left,right,at15⟩ := shared_begin H K p init agree t zero
  have finish := shared_finish H K p init agree (path_strict proof v p path) pub out at15 ch
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,parsed⟩ := path
  have pubH : r1_semantic.public_transcript (dig H) pub () p.c1_root = .ok (.Ok t) := by
    rw [public_transcript_value H pub mpub _ hpub,root]
  have pubK : r1_semantic.public_transcript (dig K) pub () p.c1_root = .ok (.Ok t) := by
    rw [public_transcript_value K pub mpub _ hpub,root,raw.1]
  unfold r1_semantic.verify_unobserved
  simp only [parsed,pubH,pubK,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq,left,right,finish]

def confirmedPreparation (H : Oracle) (c : EntryContext) (log : Log Bytes State) : Prop :=
  let K := OracleProgramReplay.oracleOf log
  ∃ (s : Statement) (pub : Join.Public) (proof : Slice U8) (v : verifier.View) (p : r1_wire.Prefix)
      (sem : r1_semantic.Verified Unit),
    callerInputs c = .ok (.Ok (s,pub,proof)) ∧ packedParsePath proof (v,p) ∧
    r1_semantic.verify_unobserved (dig H) pub v.semantic () = .ok (.Ok sem) ∧
    r1_semantic.verify_unobserved (dig K) pub v.semantic () = .ok (.Ok sem) ∧
    (∀ hook scratch, verifier.candidate.one_tx.prepare_packed (dig K) pub proof () hook scratch =
      verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook scratch)

theorem confirm_preparation (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (front : semanticFrontier H c log) (raw : matchedRaw H c log)
    (prep : matchedPreparation H c log) : confirmedPreparation H c log := by
  let K := OracleProgramReplay.oracleOf log
  obtain ⟨s,pub,proof,v,p,input,_,_,_,cut,_,path,_,_,survives⟩ := front
  obtain ⟨mpub,hpub,reads⟩ := raw s pub proof v p input path
  have eq := shared_semantic H K pub mpub proof v p hpub path reads
  have success (L : Oracle) (reached : finishReached pub v p L) :
      ∃ sem, r1_semantic.verify_unobserved (dig L) pub v.semantic () = .ok (.Ok sem) := by
    obtain ⟨_,_,_,_,_,_,_,_,cut',sem,ok⟩ := reached
    exact ⟨sem,cut'.trans ok⟩
  have left : ∃ sem, r1_semantic.verify_unobserved (dig H) pub v.semantic () = .ok (.Ok sem) := by
    rcases survives with h | k
    · exact success H h
    · rw [← eq]
      exact success K k
  obtain ⟨sem,h⟩ := left
  have k := eq.trans h
  have same := (prep s pub proof v p input path sem sem h k).2 rfl
  refine ⟨s,pub,proof,v,p,sem,input,path,h,k,?_⟩
  intro hook scratch
  rw [cut,cut]
  unfold preparePackedView
  unfold K at k
  simp only [k,h,bind_ok,uncurry,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,same]

#print axioms shared_semantic
#print axioms confirm_preparation

end AspisE2E.PortH.G1.Labelled
