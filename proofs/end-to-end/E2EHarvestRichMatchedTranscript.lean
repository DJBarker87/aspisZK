import E2EHarvestRichModelTranscript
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

theorem input_from_path (d : Input) (c : EntryContext) (s : Statement)
    (pub : Join.Public) (proof : Slice U8) (v : verifier.View) (p : r1_wire.Prefix)
    (ci : callerInputs c = .ok (.Ok (s,pub,proof)))
    (path : packedParsePath proof (v,p)) : InputImage pub proof (callerImage d c) := by
  obtain ⟨mpub,hpub,_⟩ := Join.public_endpoint pub (caller_pre c s pub proof ci)
  let parsed := abstractPackedParsed proof (v,p)
  have hp := (packed_parse_path_iff proof parsed).mp ⟨(v,p),path,rfl⟩
  have img : ∃ i, EntryImage c i :=
    ⟨⟨mpub,Messages.baseMsgs (codecModelBytes proof) parsed,codecModelBytes proof⟩,
      s,pub,proof,ci,mpub,parsed,hpub,hp,rfl,rfl,fun _ _ => rfl⟩
  have chosen : EntryImage c (callerImage d c) := by
    rw [callerImage,dif_pos img]
    exact Classical.choose_spec img
  obtain ⟨s',pub',proof',ci',matched⟩ := chosen
  change callerInputs c = _ at ci'
  cases core.result.Result.Ok.inj (Result.ok_injective (ci'.symm.trans ci))
  exact matched

def matchedTranscript (D : LiteralByteProtocol.Decoder) (d : Input)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State) : Prop :=
  ∀ (s : Statement) (pub : Join.Public) (proof : Slice U8) (v : verifier.View) (p : r1_wire.Prefix),
    callerInputs c = .ok (.Ok (s,pub,proof)) → packedParsePath proof (v,p) →
    InputImage pub proof (callerImage d c) ∧
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ X : LiteralByteProtocol.Extractor,
        Messages.transcript D X mpub (codecModelBytes proof) (abstractPackedParsed proof (v,p))
          (OracleProgramReplay.oracleOf log) 40 =
        Messages.transcript D X mpub (codecModelBytes proof) (abstractPackedParsed proof (v,p)) H 40

theorem matched_of_prefix (D : LiteralByteProtocol.Decoder) (d : Input)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (eq : recordedPrefix D (callerImage d c) (OracleProgramReplay.oracleOf log) =
      recordedPrefix D (callerImage d c) H) : matchedTranscript D d H c log := by
  intro s pub proof v p ci path
  have img := input_from_path d c s pub proof v p ci path
  refine ⟨img,?_⟩
  obtain ⟨mpub,parsed,hpub,hp,stored,statement,same⟩ := img
  have hp' := (packed_parse_path_iff proof (abstractPackedParsed proof (v,p))).mp ⟨(v,p),path,rfl⟩
  have ep : parsed = abstractPackedParsed proof (v,p) := Option.some.inj (hp.symm.trans hp')
  subst parsed
  refine ⟨mpub,hpub,?_⟩
  intro X
  have canonical (K : Oracle) :
      LiteralTranscript.erasePrefix (recordedPrefix D (callerImage d c) K) =
      Messages.transcript D X mpub (codecModelBytes proof) (abstractPackedParsed proof (v,p)) K 40 := by
    unfold recordedPrefix
    rw [stored,statement]
    apply transcript_off33
    intro j hj
    rw [Messages.msgsOf_off33 D X _ _ _ K j hj]
    exact same j hj
  rw [← canonical,← canonical,eq]

#print axioms input_from_path
#print axioms matched_of_prefix

end AspisE2E.PortH.G1.Labelled
