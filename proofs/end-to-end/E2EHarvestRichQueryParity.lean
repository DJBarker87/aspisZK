import E2EHarvestRichRawMatched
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

open OraclePortCompactDraft AspisRefine.Relation
attribute [local irreducible] causalState AspisV8R19.Q22SamplerProgram.challengeRun

theorem transcript_tails (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H K : Oracle) (mpub : Semantic.ModelPublic) (b : Bytes) (p : Parsed)
    (hb : ParseFact_rowBounds b p)
    (eq : Messages.transcript D X mpub b p K 40 = Messages.transcript D X mpub b p H 40) :
    queryTail K mpub b p = queryTail H mpub b p ∧ rhoTail K mpub b p = rhoTail H mpub b p := by
  have q := query_entry D X mpub b p K hb 40 (by decide)
  have r := rho_entry D X mpub b p K hb 40 (by decide)
  rw [eq,query_entry D X mpub b p H hb 40 (by decide)] at q
  rw [eq,rho_entry D X mpub b p H hb 40 (by decide)] at r
  have q' := (Prod.mk.inj (Option.some.inj q.symm)).2
  have r' := (Prod.mk.inj (Option.some.inj r.symm)).2
  exact ⟨Prod.ext (TranscriptView.Value.queries.inj (Prod.mk.inj q').1) (Prod.mk.inj q').2,
    Prod.ext (TranscriptView.Value.ordinary.inj (Prod.mk.inj r').1) (Prod.mk.inj r').2⟩

theorem same_indices (a b : Array U32 22#usize)
    (eq : a.val.map UScalar.val = b.val.map UScalar.val) : a = b := by
  have inj : Function.Injective (fun x : U32 => x.val) := by
    intro x y e
    apply UScalar.val_eq_imp
    exact e
  have same : a.val = b.val := List.map_injective_iff.mpr inj eq
  exact (Array.eq_iff _ _).mpr same

def tailResult (H : Oracle) (v : verifier.View) (s : State)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact) :=
  preparedSampleEnd (dig H) v ⟨bytesOf s,()⟩ 31#u8 gamma kappa alpha0 alpha1

theorem native_tail (H : Oracle) (v : verifier.View) (s : State)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact) :
    let a := H (RawTranscriptFrameBytes.absorb s 31
      (RawTranscriptFrameBytes.lengthBytes v.final_message.val.length ++ v.final_message.val.map byteOf))
    let qr := (AspisV8R19.Q22SamplerProgram.challengeRun H a).2
    let z := step H (H (RawTranscriptFrameBytes.absorb qr.2 32
      (RawTranscriptFrameBytes.lengthBytes 0 ++ [])))
    (∃ n, qr.1 = .error n ∧ tailResult H v s gamma kappa alpha0 alpha1 = .ok (.Err .Transcript)) ∨
    ∃ qs : Array U32 22#usize, ∃ rho,
      qr.1 = .ok (qs.val.map UScalar.val) ∧ CanonQM31 rho ∧
      absQM31 rho = R0P.SemSource.qm31Sample z.1 ∧
      tailResult H v s gamma kappa alpha0 alpha1 =
        .ok (.Ok ⟨gamma,kappa,alpha0,alpha1,rho,qs,bytesOf z.2⟩) := by
  intro a qr z
  obtain ⟨r,st,run,finish,next⟩ := Transcript.queries_model H s 31#u8 (by decide) v.final_message
  change QueryScan.finishValue r = some qr.1 at finish
  change st = qr.2 at next
  subst st
  unfold tailResult preparedSampleEnd
  rw [run]
  cases r with
  | Err e =>
    left
    cases e <;> simp only [QueryScan.finishValue, Option.some.injEq, reduceCtorEq] at finish
    exact ⟨_,finish.symm,by simp only [Transcript.queryFinishValue,bind_ok,uncurry]⟩
  | Ok qs =>
    obtain ⟨rho,hr,abs⟩ := scalar_k_model_converse H qr.2 32#u8 (by decide)
      (Array.to_slice (Aeneas.Std.Array.empty U8))
    refine Or.inr ⟨qs,rho,(Option.some.inj finish).symm,scalar_k_canonical _ _ _ _ _ _ hr,abs,?_⟩
    simp only [Transcript.queryFinishValue,bind_ok,uncurry,
      show U8.wrapping_add 31#u8 1#u8 = 32#u8 from by decide,hr]
    rfl

#print axioms transcript_tails
#print axioms same_indices
#print axioms native_tail

end AspisE2E.PortH.G1.Labelled
