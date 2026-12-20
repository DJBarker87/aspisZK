import E2EHarvestRichQueryParity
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

def parsedTail (H : Oracle) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (g k a z : aspis_core.field.wide_exact.WideExact) :=
  tailResult H source.1 (causalState H mpub (codecModelBytes proof)
    (abstractPackedParsed proof source) 31) g k a z

theorem tail_cases (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (hsource : packedBufferedParsePath proof source)
    (g k a z : aspis_core.field.wide_exact.WideExact) :
    let qr := queryTail H mpub (codecModelBytes proof) (abstractPackedParsed proof source)
    let rho := rhoTail H mpub (codecModelBytes proof) (abstractPackedParsed proof source)
    (∃ n, qr.1 = .error n ∧ parsedTail H mpub proof source g k a z = .ok (.Err .Transcript)) ∨
    ∃ qs : Array U32 22#usize, ∃ r,
      qr.1 = .ok (qs.val.map UScalar.val) ∧ CanonQM31 r ∧
      absQM31 r = SelectedChallengeMap.rhoOf rho.1 ∧
      parsedTail H mpub proof source g k a z =
        .ok (.Ok ⟨g,k,a,z,r,qs,bytesOf rho.2⟩) := by
  have f31 := packed_viewSupplier_bytes D E mpub proof source H hsource 31 (by omega) (by omega)
  have f32 := packed_viewSupplier_bytes D E mpub proof source H hsource 32 (by omega) (by omega)
  simp only [viewSupplier,show (31 : Nat) ≠ 27 by omega,show (31 : Nat) ≠ 28 by omega,
    show (31 : Nat) ≠ 29 by omega,show (31 : Nat) ≠ 30 by omega,ite_false,ite_true] at f31
  simp only [viewSupplier,show (32 : Nat) ≠ 27 by omega,show (32 : Nat) ≠ 28 by omega,
    show (32 : Nat) ≠ 29 by omega,show (32 : Nat) ≠ 30 by omega,show (32 : Nat) ≠ 31 by omega,ite_false] at f32
  have nf31 : FinalRows.framed source.1.final_message = _ := (native_frame _).trans f31
  have nf32 : FinalRows.framed (Array.to_slice (Aeneas.Std.Array.empty U8)) =
      rowBytes (storedView (codecModelBytes proof) (Parser.abstractPackedParsed proof source)) 32 := by
    rw [native_frame]
    exact f32

  have h := native_tail H source.1
    (causalState H mpub (codecModelBytes proof) (abstractPackedParsed proof source) 31) g k a z
  change RawTranscriptFrameBytes.lengthBytes source.1.final_message.val.length ++
    source.1.final_message.val.map byteOf = _ at nf31
  change RawTranscriptFrameBytes.lengthBytes 0 ++ [] = _ at nf32
  rw [nf31,nf32] at h
  exact h

theorem tail_equal (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H K : Oracle) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (hsource : packedBufferedParsePath proof source)
    (eq : Messages.transcript D E mpub (codecModelBytes proof) (abstractPackedParsed proof source) K 40 =
      Messages.transcript D E mpub (codecModelBytes proof) (abstractPackedParsed proof source) H 40)
    (g k a z : aspis_core.field.wide_exact.WideExact) :
    parsedTail K mpub proof source g k a z = parsedTail H mpub proof source g k a z := by
  obtain ⟨query,rho⟩ := transcript_tails D E H K mpub _ _
    (parsed_row_bounds _ _ (packed_parsed proof source hsource)) eq
  have x := tail_cases D E K mpub proof source hsource g k a z
  have y := tail_cases D E H mpub proof source hsource g k a z
  rw [query,rho] at x
  rcases x with ⟨_,bad,reject⟩ | ⟨qs,r,ok,cr,er,ret⟩
  · rcases y with ⟨_,_,reject'⟩ | ⟨_,_,ok,_⟩
    · exact reject.trans reject'.symm
    · rw [bad] at ok; cases ok
  rcases y with ⟨_,bad,_⟩ | ⟨qs',r',ok',cr',er',ret'⟩
  · rw [bad] at ok; cases ok
  have same := same_indices qs qs' (Except.ok.inj (ok.symm.trans ok'))
  have sameR := Relation.absQM31_injective_on r r' cr cr' (er.trans er'.symm)
  rw [ret,ret',same,sameR]

#print axioms tail_cases
#print axioms tail_equal

end AspisE2E.PortH.G1.Labelled
