import AspisCampaignReachedCodeFinish

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- The literal initializer reads one public-init frame, before row zero. -/
theorem code_public_log (H : Oracle) (pub : SourcePublic) (mpub : Semantic.ModelPublic)
    (root : DigestBytes) (hpub : Semantic.absPublic pub = .ok (some mpub)) :
    eval H (publicTranscript pub () root).program =
      let q := RawTranscriptFrameBytes.publicInit mpub.pubBytes (FinalRows.stateOfBytes root)
      ([(q,H q)],.ok (.Ok (⟨bytesOf (H q),(),0#u8⟩ : SemanticTranscript.T))) := by
  obtain ⟨out,hr,hbytes,htag⟩ := SemanticTranscript.abstract_public_bytes pub mpub hpub
  let bs := alloc.vec.Vec.deref out
  have hb : bs.val.length ≤ U32.max := by
    have hf := mpub.initFits
    rw [hbytes] at hf
    simp only [codecModelBytes,List.length_map] at hf
    change 75 + bs.val.length ≤ 131072 at hf
    norm_num [U32.max,U32.numBits]
    omega
  have hlen : (Slice.len bs).val = bs.val.length := by simp
  have hc : (UScalar.cast .U32 (Slice.len bs)).val = bs.val.length := by
    rw [UScalar.cast_val_eq,hlen,UScalarTy.U32_numBits_eq]
    have : bs.val.length ≤ 4294967295 := by simpa [U32.max,U32.numBits] using hb
    exact Nat.mod_eq_of_lt (by omega)
  have htry : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len bs) =
      .ok (.Ok (UScalar.cast .U32 (Slice.len bs))) := by
    simp [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
      core.num.tryFromUScalar,UScalar.max,hlen,hb]
  unfold publicTranscript
  rw [hr]
  simp only [Bind.bind,code_pure_ok,code_bind_done,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok]
  change eval H (semanticInit () bs root).program = _
  unfold semanticInit
  change eval H ((DigCode.ofResult (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len bs))).bind _).program = _
  rw [htry]
  simp only [Bind.bind,code_pure_ok,code_bind_done,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,lift]
  have hroot := SemanticTranscript.bytes_stateOfBytes root
  rw [← hroot]
  simp only [DigCode.bind,DigCode.program,eval]
  have hmap : bs.val.map byteOf = mpub.pubBytes := by
    exact hbytes.symm
  have hmlen : bs.val.length = mpub.pubBytes.length := by
    simpa only [List.length_map] using congrArg List.length hmap
  simp [flatten,Aeneas.Std.Array.to_slice,Transcript.u32_bytes,hc,
    r1_wire.DOMAIN,RawTranscriptFrameBytes.publicInit,RawTranscriptFrameBytes.semanticDomain,
    RawTranscriptFrameBytes.lengthBytes,← Transcript.bytesOf_bytes,Transcript.arrayBytes,
    hmap,hmlen,byteOf,List.append_assoc,FinalRows.state_roundtrip]

#print axioms code_public_log
end AspisCampaign.SemanticCode
end
