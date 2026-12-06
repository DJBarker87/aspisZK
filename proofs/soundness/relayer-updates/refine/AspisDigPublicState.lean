import AspisDigPublicInit
import AspisDigSemanticState
import AspisSemanticPublic

/-! Public initialization at the checked public abstraction's exact bytes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

/-- The successful checked abstraction exposes the actual native serializer
result. No inverse serialization or parsed-public hypothesis is used. -/
theorem abstract_public_bytes (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (h : Semantic.absPublic pub = .ok (some mpub)) :
    ∃ out : alloc.vec.Vec U8,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub =
        .ok (.Ok out) ∧ mpub.pubBytes = codecModelBytes (alloc.vec.Vec.deref out) ∧ mpub.tag = 2 := by
  unfold Semantic.absPublic at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok out =>
    have hp : Semantic.publicOfBytes (codecModelBytes (alloc.vec.Vec.deref out)) = some mpub := by
      have hp0 := Result.ok_injective h
      simpa only [codecModelBytes,alloc.vec.Vec.deref,Slice.from_val,byteOf] using hp0
    exact ⟨out,hr,Semantic.publicOfBytes_values _ mpub hp⟩

/-- Native public_transcript uses exactly the abstraction's bytes and the
supplied root; the source length check is discharged by mpub.initFits. -/
theorem public_transcript_value (H : Oracle) (pub : Semantic.EmittedPublic)
    (mpub : Semantic.ModelPublic) (root : DigestBytes)
    (h : Semantic.absPublic pub = .ok (some mpub)) :
    r1_semantic.public_transcript (dig H) pub () root =
      .ok (.Ok (⟨bytesOf (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
        (FinalRows.stateOfBytes root))),(),0#u8⟩ : T)) := by
  obtain ⟨out,hr,hbytes,htag⟩ := abstract_public_bytes pub mpub h
  unfold r1_semantic.public_transcript
  rw [hr]
  simp only [core.result.Result.map_err,bind_tc_eq,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rw [← bytes_stateOfBytes root]
  rw [public_init_behavior]
  have hb : (alloc.vec.Vec.deref out).val.length ≤ U32.max := by
    have hfit := mpub.initFits
    rw [hbytes] at hfit
    simp only [codecModelBytes,List.length_map] at hfit
    change 79 + (alloc.vec.Vec.deref out).val.length ≤ 131072 at hfit
    norm_num [U32.max,U32.numBits]
    omega
  rw [ite_eq_left hb]
  have hmap : (alloc.vec.Vec.deref out).val.map byteOf =
      codecModelBytes (alloc.vec.Vec.deref out) := by
    unfold codecModelBytes
    apply List.map_congr_left
    intro x hx
    exact Fin.ext rfl
  rw [hmap,← hbytes,FinalRows.state_roundtrip]

#print axioms abstract_public_bytes
#print axioms public_transcript_value
end AspisRefine.SemanticTranscript
end
