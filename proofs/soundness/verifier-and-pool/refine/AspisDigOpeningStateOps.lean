import AspisDigPackedSemanticState
import AspisSemanticPublicFields

/-! Native opening operation state projections, without sampler value or
state-origin hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

/-- Both scalar modes preserve the byte-layer continuation on source success. -/
theorem scalar_success_state (H : Oracle) (s : State) (row : U8) (hr : row.val < 96)
    (payload : Slice U8) (nonzero : Bool)
    (value : aspis_core.field.wide_exact.WideExact) (out : transcript.Transcript Unit)
    (h : transcript.Transcript.scalar (dig H) ⟨bytesOf s,()⟩ row payload nonzero = .ok (value,out)) :
    out = ⟨bytesOf (step H (H (RawTranscriptFrameBytes.absorb s row.val
      (FinalRows.framed payload)))).2,()⟩ := by
  rw [(AspisRefine.Transcript.scalar_byte_behavior H s row hr payload nonzero).1] at h
  unfold AspisRefine.Transcript.scalarFinish at h
  simp only [lift,aspis_r1_cost_probe.trace.value,bind_tc_eq,bind_ok] at h
  obtain ⟨v,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  exact (Prod.mk.inj he).2.symm

/-- The selected fold count is derived from the emitted enum comparison. -/
theorem folds_s2 : transport.Variant.folds transport.Variant.S2 = .ok 2#usize := by
  have hne : (1#isize) ≠ 0#isize := by scalar_tac
  simp [transport.Variant.folds,transport.Variant.Insts.CoreCmpPartialEqVariant.eq,
    transport.Variant.read_discriminant,hne]

/-- A bounded source view permits precisely the concatenation used by row 30.
The buffer construction and both native extensions are included. -/
theorem second_alpha_payload (H : Oracle) (t : transcript.Transcript Unit)
    (v : verifier.View) (root : DigestBytes)
    (hv : v.variant = .S2) (hroot : v.folded_root = some root)
    (hlen : v.round1.val.length ≤ 224) :
    ∃ payload : Slice U8,
      verifier.second_alpha (dig H) t v =
        transcript.Transcript.scalar (dig H) t 30#u8 payload false ∧
      payload.val = root.val ++ v.round1.val := by
  have hcap : Usize.wrapping_add 32#usize 224#usize = 256#usize :=
    Parser.usize_wrapping_add_eq 32#usize 224#usize 256#usize (by scalar_tac)
  let empty := alloc.vec.Vec.with_capacity U8 256#usize
  have hempty : empty.val = [] := rfl
  have hfits : 256 ≤ Usize.max := by
    rcases Usize.bounds_eq with h|h <;> rw [h] <;>
      norm_num [U32.max,U64.max,U32.numBits,U64.numBits]
  obtain ⟨a,ha,hav⟩ := Semantic.extend_bytes empty (Array.to_slice root) (by
    rw [hempty]
    simp only [List.length_nil,Nat.zero_add,Array.to_slice,Slice.from_val,root.property,show (32#usize).val = 32 from rfl]
    omega)
  obtain ⟨b,hb,hbv⟩ := Semantic.extend_bytes a v.round1 (by
    rw [hav,hempty]
    simp only [List.nil_append,Array.to_slice,Slice.from_val,root.property,show (32#usize).val = 32 from rfl]
    omega)
  refine ⟨alloc.vec.Vec.deref b,?_,?_⟩
  · unfold verifier.second_alpha
    rw [hv,folds_s2]
    simp only [bind_tc_eq,bind_ok,lift,hcap,hroot,core.option.Option.unwrap,Result.ofOption]
    change Aeneas.Std.bind (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 empty (Array.to_slice root)) _ = _
    rw [ha]
    simp only [bind_ok]
    rw [hb]
    simp only [bind_ok]
  · simpa only [alloc.vec.Vec.deref,Slice.from_val,hav,hempty,Array.to_slice,List.nil_append] using hbv

#print axioms folds_s2
#print axioms scalar_success_state
#print axioms second_alpha_payload
end AspisRefine.Messages
end
