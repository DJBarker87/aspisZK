import AspisRelationBytes

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

/-- Generic cloning identity; no concrete byte-list normalization. -/
theorem clone_bytes (bytes : List U8) :
    Aeneas.Std.List.clone core.clone.CloneU8.clone bytes = .ok ⟨bytes,rfl⟩ := by
  induction bytes with
  | nil => simp [Aeneas.Std.List.clone,Aeneas.Std.List.mapM_with_length,Pure.pure]
  | cons b bs ih =>
    simp only [Aeneas.Std.List.clone] at ih ⊢
    simp [Aeneas.Std.List.mapM_with_length,core.clone.CloneU8,ih,Bind.bind,Pure.pure]

theorem extend_bytes (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.length+s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s =
      .ok (alloc.vec.Vec.from (v.val++s.val) (by simpa using h)) := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h,clone_bytes]
  simp [Bind.bind]

def secondPayload (root : Array U8 32#usize) (round1 : Slice U8)
    (hlen : round1.val.length ≤ 224) : Slice U8 :=
  Slice.from (root.val ++ round1.val) (by have := root.property; scalar_tac)

/-- Exact row and payload, including one-fold no-op and missing-root panic.
Canonicality of the sampled result remains SamplerFact_alpha1 at its consumer. -/
theorem second_alpha_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (v : verifier.View) (hlen : v.round1.val.length ≤ 224) :
    verifier.second_alpha D t v =
      match v.variant with
      | transport.Variant.S1 => .ok (aspis_core.field.wide_exact.WideExact.ZERO,t)
      | _ => match v.folded_root with
        | none => Result.fail .panic
        | some root => transcript.Transcript.scalar D t 30#u8 (secondPayload root v.round1 hlen) false := by
  cases hv : v.variant <;>
    simp only [verifier.second_alpha,hv,transport.Variant.folds,
      transport.Variant.Insts.CoreCmpPartialEqVariant.eq,transport.Variant.read_discriminant,
      decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,bind_ok,lift]
  · simp
  all_goals
    simp only [show ¬ (1#isize = 0#isize) from by scalar_tac,show ¬ (2#isize = 0#isize) from by scalar_tac,
      decide_false,Bool.false_eq_true,ite_false,bind_ok,ite_true]
    cases hr : v.folded_root with
    | none => simp [hr,core.option.Option.unwrap]
    | some root =>
      have hroot := root.property
      have hb0 : (alloc.vec.Vec.new U8).length + (Array.to_slice root).length ≤ Usize.max := by
        simp [alloc.vec.Vec.new,alloc.vec.Vec.length,Slice.length,Array.to_slice]
        scalar_tac
      simp only [hr,core.option.Option.unwrap,Result.ofOption,bind_ok,alloc.vec.Vec.with_capacity]
      rw [extend_bytes (alloc.vec.Vec.new U8) (Array.to_slice root) hb0,bind_ok]
      rw [extend_bytes _ v.round1 (by
        simp only [alloc.vec.Vec.length,alloc.vec.Vec.from_val,List.length_append]
        simp [alloc.vec.Vec.new,Array.to_slice,Slice.length]
        scalar_tac),bind_ok]
      simp [alloc.vec.Vec.deref,alloc.vec.Vec.new,secondPayload,Array.to_slice]

#print axioms clone_bytes
#print axioms extend_bytes
#print axioms second_alpha_refines
end AspisRefine.Relation
