import AspisSecondAlpha
import AspisPreparedBounds

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

def secondPayloadAny (root : Array U8 32#usize) (round1 : Slice U8)
    (h : 32+round1.val.length ≤ Usize.max) : Slice U8 :=
  Slice.from (root.val++round1.val) (by have := root.property; scalar_tac)

theorem extend_bytes_overflow (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : ¬ v.length+s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = Result.fail .panic := by
  simp [alloc.vec.Vec.extend_from_slice,h]

/-- Every emitted input, including absent roots and concatenations exceeding the
library vector bound. S1 consumes no second-alpha transcript row; S2 and D use 30. -/
theorem second_alpha_whole_domain {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (v : verifier.View) :
    verifier.second_alpha D t v =
      match v.variant with
      | transport.Variant.S1 => .ok (aspis_core.field.wide_exact.WideExact.ZERO,t)
      | _ => match v.folded_root with
        | none => Result.fail .panic
        | some root => if h : 32+v.round1.val.length ≤ Usize.max then
            transcript.Transcript.scalar D t 30#u8 (secondPayloadAny root v.round1 h) false
          else Result.fail .panic := by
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
      have hb0 : (alloc.vec.Vec.new U8).length + (Array.to_slice root).length ≤ Usize.max := by
        simp [alloc.vec.Vec.new,alloc.vec.Vec.length,Slice.length,Array.to_slice]
        scalar_tac
      simp only [hr,core.option.Option.unwrap,Result.ofOption,bind_ok,alloc.vec.Vec.with_capacity]
      rw [extend_bytes (alloc.vec.Vec.new U8) (Array.to_slice root) hb0,bind_ok]
      by_cases hcap : 32+v.round1.val.length ≤ Usize.max
      · rw [dif_pos hcap,extend_bytes _ v.round1 (by
          simp [alloc.vec.Vec.length,Array.to_slice,Slice.length]
          simpa using hcap),bind_ok]
        simp [alloc.vec.Vec.deref,alloc.vec.Vec.new,secondPayloadAny,Array.to_slice]
      · rw [dif_neg hcap,extend_bytes_overflow _ v.round1 (by
          simp [alloc.vec.Vec.length,Array.to_slice,Slice.length]
          simpa using hcap)]
        simp

#print axioms extend_bytes_overflow
#print axioms second_alpha_whole_domain
end AspisRefine.Relation
