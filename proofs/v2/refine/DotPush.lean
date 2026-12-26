import InternalRound
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


def assemble (w : W) := five (w 0) (w 1) (w 2) (w 3) (w 4)
def accumulate (s : Wide5) (x : Quintic) (y : U32) : W :=
  fun i => U64.wrapping_add (limb s i) (wide (limb x i) y)
def flushed (n : Usize) : Prop := (inc n &&& 3#usize) = 0#usize
instance (n : Usize) : Decidable (flushed n) := by unfold flushed; infer_instance
def dotNext (s : ScalarDot) (x : Quintic) (y : U32) : ScalarDot :=
  let w := accumulate s.sums x y
  ⟨assemble (if flushed s.count then fold64 ∘ w else w), inc s.count⟩

theorem dot_push (s : ScalarDot) (x : Quintic) (y : U32) :
    ScalarDot.push s x y = Result.ok (dotNext s x y) := by
  have mutable_read (a : Wide5) : Array.index_mut_usize a 4#usize =
      Result.ok (limb a 4,Aeneas.Std.Array.set a 4#usize) := by
    simp [Array.index_mut_usize,idx4]
  simp only [ScalarDot.push,bind_lift,bind_ok,mutable_read,idx0,idx1,idx2,idx3,idx4,fold_eq,
    write_w _ 0#usize (by decide),write_w _ 1#usize (by decide),write_w _ 2#usize (by decide),
    write_w _ 3#usize (by decide),write_w _ 4#usize (by decide)]
  simp only [sum_untouched _ 0#usize _ 1 (by decide),
    sum_untouched _ 0#usize _ 2 (by decide),
    sum_untouched _ 0#usize _ 3 (by decide),
    sum_untouched _ 0#usize _ 4 (by decide),
    sum_untouched _ 1#usize _ 2 (by decide),
    sum_untouched _ 1#usize _ 3 (by decide),
    sum_untouched _ 1#usize _ 4 (by decide),
    sum_untouched _ 2#usize _ 3 (by decide),
    sum_untouched _ 2#usize _ 4 (by decide),
    sum_untouched _ 3#usize _ 4 (by decide),sum_store]
  let w := accumulate s.sums x y
  let r := Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set
    (Aeneas.Std.Array.set (Aeneas.Std.Array.set s.sums 0#usize (w 0)) 1#usize (w 1))
      2#usize (w 2)) 3#usize (w 3)) 4#usize (w 4)
  change (if flushed s.count then Result.ok (ScalarDot.mk (assemble (fold64 ∘ limb r)) (inc s.count))
          else Result.ok (ScalarDot.mk r (inc s.count))) = _
  have er : r = assemble w := sum_store _ _ _ _ _ _
  rw [er]
  split
  next h =>
    rw [dotNext,ite_eq_left (show flushed s.count from h)]
    rfl
  next h =>
    rw [dotNext,ite_eq_right (show ¬flushed s.count from h)]

theorem dot_finish (s : ScalarDot) :
    ∃ z, ScalarDot.finish s = Result.ok z ∧ CanonF z ∧ absF z = evalW (limb s.sums) := by
  obtain ⟨z0,e0,h0,r0⟩ := reduce_twice (limb s.sums 0)
  obtain ⟨z1,e1,h1,r1⟩ := reduce_twice (limb s.sums 1)
  obtain ⟨z2,e2,h2,r2⟩ := reduce_twice (limb s.sums 2)
  obtain ⟨z3,e3,h3,r3⟩ := reduce_twice (limb s.sums 3)
  obtain ⟨z4,e4,h4,r4⟩ := reduce_twice (limb s.sums 4)
  refine ⟨five z0 z1 z2 z3 z4,?_,⟨h0,h1,h2,h3,h4⟩,?_⟩
  · simp only [ScalarDot.finish,idx0,idx1,idx2,idx3,idx4,e0,e1,e2,e3,e4,bind_ok,five]
  · rw [abs_five,r0,r1,r2,r3,r4]; rfl

#print axioms dot_push
#print axioms dot_finish
end
end V2.Refine
