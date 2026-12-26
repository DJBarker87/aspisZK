import DotBound
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


theorem dot_step (x : Slice Quintic) (w : Slice U32) (s : ScalarDot) (i j : Usize)
    (u : Quintic) (v : U32) (lt : i < Slice.len x) (next : inc i = j)
    (eu : Slice.index_usize x i = Result.ok u) (ev : Slice.index_usize w i = Result.ok v) :
    m31_dot_loop x w s i = m31_dot_loop x w (dotNext s u v) j := by
  subst j
  unfold m31_dot_loop
  rw [loop]
  simp only [m31_dot_loop.body,lt,↓reduceIte,eu,ev,dot_push,bind_ok,bind_lift]

theorem dot_done (x : Slice Quintic) (w : Slice U32) (s : ScalarDot) (i : Usize)
    (stop : ¬i < Slice.len x) : m31_dot_loop x w s i = Result.ok s := by
  unfold m31_dot_loop
  rw [loop]
  simp only [m31_dot_loop.body,stop,↓reduceIte,bind_ok]

theorem start_dot (x : Slice Quintic) (w : Slice U32) :
    m31_dot x w = (do
      let t ← m31_dot_loop x w dotInitial 0#usize
      ScalarDot.finish t) := by
  simp only [m31_dot,ScalarDot.new,bind_ok,dotInitial]

#print axioms dot_step
#print axioms dot_done
#print axioms start_dot
end
end V2.Refine
