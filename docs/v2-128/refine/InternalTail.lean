import InternalLane
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


def shiftedMap (total : F) : LaneMap := fun j x => total + 2^(j.val-1)*x

theorem shift_step {sums : Wide5} {total : F} (sum : Good (limb sums) 24 total)
    {s : State24} (hs : valid24 s) {i : Usize} (pos : 1 ≤ i.val) (hi : i < 24#usize) :
    Updates (internal_linear_lazy_24_f_loop1.body sums) (shiftedMap total) s i := by
  have lt : i.val < 24 := hi
  have sub : (Usize.wrapping_sub i 1#usize).val = i.val - 1 := by
    rw [Usize.wrapping_sub_val_eq,UScalar.ofNatCore_val_eq]
    have size : i.val < UScalar.size .Usize := UScalar.hSize i
    rw [show i.val + (UScalar.size .Usize - 1) = i.val - 1 + UScalar.size .Usize by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨v,ev,rv⟩ := shift_table _ (by rw [sub]; omega)
  rw [sub] at rv
  obtain ⟨a,b,c,d,e,ea,eb,ec,ed,ee,can,val⟩ := diagonal_lane
    (shifted_term (core.convert.num.FromU32U8.from v) (by rw [rv]; omega)) sum (hs ⟨i.val,lt⟩)
  refine lane_update hs lt _ can ?_ ?_
  · rw [val,rv,map_pow,map_ofNat]; rfl
  intro t et
  unfold five at et
  unfold shiftedTerm at ea eb ec ed ee
  simp only [internal_linear_lazy_24_f_loop1.body,hi,↓reduceIte,ev,lane_read _ _ lt,
    idx0,idx1,idx2,idx3,idx4,ea,eb,ec,ed,ee,bind_lift,bind_ok,et]

theorem shift_loop {sums : Wide5} {total : F} (sum : Good (limb sums) 24 total)
    (s : State24) (hs : valid24 s) (i : Usize) (pos : 1 ≤ i.val) :
    ∃ y, internal_linear_lazy_24_f_loop1 s sums i = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = if i.val ≤ j.val then
        shiftedMap total j (absF (laneAt s j)) else absF (laneAt s j) := by
  generalize hf : 24-i.val = m
  induction m generalizing s i with
  | zero =>
    have done : ¬ i < 24#usize := by change ¬ i.val < 24; omega
    refine ⟨s,?_,hs,fun j => by rw [ite_eq_right (by omega)]⟩
    unfold internal_linear_lazy_24_f_loop1
    rw [loop]
    simp only [internal_linear_lazy_24_f_loop1.body,done,↓reduceIte,bind_ok]
  | succ m ih =>
    have hi : i.val < 24 := by omega
    have next := next_val i 24#usize hi
    obtain ⟨v,ev,cv,rv⟩ := shift_step sum hs pos hi
    obtain ⟨y,ey,cy,ry⟩ := ih v cv (Usize.wrapping_add i 1#usize) (by omega) (by omega)
    refine ⟨y,?_,cy,?_⟩
    · unfold internal_linear_lazy_24_f_loop1 at ey ⊢
      rw [loop]
      simp only [ev,bind_ok]
      exact ey
    · intro j
      rw [ry,rv,next]
      split_ifs <;> first | rfl | omega

#print axioms shift_step
#print axioms shift_loop
end
end V2.Refine
