import InternalTail
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


def internalLinear (z : Vector24) : Vector24 :=
  let total := ∑ j : Fin 24, z j.val
  fun i => if i = 0 then total - 2*z 0 else total + 2^(i-1)*z i

theorem internal_linear (s : State24) (z : Vector24) (hs : Represents24 s z) :
    ∃ y, internal_linear_lazy_24_f s = Result.ok y ∧ Represents24 y (internalLinear z) := by
  obtain ⟨sums,es,sum⟩ := internal_sum s z hs
  obtain ⟨a,b,c,d,e,ea,eb,ec,ed,ee,can,val⟩ := diagonal_lane first_term sum (hs.1 ⟨(0#usize).val,by decide⟩)
  obtain ⟨u,eu,ru⟩ := lane_write s 0#usize (by decide) (five a b c d e)
  have cu : valid24 u := by
    intro j
    rw [ru]
    split
    · exact can
    exact hs.1 j
  obtain ⟨y,ey,cy,ry⟩ := shift_loop sum u cu 1#usize (by decide)
  refine ⟨y,?_,cy,?_⟩
  · unfold firstTerm at ea eb ec ed ee
    simp only [internal_linear_lazy_24_f,es,lane_read _ 0#usize (by decide),
      idx0,idx1,idx2,idx3,idx4,ea,eb,ec,ed,ee,bind_lift,bind_ok,
      write_at _ 0#usize _ (by decide),write_at _ 1#usize _ (by decide),
      write_at _ 2#usize _ (by decide),write_at _ 3#usize _ (by decide),
      write_at _ 4#usize _ (by decide),write_all,eu,ey]
  · intro j
    rw [ry,ru]
    simp only [UScalar.ofNatCore_val_eq,internalLinear,shiftedMap]
    by_cases h : j.val = 0
    · rw [ite_eq_right (by omega),ite_eq_left h,ite_eq_left h,val,hs.2,map_neg,map_ofNat]
      simp [sub_eq_add_neg]
    rw [ite_eq_left (by omega),ite_eq_right h,ite_eq_right h,hs.2]

#print axioms internal_linear
end
end V2.Refine
