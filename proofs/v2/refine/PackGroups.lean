import PackGroup
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

open V2.Sound.IOP.Payment Aeneas.Std.WP

theorem return_spec {α : Type} {x : Result α} {p : α → Prop} (h : spec x p) :
    ∃ y, x = Result.ok y ∧ p y := by
  cases x with
  | ret y => exact ⟨y,rfl,(spec_ok y).mp h⟩
  | vis => simp only [spec_vis] at h
  | div => simp only [spec_div] at h

theorem packing_groups : Packing24 := by
  intro s v hs
  let inst := external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  let post := fun (j : ℕ) (q : Quintic) => CanonF q ∧ absF q = pack v j
  have run := core.array.from_fn.spec 6#usize inst s (fun _ t => t = s) post rfl
  have test := run (by
    intro i t hi et
    subst t
    obtain ⟨q,eq,cq,rq⟩ := packed_group s v hs i hi
    have e : inst.call_mut s i = Result.ok (q,s) := eq
    rw [e,spec_ok]
    exact ⟨⟨cq,rq⟩,rfl⟩)
  obtain ⟨a,ea,pa⟩ := return_spec test
  refine ⟨a,ea,?_⟩
  intro j
  have lt : j.val < a.val.length := by rw [a.property]; exact j.isLt
  exact ⟨_,List.getElem?_eq_getElem lt,pa _ lt⟩

#print axioms return_spec
#print axioms packing_groups
end
end V2.Refine
