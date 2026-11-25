import I3MapArrayModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

def pointwiseNativeMapModel {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F) : Result (Array U n) :=
  pointwiseArrayModel (fun a => do let (b,_) ← inst.call_mut state a; ok b) input

theorem pointwiseNativeMapModel_satisfies
    {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F)
    (f : T → Result U) (pure : ∀ a, inst.call_mut state a=(do let b ← f a; ok (b,state)))
    (output : Array U n) (success : pointwiseNativeMapModel inst input state=ok output) :
    ∀ i : Fin n.val, f input[i.val]! =ok output[i.val]! := by
  intro i
  have h := pointwiseArrayModel_spec _ input output success i
  change (do let (b,_) ← inst.call_mut state input[i.val]!; ok b)=ok output[i.val]! at h
  rw [pure] at h
  obtain ⟨pair,hpair,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨value,hf,hpair⟩ := I1.bind_returns _ _ _ hpair
  have ep := congrArg Prod.fst (Result.ok_injective hpair)
  have eo := Result.ok_injective h
  exact hf.trans (congrArg Result.ok (ep.trans eo))

theorem pointwiseNativeMapModel_success
    {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F)
    (total : ∀ a ∈ input.val, ∃ b, inst.call_mut state a=ok (b,state)) :
    ∃ output, pointwiseNativeMapModel inst input state=ok output := by
  apply pointwiseArrayModel_success
  intro a ha
  obtain ⟨b,hb⟩ := total a ha
  exact ⟨b,by simp only [hb,bind_ok,uncurry_apply_pair]⟩

#print axioms pointwiseNativeMapModel_satisfies
#print axioms pointwiseNativeMapModel_success
end I3
