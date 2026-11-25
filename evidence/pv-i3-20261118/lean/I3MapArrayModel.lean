import I3MapListModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

def pointwiseArrayModel {T U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (f : T → Result U) (input : Array T n) : Result (Array U n) := do
  let items ← resultMapList f input.val
  if h : items.length=n.val then ok (Array.make n items h) else fail .panic

theorem pointwiseArrayModel_spec {T U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (f : T → Result U) (input : Array T n) (output : Array U n)
    (success : pointwiseArrayModel f input=ok output) :
    ∀ i : Fin n.val, f input[i.val]! =ok output[i.val]! := by
  unfold pointwiseArrayModel at success
  obtain ⟨items,hi,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨hl,hget⟩ := resultMapList_spec f input.val items hi
  have hn : items.length=n.val := hl.trans input.property
  simp only [hn,dif_pos] at success
  cases Result.ok_injective success
  intro i
  simpa only [Array.getElem!_Nat_eq,Array.make_val] using hget i.val (by rw [input.property]; exact i.isLt)

theorem pointwiseArrayModel_success {T U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (f : T → Result U) (input : Array T n) (total : ∀ a ∈ input.val, ∃ b, f a=ok b) :
    ∃ output, pointwiseArrayModel f input=ok output := by
  obtain ⟨items,hi⟩ := resultMapList_success f input.val total
  have hn : items.length=n.val := (resultMapList_spec f input.val items hi).1.trans input.property
  exact ⟨Array.make n items hn,by simp only [pointwiseArrayModel,hi,bind_ok,hn,dif_pos]⟩

#print axioms pointwiseArrayModel_spec
#print axioms pointwiseArrayModel_success
end I3
