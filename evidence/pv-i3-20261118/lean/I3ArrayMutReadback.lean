import I3MapAddSumReadback
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

theorem array_mut_back_update {T : Type} [Inhabited T] {n : Usize}
    (a : Array T n) (i : Usize) (old value : T) (back : T → Array T n)
    (hi : i.val<a.length) (success : Array.index_mut_usize a i=ok (old,back)) :
    old=a[i.val]! ∧ Array.update a i value=ok (back value) := by
  obtain ⟨⟨v,b⟩,hv,hpost⟩ := I2.spec_return7 _ _ (Array.index_mut_usize_spec a i hi)
  have he := Result.ok_injective (hv.symm.trans success)
  cases he
  obtain ⟨out,hout,houtset⟩ := I2.spec_return7 _ _ (Array.update_spec a i value hi)
  refine ⟨?_,?_⟩
  · have hilist : i.val<a.val.length := hi
    simpa only [Array.getElem!_Nat_eq,getElem!_pos a.val i.val hilist] using hpost.1
  · have ho : out=back value := by rw [hpost.2]; exact houtset
    exact hout.trans (congrArg ok ho)

#print axioms array_mut_back_update
end I3
