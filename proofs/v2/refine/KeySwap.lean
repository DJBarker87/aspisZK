import OpeningArea
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format

abbrev RowKeys := Array U64 21#usize
def rowPerm (x y : RowKeys) :=
  ∃ p : Fin 21 ≃ Fin 21, ∀ i : Fin 21, y.val[i.val]?.getD default = x.val[(p i).val]?.getD default

theorem row_refl (x : RowKeys) : rowPerm x x := ⟨Equiv.refl _,fun _ => rfl⟩

theorem row_trans {x y z : RowKeys} (a : rowPerm x y) (b : rowPerm y z) : rowPerm x z := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨q.trans p,fun i => (hq i).trans (hp (q i))⟩

theorem swap_row (x : RowKeys) (i j : Usize) (hi : i.val < 21) (hj : j.val < 21) :
    ∃ v, core.slice.Slice.swap x.to_slice i j = Result.ok v ∧
      rowPerm x (Array.from_slice x v) := by
  have ev := core.slice.Slice.swap_spec x.to_slice i j (by simpa using hi) (by simpa using hj)
  cases e : core.slice.Slice.swap x.to_slice i j <;> rw [e] at ev <;> simp at ev
  rename_i v
  obtain ⟨len,a,b,c⟩ := ev
  let u : Fin 21 := ⟨i.val,hi⟩
  let w : Fin 21 := ⟨j.val,hj⟩
  refine ⟨v,rfl,Equiv.swap u w,?_⟩
  intro k
  have eq : (Array.from_slice x v).val = v.val := by simp [Array.from_slice,len]
  rw [eq]
  by_cases l : k = u
  · rw [l,Equiv.swap_apply_left]; exact a
  by_cases r : k = w
  · rw [r,Equiv.swap_apply_right]; exact b
  rw [Equiv.swap_apply_of_ne_of_ne l r]
  exact c _ (fun e => l (Fin.ext e)) (fun e => r (Fin.ext e))

#print axioms row_refl
#print axioms row_trans
#print axioms swap_row
end
end V2.Refine
