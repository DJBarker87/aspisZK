import I3PoseidonLimbs
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem array_from_copy_readback (platform : I1.PlatformWord64) {T F : Type} [Inhabited T]
    (n : Usize) (hn : n.val≤1024) (copy : core.marker.Copy T)
    (fn : core.ops.function.FnMut F Usize T) (f : F) (initial : T) (out : Array T n)
    (P : Nat → T → Prop)
    (callback : ∀ i : Usize, i.val<n.val → ∀ v f', fn.call_mut f i=ok (v,f') → f'=f ∧ P i.val v)
    (success : aspis_statement.array_from_fn_copy n copy fn initial f=ok out) :
    ∀ i, i<n.val → P i out[i]! := by
  apply I1.loop_return_invariant
    (fun s => aspis_statement.array_from_fn_copy_loop.body fn s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val≤n.val ∧ s.1=f ∧ ∀ j, j<n.val → j<s.2.2.val → P j s.2.1[j]!)
    (fun b => ∀ j, j<n.val → P j b[j]!) ?_
    (f,Array.repeat n initial,0#usize) (by exact ⟨by simp,rfl,by intro j _ hj; simp at hj⟩) out success
  rintro ⟨f0,b,k⟩ ⟨hk,hf,ep⟩ cf hh
  dsimp only at hk hf ep
  subst f0
  unfold aspis_statement.array_from_fn_copy_loop.body at hh
  split at hh
  · rename_i hlt
    have hkv : k.val<n.val := hlt
    obtain ⟨⟨v,f1⟩,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hu,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    dsimp only
    obtain ⟨hf1,pv⟩ := callback k hkv v f1 hv
    have hnext : (Usize.wrapping_add k 1#usize).val=k.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform k 1#usize (by simp; omega)
    refine ⟨by rw [hnext]; omega,hf1,?_⟩
    intro j hj hjk
    rw [hnext] at hjk
    by_cases he : j=k.val
    · rw [he,I2.update_read_written b b1 k v (by simpa only [Array.length,Array.property] using hkv) hu]
      exact pv
    · rw [I2.update_read_frame b b1 k v j (Ne.symm he) hu]
      exact ep j hj (by omega)
  · rename_i hnot
    cases Result.ok_injective hh
    dsimp only
    have hnv : ¬k.val<n.val := hnot
    have kend : k.val=n.val := by omega
    exact fun j hj => ep j hj (by omega)

#print axioms array_from_copy_readback
end I3
