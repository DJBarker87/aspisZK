import I3PackedU64Small
import I3PoseidonMixLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem internal_limb_add_loop (platform : I1.PlatformWord64)
    (initial out : Array U64 4#usize) (limbs : Array U32 4#usize)
    (hb : ∀ l : Fin 4, initial[l.val]!.val<2^40)
    (success : aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0 initial limbs 0#usize=ok out) :
    ∀ l : Fin 4, out[l.val]!.val=initial[l.val]!.val+limbs[l.val]!.val := by
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0.body limbs s.1 s.2)
    (fun s => s.2.val≤4 ∧ ∀ l : Fin 4, s.1[l.val]!.val=
      if l.val<s.2.val then initial[l.val]!.val+limbs[l.val]!.val else initial[l.val]!.val)
    (fun b => ∀ l : Fin 4, b[l.val]!.val=initial[l.val]!.val+limbs[l.val]!.val) ?_
    (initial,0#usize) (by refine ⟨by simp,?_⟩; intro l; simp) out success
  rintro ⟨b,k⟩ ⟨hk,eb⟩ flow hh
  dsimp only at hk eb
  unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0.body at hh
  split at hh
  · rename_i hlt
    have hkv : k.val<4 := hlt
    simp only [lift,bind_ok] at hh
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨old,hold,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    have ev : v=limbs[k.val]! := I2.index_read limbs k v hv
    have eold : old.val=initial[k.val]!.val := by
      rw [I2.index_read b k old hold,eb ⟨k.val,hkv⟩]
      simp
    have hword := v.bv.isLt
    change v.val<2^32 at hword
    have esum : (U64.wrapping_add old (core.convert.num.FromU64U32.from v)).val=
        initial[k.val]!.val+limbs[k.val]!.val := by
      rw [u64_wrap_add_small _ _ (by
        change old.val+v.val<2^64
        rw [eold]; have h : initial[k.val]!.val<2^40 := hb ⟨k.val,hkv⟩; omega),eold]
      rw [ev]
      rfl
    have knext : (Usize.wrapping_add k 1#usize).val=k.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform k 1#usize (by simp; omega)
    refine ⟨by rw [knext]; omega,?_⟩
    intro l
    rw [knext]
    by_cases he : l.val=k.val
    · rw [ite_eq_left (by omega),he,I2.update_read_written b b1 k _ (by simpa only [Array.length,Array.property,show (4#usize).val=4 from rfl] using hkv) hu]
      exact esum
    · rw [I2.update_read_frame b b1 k _ l.val (Ne.symm he) hu,eb l]
      have hiff : (l.val<k.val+1) ↔ l.val<k.val := by omega
      simp only [hiff]
  · rename_i hnot
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val<4 := hnot
    have he : k.val=4 := by omega
    intro l
    simpa only [he,show l.val<4 from l.isLt,↓reduceIte] using eb l

#print axioms internal_limb_add_loop
end I3
