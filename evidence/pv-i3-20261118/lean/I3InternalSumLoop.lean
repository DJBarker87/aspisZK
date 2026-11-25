import I3InternalSumModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem internal_sum_loop (platform : I1.PlatformWord64)
    (state : Array aspis_core.field.QM31 16#usize) (out : Array U64 4#usize)
    (success : aspis_statement.state_only_poseidon.internal_linear_lazy_loop0 state
      (Array.repeat 4#usize 0#u64) 1#usize=ok out) :
    ∀ l : Fin 4, out[l.val]!.val=internalPartialSum state 15 l.val := by
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body state s.1 s.2)
    (fun s => 1≤s.2.val ∧ s.2.val≤16 ∧ ∀ l : Fin 4,
      s.1[l.val]!.val=internalPartialSum state (s.2.val-1) l.val)
    (fun b => ∀ l : Fin 4, b[l.val]!.val=internalPartialSum state 15 l.val) ?_
    (Array.repeat 4#usize 0#u64,1#usize) (by
      refine ⟨by simp,by simp,?_⟩
      intro l
      fin_cases l <;> rfl) out success
  rintro ⟨b,k⟩ ⟨hk0,hk,eb⟩ flow hh
  dsimp only at hk0 hk eb
  unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body
    aspis_statement.poseidon2.POSEIDON2_WIDTH at hh
  split at hh
  · rename_i hlt
    have hkv : k.val<16 := hlt
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨limbs,hl,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hb1,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    dsimp only
    have bound : ∀ l : Fin 4, b[l.val]!.val<2^40 := by
      intro l
      rw [eb l]
      exact internalPartialSum_bound state (k.val-1) l.val (by omega)
    have eb1 := internal_limb_add_loop platform b b1 limbs bound hb1
    have el := extension_limbs_readback q limbs hl
    have eq := I2.index_read state k q hq
    have knext : (Usize.wrapping_add k 1#usize).val=k.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform k 1#usize (by simp; omega)
    refine ⟨by rw [knext]; omega,by rw [knext]; omega,?_⟩
    intro l
    rw [knext,show k.val+1-1=k.val by omega,eb1 l,eb l,el l,eq]
    have hkpred : k.val=(k.val-1)+1 := by omega
    conv_rhs => rw [hkpred,internalPartialSum_succ]
    rw [←hkpred]
  · rename_i hnot
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val<16 := hnot
    have he : k.val=16 := by omega
    intro l
    simpa only [he,show 16-1=15 from rfl] using eb l

#print axioms internal_sum_loop
end I3
