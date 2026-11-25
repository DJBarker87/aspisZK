import I3PoseidonMixRow
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem poseidon_mix_loop_readback (platform : I1.PlatformWord64)
    (original out : Array aspis_core.field.QM31 16#usize) (sums : Array (Array U64 4#usize) 4#usize)
    (hc : ∀ y ∈ original.val, CanonQM31 y)
    (esum : ∀ i l : Fin 4, (sums[i.val]!)[l.val]!.val=poseidonGroupSum original i.val l.val)
    (success : aspis_statement.state_only_poseidon.external_linear_lazy_loop1 original sums 0#usize=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =poseidonMix (fun i => absQM31 original[i]!) j.val := by
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body sums s.1 s.2)
    (fun s => s.2.val≤16 ∧ (∀ y ∈ s.1.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 s.1[j.val]! =if j.val<s.2.val then poseidonMix (fun i => absQM31 original[i]!) j.val
        else absQM31 original[j.val]!)
    (fun b => (∀ y ∈ b.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 b[j.val]! =poseidonMix (fun i => absQM31 original[i]!) j.val) ?_
    (original,0#usize) (by refine ⟨by simp,hc,?_⟩; intro j; simp) out success
  rintro ⟨b,k⟩ ⟨hk,cb,eb⟩ cf hh
  dsimp only at hk cb eb
  unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body
    aspis_statement.poseidon2.POSEIDON2_WIDTH at hh
  split at hh
  · rename_i hlt
    have hkv : k.val<16 := hlt
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨limbs,hlimbs,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨raw,hraw,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hu,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    dsimp only
    obtain ⟨cv,ev⟩ := poseidon_mix_row_readback platform original sums q v k limbs raw esum hlimbs hraw hv
    have eq : absQM31 q=absQM31 original[k.val]! := by
      rw [I2.index_read b k q hq,eb ⟨k.val,hkv⟩]
      simp
    rw [eq] at ev
    have evalue : absQM31 v=poseidonMix (fun i => absQM31 original[i]!) k.val := ev
    have knext : (Usize.wrapping_add k 1#usize).val=k.val+1 := by
      simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform k 1#usize (by simp; omega)
    refine ⟨by rw [knext]; omega,array_update_predicate CanonQM31 b b1 k v cb cv hu,?_⟩
    intro j
    rw [array_update_decode_i3 b b1 k v hkv hu j.val,knext]
    by_cases he : j.val=k.val
    · simp only [he,↓reduceIte,evalue,Nat.lt_succ_self]
    · rw [ite_eq_right he,eb j]
      have hiff : (j.val<k.val+1) ↔ j.val<k.val := by omega
      simp only [hiff]
  · rename_i hnot
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val<16 := hnot
    have he : k.val=16 := by omega
    exact ⟨cb,by intro j; simpa only [he,show j.val<16 from j.isLt,↓reduceIte] using eb j⟩

#print axioms poseidon_mix_loop_readback
end I3
