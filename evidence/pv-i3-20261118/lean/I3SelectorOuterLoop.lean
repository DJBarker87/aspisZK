import I3SelectorInitial
import I3SelectorIterator
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem selector_outer_loop (platform : I1.PlatformWord64)
    {N : Usize} (coordinates : Slice aspis_core.field.QM31)
    (initial out : Array aspis_core.field.QM31 N)
    (hN : N.val≤1024) (hsize : 2^coordinates.val.length≤N.val)
    (hc : ∀ q ∈ coordinates.val, CanonQM31 q) (hinit : ∀ q ∈ initial.val, CanonQM31 q)
    (einit : absQM31 initial[0]! =1)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
      {slice:=coordinates,i:=0} initial 1#usize=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j<2^coordinates.val.length →
      absQM31 out[j]! =selectorTree (fun k => absQM31 coordinates.val[k]!) coordinates.val.length j := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0 at success
  let values := fun (k : Nat) => absQM31 coordinates.val[k]!
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body s.1 s.2.1 s.2.2)
    (fun s => s.1.slice=coordinates ∧ s.1.i≤coordinates.val.length ∧ s.2.2.val=2^s.1.i ∧
      (∀ q ∈ s.2.1.val, CanonQM31 q) ∧ ∀ j, j<s.2.2.val → absQM31 s.2.1[j]! =selectorTree values s.1.i j)
    (fun b => (∀ q ∈ b.val, CanonQM31 q) ∧ ∀ j, j<2^coordinates.val.length →
      absQM31 b[j]! =selectorTree values coordinates.val.length j) ?_
    ({slice:=coordinates,i:=0},initial,1#usize) ?_ out success
  · rintro ⟨⟨slice,k⟩,b,len⟩ ⟨hs,hk,hlen,cb,eb⟩ cf hh
    dsimp only at hs hk hlen cb eb
    subst slice
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body at hh
    by_cases hlt : k<coordinates.val.length
    · rw [slice_iterator_step coordinates k hlt] at hh
      simp only [bind_ok] at hh
      obtain ⟨prepared,hprepared,hh⟩ := I1.bind_returns _ _ _ hh
      obtain ⟨b1,hb1,hh⟩ := I1.bind_returns _ _ _ hh
      simp only [lift,bind_ok] at hh
      cases Result.ok_injective hh
      dsimp only
      have ccoord : CanonQM31 coordinates.val[k] := hc _ (List.getElem_mem hlt)
      have eprepare := returned_total (prepare_qm31 coordinates.val[k] ccoord) hprepared
      have hdouble : 2*len.val≤N.val := by
        rw [hlen]
        have hpow : 2^(k+1)≤2^coordinates.val.length := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hpow
        omega
      obtain ⟨cb1,eb1⟩ := selector_expand_loop platform b b1 prepared (absQM31 coordinates.val[k]) len hdouble hN eprepare cb hb1
      have elen : (Usize.wrapping_mul len 2#usize).val=2^(k+1) := by
        rw [I2.wrap_mul_small platform len 2#usize (by simp; omega),hlen,pow_succ]
        rfl
      refine ⟨rfl,by omega,elen,cb1,?_⟩
      intro j hj
      have hj2 : j<2*len.val := by rw [elen,pow_succ] at hj; rw [hlen]; omega
      rw [eb1 j hj2]
      dsimp only [expandChild]
      rw [eb (j/2) (by omega),selectorTree]
      have cv : values k=absQM31 coordinates.val[k] := by
        dsimp only [values]
        rw [getElem!_pos coordinates.val k hlt]
      rw [cv]
    · rw [slice_iterator_done coordinates k (by omega)] at hh
      simp only [bind_ok] at hh
      cases Result.ok_injective hh
      have ek : k=coordinates.val.length := by omega
      exact ⟨cb,by intro j hj; simpa only [ek] using eb j (by rw [hlen,ek]; exact hj)⟩
  · dsimp only
    refine ⟨rfl,by omega,by simp,hinit,?_⟩
    intro j hj
    have he : j=0 := by change j<1 at hj; omega
    subst j
    simpa only [selectorTree,↓reduceIte] using einit

#print axioms selector_outer_loop
end I3
