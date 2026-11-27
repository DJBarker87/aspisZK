import I3ReconstructModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem reconstruct_loop_readback (platform : I1.PlatformWord64) (view : SixteenQ)
    (initial out : aspis_core.field.QM31) (k0 : Usize) (hk0 : k0.val ≤ 9)
    (ci : CanonQM31 initial) (cv : ∀ q ∈ view.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 16 → (p j).eval x=absQM31 view[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop view initial k0=ok out) :
    CanonQM31 out ∧ absQM31 out=absQM31 initial*2^k0.val+(reconstructionPolynomial p k0.val).eval x := by
  apply I1.loop_return_invariant
    (fun state => aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body view state.1 state.2)
    (fun state => state.2.val ≤ k0.val ∧ CanonQM31 state.1 ∧
      absQM31 state.1*2^state.2.val+(reconstructionPolynomial p state.2.val).eval x=
        absQM31 initial*2^k0.val+(reconstructionPolynomial p k0.val).eval x)
    (fun q => CanonQM31 q ∧ absQM31 q=absQM31 initial*2^k0.val+(reconstructionPolynomial p k0.val).eval x)
    ?_ (initial,k0) ⟨le_rfl,ci,rfl⟩ out success
  rintro ⟨acc,k⟩ ⟨hk,ca,ea⟩ flow hh
  dsimp only at hk ca ea
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body at hh
  by_cases hpos : k > 0#usize
  · simp only [hpos,ite_true,lift,bind_ok] at hh
    obtain ⟨double,hdouble,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨value,hvalue,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    let next := Usize.wrapping_sub k 1#usize
    have eNext : next.val+1=k.val := by
      have hkpos : 0 < k.val := hpos
      have e := I2.wrap_sub_small platform k 1#usize (by simp; omega)
      change next.val=k.val-1 at e
      omega
    obtain ⟨cd,ed⟩ := returned_total (qm31_add_refines acc acc ca ca) hdouble
    obtain ⟨cq,eq⟩ := selector_index_polynomial view cv p x ep next (by omega) q hq
    obtain ⟨co,eo⟩ := returned_total (qm31_add_refines double q cd cq) hvalue
    refine ⟨by change next.val ≤ k0.val; omega,co,?_⟩
    change absQM31 value*2^next.val+(reconstructionPolynomial p next.val).eval x=_
    rw [eo,ed,eq,reconstruction_horner_step,eNext]
    exact ea
  · simp only [hpos,ite_false] at hh
    cases Result.ok_injective hh
    have hz : k.val=0 := by have h : ¬k.val > 0 := hpos; omega
    exact ⟨ca,by simpa [hz,reconstructionPolynomial] using ea⟩

#print axioms reconstruct_loop_readback
end I3
