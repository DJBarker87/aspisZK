import I3PoseidonGroups
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem external_group_loop_readback (platform : I1.PlatformWord64)
    (initial out : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ y ∈ initial.val, CanonQM31 y)
    (success : aspis_statement.state_only_poseidon.external_linear_lazy_loop0 initial 0#usize=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =matrixGroups (fun i => absQM31 initial[i]!) 4 j.val := by
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body s.1 s.2)
    (fun s => s.2.val≤4 ∧ (∀ y ∈ s.1.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 s.1[j.val]! =matrixGroups (fun i => absQM31 initial[i]!) s.2.val j.val)
    (fun b => (∀ y ∈ b.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 b[j.val]! =matrixGroups (fun i => absQM31 initial[i]!) 4 j.val) ?_
    (initial,0#usize) (by exact ⟨by simp,hc,by intro j; rfl⟩) out success
  rintro ⟨b,k⟩ ⟨hk,cb,eb⟩ cf hh
  dsimp only at hk cb eb
  have hbody := hh
  unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body at hh
  split at hh
  · rename_i hlt
    have hkv : k.val<4 := hlt
    simp only [lift,bind_ok] at hh
    obtain ⟨q0,r0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q1,r1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q2,r2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q3,r3,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q4,rq4,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨la0,hla0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q5,rq5,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨la1,hla1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q6,rq6,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨la2,hla2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q7,rq7,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨la3,hla3,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v0,h0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,u0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v1,h1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b2,u1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v2,h2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b3,u2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v3,h3,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b4,u3,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    obtain ⟨knext,cb4,eb4⟩ := external_group_step platform b b4 k _ hkv cb hbody
    refine ⟨by rw [knext]; omega,cb4,?_⟩
    intro j
    rw [eb4 j,knext]
    exact matrixGroup_congr _ _ k.val j.val hkv j.isLt (by intro i hi; exact eb ⟨i,hi⟩)
  · rename_i hnot
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val<4 := hnot
    have he : k.val=4 := by omega
    exact ⟨cb,by intro j; simpa only [he] using eb j⟩

#print axioms external_group_loop_readback
end I3
