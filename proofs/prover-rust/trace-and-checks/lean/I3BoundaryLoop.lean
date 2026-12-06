import I3BoundaryRemaining
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem boundary_loop_readback (s : Slice aspis_core.field.QM31) (initial out : Array U64 4#usize)
    (safe : ∀ l : Fin 4, initial[l.val]!.val+boundaryRemaining s 0 l<2^64)
    (success : aspis_core.state_only_sumcheck.state_only_boundary_sum_loop {slice:=s,i:=0} initial=ok out) :
    ∀ l : Fin 4, out[l.val]!.val=initial[l.val]!.val+boundaryRemaining s 0 l := by
  apply I1.loop_return_invariant
    (fun t => aspis_core.state_only_sumcheck.state_only_boundary_sum_loop.body t.1 t.2)
    (fun t => t.1.slice=s ∧ t.1.i≤s.length ∧ ∀ l : Fin 4,
      t.2[l.val]!.val+boundaryRemaining s t.1.i l=initial[l.val]!.val+boundaryRemaining s 0 l)
    (fun b => ∀ l : Fin 4, b[l.val]!.val=initial[l.val]!.val+boundaryRemaining s 0 l) ?_
    ({slice:=s,i:=0},initial) (by exact ⟨rfl,Nat.zero_le _,by intro l; rfl⟩) out success
  rintro ⟨it,b⟩ ⟨hs,hi,ev⟩ cf hh
  dsimp only at hs hi ev
  have hbody := hh
  unfold aspis_core.state_only_sumcheck.state_only_boundary_sum_loop.body at hh
  obtain ⟨⟨o,it1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    dsimp only
    have he := slice_next_none_i3 it it1 hn
    rw [hs] at he
    have hend : it.i=s.length := by omega
    intro l
    simpa [hend,boundaryRemaining] using ev l
  | some q =>
    simp only [lift,bind_ok] at hh
    obtain ⟨v0,r0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,u0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v1,r1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b2,u1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v2,r2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b3,u2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v3,r3,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b4,u3,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    obtain ⟨hs1,hi1,hlt,hq⟩ := slice_next_some_i3 it it1 q hn
    rw [hs] at hlt hq
    have rem : ∀ l : Fin 4, boundaryRemaining s it.i l=(limbWord q l.val).val+boundaryRemaining s (it.i+1) l := by
      intro l
      rw [boundaryRemaining_step s it.i l hlt,←hq]
    have hsafety : ∀ l : Fin 4, b[l.val]!.val+(limbWord q l.val).val<2^64 := by
      intro l
      have h := ev l
      rw [rem l] at h
      have hb := safe l
      omega
    have step := boundary_body_some it it1 q b b4 hn hsafety hbody
    refine ⟨hs1.trans hs,by omega,?_⟩
    intro l
    rw [step l,hi1]
    have h := ev l
    rw [rem l] at h
    omega

#print axioms boundary_loop_readback
end I3
