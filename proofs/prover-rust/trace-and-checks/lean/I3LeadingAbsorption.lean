import I3PoseidonFullPowerLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem leading_absorption_readback (platform : I1.PlatformWord64)
    (initial xor out : Array aspis_core.field.QM31 16#usize)
    (ci : ∀ q ∈ initial.val, CanonQM31 q) (cx : ∀ q ∈ xor.val, CanonQM31 q)
    (success : aspis_statement.state_only_poseidon.leading_pair_packed_loop {start:=0#usize,«end»:=8#usize} xor initial=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =if j.val<8 then absQM31 initial[j.val]!+absQM31 xor[j.val]! else absQM31 initial[j.val]! := by
  unfold aspis_statement.state_only_poseidon.leading_pair_packed_loop at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.leading_pair_packed_loop.body xor s.1 s.2)
    (fun s => s.1.end.val=8 ∧ s.1.start.val≤8 ∧ (∀ q ∈ s.2.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 s.2[j.val]! =if j.val< s.1.start.val then absQM31 initial[j.val]!+absQM31 xor[j.val]! else absQM31 initial[j.val]!)
    (fun b => (∀ q ∈ b.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 b[j.val]! =if j.val<8 then absQM31 initial[j.val]!+absQM31 xor[j.val]! else absQM31 initial[j.val]!) ?_
    ({start:=0#usize,«end»:=8#usize},initial) (by refine ⟨rfl,by simp,ci,?_⟩; intro j; simp) out success
  rintro ⟨it,b⟩ ⟨he,hs,cb,eb⟩ flow hh
  dsimp only at he hs cb eb
  unfold aspis_statement.state_only_poseidon.leading_pair_packed_loop.body at hh
  obtain ⟨⟨o,it1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    dsimp only
    have hend := small_next_none 8 (by decide) it it1 he hs hn
    exact ⟨cb,by intro j; simpa only [hend] using eb j⟩
  | some lane =>
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    obtain ⟨hlane,hstart,hend,hlt⟩ := small_next_some 8 (by decide) it it1 lane he hs hn
    have hlv : lane.val<16 := by rw [hlane]; omega
    have cq := I1.array_index_preserves CanonQM31 b cb lane q hq
    have cx' := I1.array_index_preserves CanonQM31 xor cx lane x hx
    obtain ⟨cv,ev⟩ := returned_total (qm31_add_refines q x cq cx') hv
    have eq : absQM31 q=absQM31 initial[lane.val]! := by
      rw [I2.index_read b lane q hq,eb ⟨lane.val,hlv⟩]
      have hnot : ¬lane.val< it.start.val := by rw [hlane]; omega
      exact ite_eq_right hnot
    have value : absQM31 v=absQM31 initial[lane.val]!+absQM31 xor[lane.val]! := by
      rw [ev,eq,I2.index_read xor lane x hx]
    refine ⟨by rw [hend]; exact he,by omega,array_update_predicate CanonQM31 b b1 lane v cb cv hu,?_⟩
    intro j
    rw [array_update_decode_i3 b b1 lane v hlv hu j.val]
    by_cases hj : j.val=lane.val
    · rw [ite_eq_left hj,value]
      have hjlt : j.val< it1.start.val := by rw [hstart]; rw [hlane] at hj; omega
      rw [ite_eq_left hjlt,hj]
    · rw [ite_eq_right hj,eb j]
      have hiff : (j.val< it1.start.val) ↔ (j.val< it.start.val) := by rw [hstart]; rw [hlane] at hj; omega
      simp only [hiff]

#print axioms leading_absorption_readback
end I3
