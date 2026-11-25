import I3PoseidonExternalPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem full_round_power_loop_readback (platform : I1.PlatformWord64)
    (initial constants out : Array aspis_core.field.QM31 16#usize)
    (hi : ∀ y ∈ initial.val, CanonQM31 y) (hc : ∀ y ∈ constants.val, CanonQM31 y)
    (success : aspis_statement.state_only_poseidon.full_round_loop {start:=0#usize,«end»:=16#usize} initial constants=ok out) :
    (∀ y ∈ out.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(absQM31 initial[j.val]!+absQM31 constants[j.val]!)^5 := by
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.full_round_loop.body constants s.1 s.2)
    (fun s => s.1.end.val=16 ∧ s.1.start.val≤16 ∧ (∀ y ∈ s.2.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 s.2[j.val]! =if j.val<s.1.start.val then (absQM31 initial[j.val]!+absQM31 constants[j.val]!)^5
        else absQM31 initial[j.val]!)
    (fun b => (∀ y ∈ b.val, CanonQM31 y) ∧ ∀ j : Fin 16,
      absQM31 b[j.val]! =(absQM31 initial[j.val]!+absQM31 constants[j.val]!)^5) ?_
    ({start:=0#usize,«end»:=16#usize},initial) (by refine ⟨rfl,by simp,hi,?_⟩; intro j; simp) out success
  rintro ⟨it,b⟩ ⟨he,hs,cb,eb⟩ cf hh
  dsimp only at he hs cb eb
  unfold aspis_statement.state_only_poseidon.full_round_loop.body at hh
  obtain ⟨⟨o,it1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    dsimp only
    have hend := small_next_none 16 (by decide) it it1 he hs hn
    exact ⟨cb,by intro j; simpa only [hend,show j.val<16 from j.isLt,↓reduceIte] using eb j⟩
  | some lane =>
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨c,hc0,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨sum,hsum,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    obtain ⟨hlane,hstart,hend,hlt⟩ := small_next_some 16 (by decide) it it1 lane he hs hn
    have hlv : lane.val<16 := by rw [hlane]; exact hlt
    have cq := I1.array_index_preserves CanonQM31 b cb lane q hq
    have cc := I1.array_index_preserves CanonQM31 constants hc lane c hc0
    obtain ⟨cs,es⟩ := returned_total (qm31_add_refines q c cq cc) hsum
    obtain ⟨cv,ev⟩ := returned_total (poseidon_pow5_refines sum cs) hv
    have eq : absQM31 q=absQM31 initial[lane.val]! := by
      rw [I2.index_read b lane q hq,eb ⟨lane.val,hlv⟩]
      have hnot : ¬lane.val< it.start.val := by rw [hlane]; omega
      exact ite_eq_right hnot
    have value : absQM31 v=(absQM31 initial[lane.val]!+absQM31 constants[lane.val]!)^5 := by
      rw [ev,es,eq,I2.index_read constants lane c hc0]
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

#print axioms full_round_power_loop_readback
end I3
