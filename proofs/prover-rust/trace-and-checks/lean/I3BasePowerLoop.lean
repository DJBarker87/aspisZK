import I3BasePowerCell
import I3PoseidonFullPowerLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem base_full_power_loop_readback (platform : I1.PlatformWord64)
    (initial out : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize)
    (ci : ∀ q ∈ initial.val, CanonQM31 q) (cc : ∀ q ∈ constants.val, CanonM31 q)
    (success : aspis_statement.state_only_poseidon.full_round_m31_constants_loop
      {start:=0#usize,«end»:=16#usize} initial constants=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =(absQM31 initial[j.val]!+baseToQ (absM31 constants[j.val]!))^5 := by
  unfold aspis_statement.state_only_poseidon.full_round_m31_constants_loop at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body constants s.1 s.2)
    (fun s => s.1.end.val=16 ∧ s.1.start.val≤16 ∧ (∀ q ∈ s.2.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 s.2[j.val]! =if j.val<s.1.start.val then
        (absQM31 initial[j.val]!+baseToQ (absM31 constants[j.val]!))^5 else absQM31 initial[j.val]!)
    (fun b => (∀ q ∈ b.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 b[j.val]! =(absQM31 initial[j.val]!+baseToQ (absM31 constants[j.val]!))^5) ?_
    ({start:=0#usize,«end»:=16#usize},initial) (by refine ⟨rfl,by simp,ci,?_⟩; intro j; simp) out success
  rintro ⟨it,b⟩ ⟨he,hs,cb,eb⟩ flow hh
  dsimp only at he hs cb eb
  unfold aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body at hh
  obtain ⟨⟨o,it1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    dsimp only
    have hend := small_next_none 16 (by decide) it it1 he hs hn
    exact ⟨cb,by intro j; simpa only [hend,show j.val<16 from j.isLt,↓reduceIte] using eb j⟩
  | some lane =>
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨c,hc,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨m,hm,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨⟨old,back⟩,hmut,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨reread,hread,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨powered,hpower,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hwrite,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    obtain ⟨hlane,hstart,hend,hlt⟩ := small_next_some 16 (by decide) it it1 lane he hs hn
    have hlv : lane.val<16 := by rw [hlane]; exact hlt
    obtain ⟨cb1,eb1⟩ := base_power_cell b b1 constants lane q old reread powered c m back hlv cb cc hq hc hm hmut hread hpower hwrite
    have eq : absQM31 b[lane.val]! =absQM31 initial[lane.val]! := by
      have hnot : ¬lane.val < it.start.val := by rw [hlane]; omega
      simpa only [hnot,↓reduceIte] using eb ⟨lane.val,hlv⟩
    refine ⟨by rw [hend]; exact he,by omega,cb1,?_⟩
    intro j
    rw [eb1 j,eq]
    by_cases hj : j.val=lane.val
    · rw [ite_eq_left hj]
      have hjlt : j.val < it1.start.val := by rw [hstart]; rw [hlane] at hj; omega
      rw [ite_eq_left hjlt,hj]
    · rw [ite_eq_right hj,eb j]
      have hiff : (j.val < it1.start.val) ↔ (j.val < it.start.val) := by rw [hstart]; rw [hlane] at hj; omega
      simp only [hiff]

theorem packed_base_power_loop_attachment (iter : core.ops.range.Range Usize)
    (state : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize) :
    aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop iter state constants=
      aspis_statement.state_only_poseidon.full_round_m31_constants_loop iter state constants := by
  unfold aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop
    aspis_statement.state_only_poseidon.full_round_m31_constants_loop
  congr 1

#print axioms base_full_power_loop_readback
#print axioms packed_base_power_loop_attachment
end I3
