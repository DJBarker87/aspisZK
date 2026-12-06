import I3InternalShiftRow
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem internal_shift_loop (platform : I1.PlatformWord64)
    (initial out : Array aspis_core.field.QM31 16#usize) (full : Array U64 4#usize) (fullValue : QM31Exact)
    (ci : ∀ q ∈ initial.val, CanonQM31 q) (hf : ∀ l : Fin 4, full[l.val]!.val<2^41)
    (ef : ∀ l : Fin 4, (full[l.val]!.val : M31Exact)=limbProjection l fullValue)
    (success : aspis_statement.state_only_poseidon.internal_linear_lazy_loop1
      {start:=1#usize,«end»:=16#usize} initial full=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16, absQM31 out[j.val]! =(if j.val=0 then absQM31 initial[0]!
      else fullValue+(2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[j.val-1]!.val : Nat)*absQM31 initial[j.val]!) := by
  unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop1 at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body full s.1 s.2)
    (fun s => s.1.end.val=16 ∧ 1≤s.1.start.val ∧ s.1.start.val≤16 ∧
      (∀ q ∈ s.2.val, CanonQM31 q) ∧ ∀ j : Fin 16, absQM31 s.2[j.val]! =
      if 0<j.val ∧ j.val<s.1.start.val then fullValue+
        (2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[j.val-1]!.val : Nat)*absQM31 initial[j.val]!
      else absQM31 initial[j.val]!)
    (fun b => (∀ q ∈ b.val, CanonQM31 q) ∧ ∀ j : Fin 16, absQM31 b[j.val]! =
      if j.val=0 then absQM31 initial[0]! else fullValue+
        (2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[j.val-1]!.val : Nat)*absQM31 initial[j.val]!) ?_
    ({start:=1#usize,«end»:=16#usize},initial) (by
      refine ⟨rfl,by simp,by simp,ci,?_⟩
      intro j
      change _ = if 0<j.val ∧ j.val<1 then _ else _
      rw [ite_eq_right (by omega)]) out success
  rintro ⟨it,b⟩ ⟨he,hs0,hs,cb,eb⟩ flow hh
  dsimp only at he hs0 hs cb eb
  unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body at hh
  obtain ⟨⟨o,it1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    dsimp only
    have hend := small_next_none 16 (by decide) it it1 he hs hn
    refine ⟨cb,?_⟩
    intro j
    rw [eb j,hend]
    by_cases hj : j.val=0
    · rw [ite_eq_right (by omega),ite_eq_left hj,hj]
    · rw [ite_eq_left (by omega),ite_eq_right hj]
  | some lane =>
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨limbs,hl,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨raw,hr,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    dsimp only
    obtain ⟨hlane,hstart,hend,hlt⟩ := small_next_some 16 (by decide) it it1 lane he hs hn
    have hlanev : lane.val=it.start.val := congrArg (fun v : Usize => v.val) hlane
    have hlaneb : 1≤lane.val ∧ lane.val<16 := by rw [hlane]; omega
    obtain ⟨cv,ev⟩ := internal_shift_row platform full limbs raw lane q v fullValue hlaneb hf ef hl hr hv
    have eq : absQM31 q=absQM31 initial[lane.val]! := by
      have hnot : ¬(0<lane.val ∧ lane.val< it.start.val) := by omega
      rw [I2.index_read b lane q hq,eb ⟨lane.val,hlaneb.2⟩,ite_eq_right hnot]
    rw [eq] at ev
    refine ⟨by rw [hend]; exact he,by rw [hstart]; omega,by rw [hstart]; omega,
      array_update_predicate CanonQM31 b b1 lane v cb cv hu,?_⟩
    intro j
    rw [array_update_decode_i3 b b1 lane v hlaneb.2 hu j.val,hstart]
    by_cases hj : j.val=lane.val
    · rw [ite_eq_left hj,ite_eq_left (by rw [hj,hlane]; omega),hj,ev]
    · rw [ite_eq_right hj,eb j]
      have hiff : (0<j.val ∧ j.val< it.start.val+1) ↔ (0<j.val ∧ j.val< it.start.val) := by rw [hlane] at hj; omega
      simp only [hiff]

#print axioms internal_shift_loop
end I3
