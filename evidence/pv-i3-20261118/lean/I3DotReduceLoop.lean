import I3DotReduceStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem dot_reduce_loop (raw sums out : Array U64 4#usize) (B : Nat)
    (hB : B ≤ 2^39) (hb : ∀ l : Fin 4, sums[l.val]!.val < B)
    (success : aspis_core.field.qm31_m31_dot_loop1_loop1
      { start := 0#usize, «end» := 4#usize } sums raw=ok out) :
    (∀ l : Fin 4, out[l.val]!.val < B+P) ∧
    ∀ l : Fin 4, (out[l.val]!.val : M31Exact)=
      (sums[l.val]!.val : M31Exact)+(raw[l.val]!.val : M31Exact) := by
  apply I1.loop_return_invariant
    (fun s => aspis_core.field.qm31_m31_dot_loop1_loop1.body raw s.1 s.2)
    (fun s => s.1.end.val=4 ∧ s.1.start.val ≤ 4 ∧ ∀ l : Fin 4,
      if l.val < s.1.start.val then
        s.2[l.val]!.val < B+P ∧ (s.2[l.val]!.val : M31Exact)=
          (sums[l.val]!.val : M31Exact)+(raw[l.val]!.val : M31Exact)
      else s.2[l.val]! = sums[l.val]!)
    (fun b => (∀ l : Fin 4, b[l.val]!.val < B+P) ∧ ∀ l : Fin 4,
      (b[l.val]!.val : M31Exact)=(sums[l.val]!.val : M31Exact)+(raw[l.val]!.val : M31Exact))
    ?_ ({ start := 0#usize, «end» := 4#usize },sums) (by simp)
    out success
  rintro ⟨it,b⟩ ⟨he,hs,eb⟩ flow hh
  dsimp only at he hs eb
  have hh0 := hh
  unfold aspis_core.field.qm31_m31_dot_loop1_loop1.body at hh
  obtain ⟨next,hn,hh⟩ := I1.bind_returns _ _ _ hh
  rcases next with ⟨o,it1⟩
  cases o with
  | none =>
    have hd := small_next_none 4 (by decide) it it1 he hs hn
    cases Result.ok_injective hh
    constructor
    · intro l
      have e : b[l.val]!.val < B+P ∧ (b[l.val]!.val : M31Exact)=
          (sums[l.val]!.val : M31Exact)+(raw[l.val]!.val : M31Exact) := by
        simpa only [hd,if_pos l.isLt] using eb l
      exact e.1
    · intro l
      have e : b[l.val]!.val < B+P ∧ (b[l.val]!.val : M31Exact)=
          (sums[l.val]!.val : M31Exact)+(raw[l.val]!.val : M31Exact) := by
        simpa only [hd,if_pos l.isLt] using eb l
      exact e.2
  | some k =>
    obtain ⟨ek,ek1,ee,hlt⟩ := small_next_some 4 (by decide) it it1 k he hs hn
    have hk : k.val < 4 := by simpa [ek] using hlt
    have old : b[k.val]! = sums[k.val]! := by
      simpa only [ek,lt_self_iff_false,if_false] using eb ⟨k.val,hk⟩
    simp only [lift,bind_ok] at hh
    obtain ⟨r,hr,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨m,hm,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨s,hrs,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    obtain ⟨frame,bound,read⟩ := dot_reduce_step raw b b1 it it1 k hk
      (by rw [old]; exact (hb ⟨k.val,hk⟩).trans_le (by omega)) hn hh0
    rw [old] at bound read
    refine ⟨by rw [ee]; exact he,by rw [ek1]; omega,?_⟩
    intro l
    by_cases hl : l.val=k.val
    · rw [if_pos (by rw [hl,ek,ek1]; omega)]
      constructor
      · simpa only [hl] using bound.trans_le (Nat.add_le_add_right (Nat.le_of_lt (hb ⟨k.val,hk⟩)) P)
      · simpa only [hl,old] using read
    · have ef := frame l.val hl
      rw [ef]
      have ec : (l.val < it1.start.val) ↔ (l.val < it.start.val) := by rw [ek1]; rw [ek] at hl; omega
      simpa only [ec] using eb l

#print axioms dot_reduce_loop
end I3
