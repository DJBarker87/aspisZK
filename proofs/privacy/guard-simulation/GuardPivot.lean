import GuardBase

namespace PVGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis

def cell (m : Mat) (r c : Nat) : F := m.val[r]!.val[c]!

theorem array_index_bang {α : Type} [Inhabited α] {n : Usize}
    (a : Array α n) (i : Usize) (h : i.val < a.length) :
    Array.index_usize a i = ok a.val[i.val]! := by
  rw [array_index a i h]
  exact congrArg ok (getElem!_pos a.val i.val h).symm

theorem pivot_read (m : Mat) (col pivot : Usize)
    (hc : col.val < 5) (hp : pivot.val < 4) :
    (do let r ← Array.index_usize m pivot
        Array.index_usize r col) = ok (cell m pivot.val col.val) := by
  rw [array_index_bang m pivot (by simpa [Array.length_eq] using hp), bind_ok]
  rw [array_index_bang _ col (by simpa [Array.length_eq] using hc)]
  rfl

/-- The actual pivot-search loop returns the first nonzero word or 4, and
never indexes a fifth row. No arithmetic refinement is needed for this fact. -/
theorem pivot_search (PlatformWord64 : Word64) (m : Mat)
    (col start : Usize) (hc : col.val < 5) (hs : start.val ≤ 4) :
    ∃ p, prover.extra_mask_full_rank_loop1_loop0 m col start = ok p ∧
      start.val ≤ p.val ∧ p.val ≤ 4 ∧
      (∀ j, start.val ≤ j → j < p.val → cell m j col.val = aspis_core.field.M31.ZERO) ∧
      (p.val = 4 ∨ cell m p.val col.val ≠ aspis_core.field.M31.ZERO) := by
  let I := fun p : Usize => start.val ≤ p.val ∧ p.val ≤ 4 ∧
    ∀ j, start.val ≤ j → j < p.val → cell m j col.val = aspis_core.field.M31.ZERO
  let P := fun p : Usize => I p ∧
    (p.val = 4 ∨ cell m p.val col.val ≠ aspis_core.field.M31.ZERO)
  let measure : Usize → Nat := fun p => 4-p.val
  have step : ∀ p, I p → ∃ c,
      prover.extra_mask_full_rank_loop1_loop0.body m col p = ok c ∧
      match c with
      | .cont q => I q ∧ measure q < measure p
      | .done q => P q := by
    intro p hp
    by_cases ht : p < 4#usize
    · have hpn : p.val < 4 := by scalar_tac
      have hr := array_index_bang m p (by simpa [Array.length_eq] using hpn)
      have hv := array_index_bang (m.val[p.val]!) col (by simpa [Array.length_eq] using hc)
      by_cases hz : cell m p.val col.val = aspis_core.field.M31.ZERO
      · let q := Usize.wrapping_add p 1#usize
        have hq : q.val = p.val+1 := next_val PlatformWord64 p (by omega)
        refine ⟨.cont q, ?_, ?_⟩
        · simp only [prover.extra_mask_full_rank_loop1_loop0.body, ht, ite_true, hr, hv,
            aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_ok, lift]
          change (if decide (cell m p.val col.val = aspis_core.field.M31.ZERO) = true then _ else _) = _
          simp only [hz, decide_true, ite_true, q]
        · refine ⟨⟨by dsimp [I] at hp ⊢; omega,
            by dsimp [I] at hp ⊢; omega, ?_⟩, by dsimp [measure]; omega⟩
          intro j hj hjq
          by_cases hjp : j < p.val
          · exact hp.2.2 j hj hjp
          · have he : j = p.val := by omega
            simpa only [he] using hz
      · refine ⟨.done p, ?_, hp, Or.inr hz⟩
        simp only [prover.extra_mask_full_rank_loop1_loop0.body, ht, ite_true, hr, hv,
          aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_ok]
        change (if decide (cell m p.val col.val = aspis_core.field.M31.ZERO) = true then _ else _) = _
        simp only [hz, decide_false, Bool.false_eq_true, ite_false]
    · refine ⟨.done p, ?_, hp, Or.inl ?_⟩
      · simp [prover.extra_mask_full_rank_loop1_loop0.body, ht]
      · have : ¬ p.val < 4 := by simpa using ht
        dsimp [I] at hp
        omega
  obtain ⟨p, he, hi, hp⟩ := loop_total
    (prover.extra_mask_full_rank_loop1_loop0.body m col) I
    measure P (by
      intro s hs
      obtain ⟨c, hc, hp⟩ := step s hs
      refine ⟨c, hc, ?_⟩
      cases c with
      | cont t => exact hp
      | done a => exact hp) start ⟨Nat.le_refl _, hs, by intro j hj hj'; omega⟩
  exact ⟨p, he, hi.1, hi.2.1, hi.2.2, hp⟩

#print axioms array_index_bang
#print axioms pivot_read
#print axioms pivot_search
end PVGuard
