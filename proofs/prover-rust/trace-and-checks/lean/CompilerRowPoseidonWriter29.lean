import CompilerRowPoseidonStmtEmpty29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-! Writer side: the lane layout `node_pre` / `node_absorb` build and the digest the written block exposes. -/


theorem node_pre_loop_val29 (platform : I1.PlatformWord64) (right : Array U32 8#usize) (pre0 res : Array U32 16#usize)
    (h : aspis_r0_block_writer_copies.node_pre_loop right pre0 0#usize = ok res) :
    (∀ k, k < 8 → res[8 + k]! = right[k]!) ∧ ∀ k, k < 8 → res[k]! = pre0[k]! := by
  unfold aspis_r0_block_writer_copies.node_pre_loop at h
  apply writer_read_invariant
    (fun p => aspis_r0_block_writer_copies.node_pre_loop.body right p.1 p.2)
    (fun p => p.2.val ≤ 8 ∧ (∀ k, k < p.2.val → p.1[8 + k]! = right[k]!) ∧
      ∀ k, (k < 8 ∨ p.2.val + 8 ≤ k) → p.1[k]! = pre0[k]!)
    (fun b => (∀ k, k < 8 → b[8 + k]! = right[k]!) ∧ ∀ k, k < 8 → b[k]! = pre0[k]!)
    ?_ pre0 0#usize res ⟨by change (0:Nat) ≤ 8; omega, fun k hk => by change k < 0 at hk; omega,
      fun k _ => rfl⟩ h
  intro a i r hi hh
  dsimp only at hi
  unfold aspis_r0_block_writer_copies.node_pre_loop.body at hh
  by_cases hl : i < 8#usize
  · have hl' : i.val < 8 := hl
    simp only [hl, ↓reduceIte, lift, bind_ok] at hh
    obtain ⟨x, hx, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨o, ho, hh⟩ := I1.bind_returns _ _ _ hh
    have hr := (Result.ok_injective hh).symm
    subst hr
    have rx := index_read _ _ _ hx
    have iv : (Usize.wrapping_add 8#usize i).val = 8 + i.val :=
      wrap_add_small platform 8#usize i (by simp only [show (8#usize).val = 8 from rfl]; omega)
    have uu := upd_val25 _ _ _ _ ho
    rw [iv] at uu
    have iv1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wrap_add_small platform i 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)
    show (Usize.wrapping_add i 1#usize).val ≤ 8 ∧ _ ∧ _
    rw [iv1]
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk
      by_cases hke : k = i.val
      · subst hke
        rw [uu, if_pos rfl, rx]
      · rw [uu, if_neg (by omega)]
        exact hi.2.1 k (by omega)
    · intro k hk
      rw [uu, if_neg (by omega)]
      exact hi.2.2 k (by omega)
  · have hl' : ¬ i.val < 8 := hl
    simp only [hl, ↓reduceIte] at hh
    have hr := (Result.ok_injective hh).symm
    subst hr
    show (∀ k, k < 8 → a[8 + k]! = right[k]!) ∧ ∀ k, k < 8 → a[k]! = pre0[k]!
    have : i.val = 8 := by omega
    exact ⟨fun k hk => hi.2.1 k (by omega), fun k hk => hi.2.2 k (Or.inl hk)⟩

theorem node_absorb_loop_val29 (platform : I1.PlatformWord64) (left : Array U32 8#usize) (ab0 res : Array U32 16#usize)
    (h : aspis_r0_block_writer_copies.node_absorb_loop left ab0 0#usize = ok res) :
    (∀ k, k < 8 → res[k]! = left[k]!) ∧ ∀ k, 8 ≤ k → res[k]! = ab0[k]! := by
  unfold aspis_r0_block_writer_copies.node_absorb_loop at h
  apply writer_read_invariant
    (fun p => aspis_r0_block_writer_copies.node_absorb_loop.body left p.1 p.2)
    (fun p => p.2.val ≤ 8 ∧ (∀ k, k < p.2.val → p.1[k]! = left[k]!) ∧
      ∀ k, p.2.val ≤ k → p.1[k]! = ab0[k]!)
    (fun b => (∀ k, k < 8 → b[k]! = left[k]!) ∧ ∀ k, 8 ≤ k → b[k]! = ab0[k]!)
    ?_ ab0 0#usize res ⟨by change (0:Nat) ≤ 8; omega, fun k hk => by change k < 0 at hk; omega,
      fun k _ => rfl⟩ h
  intro a i r hi hh
  dsimp only at hi
  unfold aspis_r0_block_writer_copies.node_absorb_loop.body at hh
  by_cases hl : i < 8#usize
  · have hl' : i.val < 8 := hl
    simp only [hl, ↓reduceIte, lift, bind_ok] at hh
    obtain ⟨x, hx, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨o, ho, hh⟩ := I1.bind_returns _ _ _ hh
    have hr := (Result.ok_injective hh).symm
    subst hr
    have rx := index_read _ _ _ hx
    have uu := upd_val25 _ _ _ _ ho
    have iv1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wrap_add_small platform i 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)
    show (Usize.wrapping_add i 1#usize).val ≤ 8 ∧ _ ∧ _
    rw [iv1]
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk
      by_cases hke : k = i.val
      · subst hke
        rw [uu, if_pos rfl, rx]
      · rw [uu, if_neg hke]
        exact hi.2.1 k (by omega)
    · intro k hk
      rw [uu, if_neg (by omega)]
      exact hi.2.2 k (by omega)
  · have hl' : ¬ i.val < 8 := hl
    simp only [hl, ↓reduceIte] at hh
    have hr := (Result.ok_injective hh).symm
    subst hr
    show (∀ k, k < 8 → a[k]! = left[k]!) ∧ ∀ k, 8 ≤ k → a[k]! = ab0[k]!
    have : i.val = 8 := by omega
    exact ⟨fun k hk => hi.2.1 k (by omega), fun k hk => hi.2.2 k (by omega)⟩

#print axioms node_pre_loop_val29
#print axioms node_absorb_loop_val29
end I2
