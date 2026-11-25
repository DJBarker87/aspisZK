import CompilerRowPoseidonRows25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_block_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem repeat_read25 {α : Type} [Inhabited α] {n : Usize} (x : α) (k : Nat) (hk : k < n.val) :
    (Array.repeat n x)[k]! = x := by
  simp [Array.getElem!_Nat_eq, Array.repeat, List.getElem!_eq_getElem?_getD, hk]

theorem node_pre_loop_zero25 (platform : I1.PlatformWord64) (right : Array U32 8#usize)
    (pre out : Array U32 16#usize) (h0 : ∀ k, k < 8 → pre[k]! = 0#u32)
    (h : node_pre_loop right pre 0#usize = ok out) : ∀ k, k < 8 → out[k]! = 0#u32 := by
  apply writer_read_invariant
    (fun p => node_pre_loop.body right p.1 p.2)
    (fun p => p.2.val ≤ 8 ∧ ∀ k, k < 8 → p.1[k]! = 0#u32)
    (fun b => ∀ k, k < 8 → b[k]! = 0#u32)
    ?_ pre 0#usize out ⟨by change (0:Nat) ≤ 8; decide, h0⟩ h
  intro b lane res hi hh
  dsimp only at hi
  unfold node_pre_loop.body at hh
  split at hh
  · rename_i hl
    change lane.val < 8 at hl
    simp only [lift, bind_ok] at hh
    obtain ⟨x, hx, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b', hu, hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have e := wrap_add_small platform 8#usize lane (by simp only [show (8#usize).val = 8 from rfl]; omega)
    have hn := wrap_add_small platform lane 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)
    dsimp only
    refine ⟨by rw [hn]; change lane.val + 1 ≤ 8; omega, ?_⟩
    intro k hk
    rw [update_read_frame b b' _ x k (by rw [e]; simp only [show (8#usize).val = 8 from rfl]; omega) hu]
    exact hi.2 k hk
  · rename_i hl
    cases Result.ok_injective hh
    exact hi.2

theorem node_pre_zero25 (platform : I1.PlatformWord64) (right : Array U32 8#usize) (pre : Array U32 16#usize)
    (h : node_pre right = ok pre) : ∀ k, k < 8 → pre[k]! = 0#u32 := by
  unfold node_pre at h
  obtain ⟨p1, hp1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨x, hx, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨y, hy, h⟩ := I1.bind_returns _ _ _ h
  have z := node_pre_loop_zero25 platform right _ p1 (fun k hk => repeat_read25 0#u32 k (by simp only [show (16#usize).val = 16 from rfl]; omega)) hp1
  intro k hk
  rw [update_read_frame p1 pre _ y k (by simp only [show (15#usize).val = 15 from rfl]; omega) h]
  exact z k hk

theorem node_absorb_loop_zero25 (platform : I1.PlatformWord64) (left : Array U32 8#usize)
    (ab out : Array U32 16#usize) (h0 : ∀ k, 8 ≤ k → k < 16 → ab[k]! = 0#u32)
    (h : node_absorb_loop left ab 0#usize = ok out) : ∀ k, 8 ≤ k → k < 16 → out[k]! = 0#u32 := by
  apply writer_read_invariant
    (fun p => node_absorb_loop.body left p.1 p.2)
    (fun p => p.2.val ≤ 8 ∧ ∀ k, 8 ≤ k → k < 16 → p.1[k]! = 0#u32)
    (fun b => ∀ k, 8 ≤ k → k < 16 → b[k]! = 0#u32)
    ?_ ab 0#usize out ⟨by change (0:Nat) ≤ 8; decide, h0⟩ h
  intro b lane res hi hh
  dsimp only at hi
  unfold node_absorb_loop.body at hh
  split at hh
  · rename_i hl
    change lane.val < 8 at hl
    simp only [lift, bind_ok] at hh
    obtain ⟨x, hx, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b', hu, hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have hn := wrap_add_small platform lane 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)
    dsimp only
    refine ⟨by rw [hn]; change lane.val + 1 ≤ 8; omega, ?_⟩
    intro k hk1 hk2
    rw [update_read_frame b b' _ x k (by omega) hu]
    exact hi.2 k hk1 hk2
  · rename_i hl
    cases Result.ok_injective hh
    exact hi.2

theorem node_absorb_zero25 (platform : I1.PlatformWord64) (left : Array U32 8#usize) (ab : Array U32 16#usize)
    (h : node_absorb left = ok ab) : ∀ k, 8 ≤ k → k < 16 → ab[k]! = 0#u32 := by
  unfold node_absorb at h
  exact node_absorb_loop_zero25 platform left _ ab (fun k _ hk => repeat_read25 0#u32 k (by simpa using hk)) h

/-- A node block (kinds 4..24 and 33..56) writes zeros in the rate lanes of its first row and in the upper
lanes of its absorb row: the cell-level facts behind the schedule's rate-initial and node-absorption lanes. -/
theorem node_block_zero25 (platform : I1.PlatformWord64) w p h block left right
    (hkind : node_kind h = ok true) (hchildren : children w p h = ok (left, right))
    (hwrite : rust_writer_chain w p h = ok block) :
    (∀ k, k < 8 → block[k]! = 0#u32) ∧ ∀ k, 8 ≤ k → k < 16 → block[192 + k]! = 0#u32 := by
  obtain ⟨_, _, _, pre, ab, rounds, hpre, hab, hperm, hblock, _⟩ :=
    writer_node_read platform w p h block left right hkind hchildren hwrite
  have rd := write_block_read25 platform pre ab rounds block hblock
  refine ⟨fun k hk => ?_, fun k h1 h2 => ?_⟩
  · rw [rd.1 k (by omega)]; exact node_pre_zero25 platform right pre hpre k hk
  · rw [rd.2.1 k h2]; exact node_absorb_zero25 platform left ab hab k h1 h2

end I2
