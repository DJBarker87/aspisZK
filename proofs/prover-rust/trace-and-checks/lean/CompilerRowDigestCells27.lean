import CompilerRowDigestEntry27
import CompilerRowScheduleRows26
import CompilerRowScheduleBank25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem node_kind_false27 (std : StdRangeInclusiveContains) (h : Usize)
    (hh : h.val < 4 ∨ (25 ≤ h.val ∧ h.val ≤ 32)) : node_kind h = ok false := by
  apply (node_kind_false_boundary h).mpr
  constructor <;> rw [inclusiveRow_draft std]
  all_goals
    have hn : ¬((4#usize) ≤ h ∧ h ≤ 24#usize) := by change ¬(4 ≤ h.val ∧ h.val ≤ 24); omega
    have hn' : ¬((33#usize) ≤ h ∧ h ≤ 56#usize) := by change ¬(33 ≤ h.val ∧ h.val ≤ 56); omega
    simp only [hn,hn',decide_false]

/-- Sponge blocks 26 (nullifier), 29 (recipient commitment, a transfer) and 32 (change): the bank's row 11, lanes 0..7,
is the block's digest. -/
theorem sponge_cell27 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) (h : Usize) (hh : h.val = 26 ∨ h.val = 29 ∨ h.val = 32)
    (hz : h.val = 29 → p.transfer = true) digest (hd : note_digest_r w p h = ok digest) :
    ∀ k, k < 8 → bankWord9 c k (16 * h.val + 11) = digest[k]! := by
  obtain ⟨_, hblk, _⟩ := parts_read platform w p pt hpt
  exact sponge_digest_bank_general12 platform c w p pt hs hpt hblk h (by omega)
    (node_kind_false27 std h (by omega)) (zero_kind_false26 std p h (fun hh2 => hz (by omega))) digest hd

theorem anchor_writer27 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) w p block current
    (hcur : tree_cur_r w p 24#usize = ok current) (hw : rust_writer_chain w p 56#usize = ok block) :
    ∀ k, k < 8 → block[176 + k]! = current[k]! := by
  have nk : node_kind 56#usize = ok true :=
    node_kind_true_draft std _ (Or.inr (by change 33 ≤ 56 ∧ 56 ≤ 56; omega))
  obtain ⟨left, right, hch⟩ := writer_children_exists12 w p 56#usize block nk hw
  have sub1 : Usize.wrapping_sub 24#usize 1#usize = 23#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_sub_small platform _ _ (by simp)]
    simp
  have sub33 : Usize.wrapping_sub 56#usize 33#usize = 23#usize := by
    apply UScalar.eq_of_val_eq
    rw [wrap_sub_small platform _ _ (by simp)]
    simp
  have hd : node_digest_r left right = ok current := by
    rw [tree_cur_r] at hcur
    have nz : ¬ ((24#usize) = 0#usize) := by
      intro e; have := congrArg UScalar.val e; simp at this
    simp only [nz, ↓reduceIte, lift, bind_ok, sub1] at hcur
    obtain ⟨c23, hc23, hcur⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨sib, hsib, hcur⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨bit, hbit, hcur⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨⟨l, r⟩, hord, hcur⟩ := I1.bind_returns _ _ _ hcur
    unfold children at hch
    have c1 : (4#usize) ≤ 56#usize := by change 4 ≤ 56; omega
    have c2 : ¬ ((56#usize) ≤ 24#usize) := by change ¬ (56 ≤ 24); omega
    have c3 : (54#usize) ≤ 56#usize := by change 54 ≤ 56; omega
    simp only [c1, c2, c3, ↓reduceIte, lift, bind_ok, sub33] at hch
    rw [hc23] at hch
    simp only [bind_ok] at hch
    rw [hsib] at hch
    simp only [bind_ok] at hch
    rw [hbit] at hch
    simp only [bind_ok] at hch
    rw [hord] at hch
    have pair := Result.ok_injective hch
    have le : l = left := congrArg Prod.fst pair
    have re : r = right := congrArg Prod.snd pair
    simpa only [Aeneas.Std.uncurry, le, re] using hcur
  exact writer_node_digest_read platform w p 56#usize block left right current nk hch hw hd

theorem anchor_cell27 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) current (hcur : tree_cur_r w p 24#usize = ok current) :
    ∀ k, k < 8 → bankWord9 c k (16 * 56 + 11) = current[k]! := by
  intro k hk
  obtain ⟨_, hblk, _⟩ := parts_read platform w p pt hpt
  rw [block_bank_word9 platform c w p pt hs hpt k (16 * 56 + 11) (by omega) (by omega)]
  have e1 : (16 * 56 + 11) / 16 = 56 := by omega
  have e2 : (16 * 56 + 11) % 16 = 11 := by omega
  rw [e1, e2]
  exact anchor_writer27 std platform w p _ current hcur (hblk 56#usize (by change 56 < 57; omega)) k hk

/-- `append_current_writer12` for the last append level 20 (producer block 53): the writer's row 11 is `app_cur_r 20`. -/
theorem append_current_writer27 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    w p (level : U32) current block (hl : level.val ≤ 20) (hz : level.val ≠ 0)
    (hcur : app_cur_r w p level = ok current)
    (hw : rust_writer_chain w p (appendProducer12 level) = ok block) :
    ∀ k, k < 8 → block[176+k]! = current[k]! := by
  have producer : (appendProducer12 level).val = 33 + level.val := usizen9_val _ (by omega)
  have nk : node_kind (appendProducer12 level) = ok true :=
    node_kind_true_draft std _ (Or.inr (by rw [producer]; omega))
  obtain ⟨left, right, hchildren⟩ := writer_children_exists12 w p (appendProducer12 level) block nk hw
  have zero : ¬ (level = 0#u32) := fun e => hz (by rw [e]; rfl)
  have digest : node_digest_r left right = ok current := by
    let prev := U32.wrapping_sub level 1#u32
    have pv : prev.val = level.val - 1 := I1.sub32_no_wrap level 1#u32 (by change 1 ≤ level.val; omega)
    have hp : prev.val < 20 := by rw [pv]; omega
    have node : appendProducer12 level = appendNode12 prev := by
      apply UScalar.eq_of_val_eq
      rw [producer, append_node_val12 prev hp, pv]
      omega
    rw [node, append_children_expr12 platform w p prev hp] at hchildren
    rw [app_cur_r] at hcur
    simp only [zero, ↓reduceIte, lift, bind_ok] at hcur
    obtain ⟨old, ho, hcur⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨sib, hs, hcur⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨bit, hb, hcur⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨⟨l, r⟩, hord, hcur⟩ := I1.bind_returns _ _ _ hcur
    change app_cur_r w p prev = ok old at ho
    change app_sib_r p prev = ok sib at hs
    change app_bit_r p prev = ok bit at hb
    rw [ho] at hchildren
    simp only [bind_ok] at hchildren
    rw [hs] at hchildren
    simp only [bind_ok] at hchildren
    rw [hb] at hchildren
    simp only [bind_ok] at hchildren
    rw [hord] at hchildren
    have pair := Result.ok_injective hchildren
    have le : l = left := congrArg Prod.fst pair
    have re : r = right := congrArg Prod.snd pair
    simpa only [le, re, Aeneas.Std.uncurry] using hcur
  exact writer_node_digest_read platform w p (appendProducer12 level) block left right current nk hchildren hw digest

theorem root_cell27 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) current (hcur : app_cur_r w p 20#u32 = ok current) :
    ∀ k, k < 8 → bankWord9 c k (16 * 53 + 11) = current[k]! := by
  intro k hk
  obtain ⟨_, hblk, _⟩ := parts_read platform w p pt hpt
  rw [block_bank_word9 platform c w p pt hs hpt k (16 * 53 + 11) (by omega) (by omega)]
  have e1 : (16 * 53 + 11) / 16 = 53 := by omega
  have e2 : (16 * 53 + 11) % 16 = 11 := by omega
  rw [e1, e2]
  have hv : appendProducer12 20#u32 = 53#usize := by
    have pv : (appendProducer12 20#u32).val = 33 + (20#u32).val := usizen9_val _ (by simp)
    apply UScalar.eq_of_val_eq
    rw [pv]
    rfl
  have hb53 := hblk 53#usize (by change 53 < 57; omega)
  rw [← hv] at hb53
  exact append_current_writer27 std platform w p 20#u32 current _ (by simp) (by simp) hcur hb53 k hk

#print axioms node_kind_false27
#print axioms sponge_cell27
#print axioms anchor_writer27
#print axioms anchor_cell27
#print axioms append_current_writer27
#print axioms root_cell27
end I2
