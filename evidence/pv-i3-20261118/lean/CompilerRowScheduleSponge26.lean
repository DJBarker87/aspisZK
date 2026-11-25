import CompilerRowScheduleBank25
import SpongeBank12
import CarryWriter12
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_block_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem sclen_two26 (h : Usize) (hh : h.val = 3 ∨ h.val = 29 ∨ h.val = 32) : sclen h = ok 2#usize := by
  unfold sclen
  rcases hh with hh | hh | hh
  · have e : h = 3#usize := UScalar.eq_of_val_eq (by rw [hh]; rfl)
    subst e; simp
  · have e : h = 29#usize := UScalar.eq_of_val_eq (by rw [hh]; rfl)
    subst e; simp
  · have e : h = 32#usize := UScalar.eq_of_val_eq (by rw [hh]; rfl)
    subst e; simp

theorem sclen_eight26 (h : Usize) (h3 : h.val ≠ 3) (h29 : h.val ≠ 29) (h32 : h.val ≠ 32) :
    sclen h = ok 8#usize := by
  unfold sclen
  have n3 : h ≠ 3#usize := fun e => h3 (by rw [e]; rfl)
  have n29 : h ≠ 29#usize := fun e => h29 (by rw [e]; rfl)
  have n32 : h ≠ 32#usize := fun e => h32 (by rw [e]; rfl)
  simp [n3, n29, n32]

/-- Lanes of the absorb array at or beyond the chunk length, and beyond lane 8, are zero. -/
theorem sponge_absorb_zero26 (platform : I1.PlatformWord64) chunk len ab
    (h : sponge_absorb chunk len = ok ab) :
    ∀ k, k < 16 → (len.val ≤ k ∨ 8 ≤ k) → ab[k]! = 0#u32 := by
  unfold sponge_absorb sponge_absorb_loop at h
  apply I1.loop_return_invariant
    (fun s => sponge_absorb_loop.body chunk len s.1 s.2)
    (fun s => s.2.val ≤ 8 ∧ ∀ k, k < 16 → (len.val ≤ k ∨ 8 ≤ k) → s.1[k]! = 0#u32)
    (fun out => ∀ k, k < 16 → (len.val ≤ k ∨ 8 ≤ k) → out[k]! = 0#u32)
    ?_ (Array.repeat 16#usize 0#u32, 0#usize)
    ⟨by simp, fun k hk _ => repeat_read25 0#u32 k (by simpa using hk)⟩ ab h
  rintro ⟨b, i⟩ ⟨hi, old⟩ cf hh
  dsimp only at hi old
  unfold sponge_absorb_loop.body at hh
  by_cases hit : i < 8#usize
  · simp only [hit, ↓reduceIte] at hh
    obtain ⟨b', hb, hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift, bind_ok] at hh
    cases Result.ok_injective hh
    have step := wrap_add_small platform i 1#usize (by simp; change i.val < 8 at hit; omega)
    refine ⟨by rw [step]; change i.val + 1 ≤ 8; change i.val < 8 at hit; omega, ?_⟩
    intro k hk hlen
    by_cases use : i < len
    · simp only [use, ↓reduceIte] at hb
      obtain ⟨x, hx, hb⟩ := I1.bind_returns _ _ _ hb
      have huse : i.val < len.val := use
      have hne : i.val ≠ k := by
        change i.val < 8 at hit
        omega
      rw [update_read_frame b b' i x k hne hb]
      exact old k hk hlen
    · simp only [use, ↓reduceIte] at hb
      cases Result.ok_injective hb
      exact old k hk hlen
  · simp only [hit, ↓reduceIte] at hh
    cases Result.ok_injective hh
    exact old

theorem sponge_init_read26 D L pre (h : sponge_init D L = ok pre) :
    ∀ k, k < 16 → pre[k]! = if k = 8 then D else if k = 9 then L else 0#u32 := by
  unfold sponge_init at h
  obtain ⟨s1, h1, h⟩ := I1.bind_returns _ _ _ h
  intro k hk
  by_cases k9 : k = 9
  · subst k9
    have e := update_read_written s1 pre 9#usize L (by simp [Array.length]) h
    simp at e ⊢
    exact e
  · rw [update_read_frame s1 pre 9#usize L k (by simpa using (Ne.symm k9)) h]
    by_cases k8 : k = 8
    · subst k8
      have e := update_read_written _ s1 8#usize D (by simp [Array.length]) h1
      simp at e ⊢
      exact e
    · rw [update_read_frame _ s1 8#usize D k (by simpa using (Ne.symm k8)) h1]
      rw [repeat_read25 0#u32 k (by simpa using hk)]
      simp [k8, k9]

theorem writer_sponge_full26 (platform : I1.PlatformWord64) w p h block
    (hkind : node_kind h = ok false) (hzero : zero_kind p h = ok false)
    (hwrite : rust_writer_chain w p h = ok block) :
    ∃ pre chunk len ab, sponge_pre w p h = ok pre ∧ sclen h = ok len ∧ sponge_absorb chunk len = ok ab ∧
      (∀ k, k < 16 → block[k]! = pre[k]!) ∧ (∀ k, k < 16 → block[192 + k]! = ab[k]!) := by
  unfold rust_writer_chain at hwrite
  simp only [hkind, hzero, bind_ok, Bool.false_eq_true, ↓reduceIte] at hwrite
  obtain ⟨pre, hpre, hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨chunk, hchunk, hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨len, hlen, hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨ab, hab, hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨rounds, hperm, hwrite⟩ := I1.bind_returns _ _ _ hwrite
  have reads := block_ends_read platform pre ab rounds block hwrite
  exact ⟨pre, chunk, len, ab, hpre, hlen, hab, fun k hk => (reads k hk).1, fun k hk => (reads k hk).2⟩

theorem writer_zero_full26 (platform : I1.PlatformWord64) w p h block
    (hkind : node_kind h = ok false) (hzero : zero_kind p h = ok true)
    (hwrite : rust_writer_chain w p h = ok block) :
    (∀ k, k < 16 → block[k]! = 0#u32) ∧ (∀ k, k < 16 → block[192 + k]! = 0#u32) := by
  unfold rust_writer_chain at hwrite
  simp only [hkind, hzero, bind_ok, Bool.false_eq_true, ↓reduceIte] at hwrite
  obtain ⟨rounds, hperm, hwrite⟩ := I1.bind_returns _ _ _ hwrite
  have reads := block_ends_read platform _ _ rounds block hwrite
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [(reads k hk).1]; exact repeat_read25 0#u32 k (by simpa using hk)
  · rw [(reads k hk).2]; exact repeat_read25 0#u32 k (by simpa using hk)

theorem zero_kind_true26 (std : StdRangeInclusiveContains) (p : RP) (h : Usize) (ht : p.transfer = false)
    (hh : 27 ≤ h.val ∧ h.val ≤ 29) : zero_kind p h = ok true := by
  unfold zero_kind core.ops.range.RangeInclusive.new
  simp only [ht, bind_ok, Bool.false_eq_true, ↓reduceIte]
  have := inclusiveRow_draft std 27#usize 29#usize h
  have hd : (27#usize ≤ h ∧ h ≤ 29#usize) := by change 27 ≤ h.val ∧ h.val ≤ 29; exact hh
  simpa [inclusiveRow, core.ops.range.RangeInclusive.new, hd] using this

/-- The first-row facts of the sponge blocks that start a sponge: rate lanes zero, lane 8 the domain tag,
lane 9 the length, lanes 10..15 zero. -/
theorem sponge_pre_first26 w p (h : Usize) pre D L (hpre : sponge_pre w p h = ok pre)
    (hh : (h.val = 0 ∧ D = 1095958529#u32 ∧ L = 8#u32) ∨
      ((h.val = 1 ∨ h.val = 27 ∨ h.val = 30) ∧ D = 1095958531#u32 ∧ L = 18#u32) ∨
      (h.val = 25 ∧ D = 1095958530#u32 ∧ L = 16#u32)) :
    ∀ k, k < 16 → pre[k]! = if k = 8 then D else if k = 9 then L else 0#u32 := by
  unfold sponge_pre at hpre
  rcases hh with ⟨hv, hD, hL⟩ | ⟨hv, hD, hL⟩ | ⟨hv, hD, hL⟩
  · subst hD hL
    simp only [hv] at hpre
    exact sponge_init_read26 _ _ pre hpre
  · subst hD hL
    rcases hv with hv | hv | hv <;> (simp only [hv] at hpre; exact sponge_init_read26 _ _ pre hpre)
  · subst hD hL
    simp only [hv] at hpre
    exact sponge_init_read26 _ _ pre hpre

end I2
