import CompilerRowCarryEntry30
import CompilerRowPoseidonWriter29e
import CompilerRowWalkFrontierCell28
import CompilerRowDigestCells27
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem node_digest_canon30 (platform : I1.PlatformWord64) (L R D : Array U32 8#usize)
    (h : node_digest_r L R = ok D) : ∀ j, j < 8 → (D[j]!).val < pM25 := by
  unfold node_digest_r at h
  obtain ⟨pre, hpre, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨ab, hab, h⟩ := I1.bind_returns _ _ _ h
  unfold block_digest_r at h
  obtain ⟨rounds, hperm, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  unfold perm at hperm
  have pm := perm_rounds_model29 platform pre ab rounds hperm 10 (by omega)
  have r10 : a1 = rounds[10]! := index_read _ _ _ ha1
  have dg := digest8_val29 a1 D h
  intro j hj
  have e1 : (D[j]!).val = iterR29 (extLin25 (absIn25 (st25 pre) (st25 ab))) 0 22 j := by
    rw [dg j hj, r10]
    exact pm j (by omega)
  rw [e1]
  exact iterR_lt29 _ _ _ (by omega) j (by omega)

theorem out_pair_canon30 (platform : I1.PlatformWord64) w p (D : Array U32 8#usize)
    (h : out_pair_r w p = ok D) : ∀ j, j < 8 → (D[j]!).val < pM25 := by
  unfold out_pair_r at h
  cases ht : p.transfer
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
    exact node_digest_canon30 platform _ _ D h
  · simp only [ht, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
    exact node_digest_canon30 platform _ _ D h

theorem shift_succ30 (k : Nat) (hk : k < 20) :
    U32.wrapping_sub (I3.digestShiftWord (k + 1)) 1#u32 = I3.digestShiftWord k := by
  apply UScalar.eq_of_val_eq
  have h1 := I3.digest_shift_word (k + 1) (by omega)
  have h2 := I3.digest_shift_word k (by omega)
  have h3 : (1#u32).val = 1 := rfl
  rw [I1.sub32_no_wrap _ _ (by rw [h1, h3]; omega), h1, h2, h3]
  omega

theorem shift_ne_zero30 (k : Nat) (hk : k ≤ 20) (h : k ≠ 0) : ¬ (I3.digestShiftWord k = 0#u32) := by
  intro e
  have := congrArg UScalar.val e
  rw [I3.digest_shift_word k hk] at this
  exact h this

theorem app_cur_unfold30 (platform : I1.PlatformWord64) w p (k : Nat) (hk : k < 20) x
    (h : app_cur_r w p (I3.digestShiftWord (k + 1)) = ok x) :
    ∃ cur sib bit left right, app_cur_r w p (I3.digestShiftWord k) = ok cur ∧
      app_sib_r p (I3.digestShiftWord k) = ok sib ∧ app_bit_r p (I3.digestShiftWord k) = ok bit ∧
      ordered_r cur sib bit = ok (left, right) ∧ node_digest_r left right = ok x := by
  rw [app_cur_r] at h
  simp only [shift_ne_zero30 (k + 1) (by omega) (by omega), ↓reduceIte, lift, bind_ok, shift_succ30 k hk] at h
  obtain ⟨old, ho, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sib, hs, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨bit, hb, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨l, r⟩, hord, h⟩ := I1.bind_returns _ _ _ h
  exact ⟨old, sib, bit, l, r, ho, hs, hb, hord, h⟩

theorem app_cur_canon30 (platform : I1.PlatformWord64) w p (n : U32) (x : Array U32 8#usize)
    (h : app_cur_r w p n = ok x) : ∀ j, j < 8 → (x[j]!).val < pM25 := by
  rw [app_cur_r] at h
  by_cases hz : n = 0#u32
  · simp only [hz, ↓reduceIte] at h
    exact out_pair_canon30 platform w p x h
  · simp only [hz, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨old, ho, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨sib, hs, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨bit, hb, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨⟨l, r⟩, hord, h⟩ := I1.bind_returns _ _ _ h
    exact node_digest_canon30 platform l r x h

theorem app_cur_exists30 (platform : I1.PlatformWord64) w p cur20
    (h20 : app_cur_r w p 20#u32 = ok cur20) :
    ∀ k, k ≤ 20 → ∃ x, app_cur_r w p (I3.digestShiftWord k) = ok x := by
  have key : ∀ m k, k + m = 20 → ∃ x, app_cur_r w p (I3.digestShiftWord k) = ok x := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have : k = 20 := by omega
      subst this
      have e : I3.digestShiftWord 20 = 20#u32 :=
        UScalar.eq_of_val_eq (by rw [I3.digest_shift_word 20 (by omega)]; rfl)
      rw [e]
      exact ⟨cur20, h20⟩
    | succ m ih =>
      intro k hk
      obtain ⟨x, hx⟩ := ih (k + 1) (by omega)
      obtain ⟨cur, _, _, _, _, hc, _⟩ := app_cur_unfold30 platform w p k (by omega) x hx
      exact ⟨cur, hc⟩
  intro k hk
  exact key (20 - k) k (by omega)

/-- One carry step of the writer: when bit `l` of the next pair index is set, level `l + 1` is the node digest of the
frontier word and level `l`. -/
theorem app_cur_step30 (platform : I1.PlatformWord64) w p (l : Nat) (hl : l < 20)
    (hset : ¬ (U64.wrapping_shr p.next_pair_index (I3.digestShiftWord l) &&& 1#u64 = 0#u64)) cur nxt
    (hc : app_cur_r w p (I3.digestShiftWord l) = ok cur)
    (hn : app_cur_r w p (I3.digestShiftWord (l + 1)) = ok nxt) :
    node_digest_r (p.frontier[l]!) cur = ok nxt := by
  obtain ⟨cur', sib, bt, left, right, hc', hs, hb, hord, hnd⟩ := app_cur_unfold30 platform w p l hl nxt hn
  have e : cur' = cur := Result.ok_injective (hc'.symm.trans hc)
  subst e
  have hb1 : app_bit_r p (I3.digestShiftWord l) = ok true := by
    unfold app_bit_r
    simp only [lift, bind_ok]
    congr 1
    exact bne_iff_ne.mpr hset
  have bt1 : bt = true := Result.ok_injective (hb.symm.trans hb1)
  subst bt1
  have hleft : left = p.frontier[l]! := append_left_frontier28 platform p l hl cur' sib true left right hs hb hord hset
  have hright : right = cur' := by
    simp only [ordered_r, ↓reduceIte] at hord
    have pair := Result.ok_injective hord
    exact (congrArg Prod.snd pair).symm
  rw [hleft, hright] at hnd
  exact hnd

/-- Level 0 and levels `1..20` of the writer's append chain are read from block `33 + k`, row 11. -/
theorem append_cell30 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) (k : Nat) (hk : k ≤ 20) current
    (hcur : app_cur_r w p (I3.digestShiftWord k) = ok current) :
    ∀ j, j < 8 → bankWord9 c j (16 * (33 + k) + 11) = current[j]! := by
  intro j hj
  obtain ⟨_, hblk, _⟩ := parts_read platform w p pt hpt
  rw [block_bank_word9 platform c w p pt hs hpt j (16 * (33 + k) + 11) (by omega) (by omega)]
  have e1 : (16 * (33 + k) + 11) / 16 = 33 + k := by omega
  have e2 : (16 * (33 + k) + 11) % 16 = 11 := by omega
  rw [e1, e2]
  by_cases hk0 : k = 0
  · subst hk0
    have hb := hblk 33#usize (by change 33 < 57; omega)
    have nk : node_kind 33#usize = ok true :=
      node_kind_true_draft std _ (Or.inr (by change 33 ≤ 33 ∧ 33 ≤ 56; omega))
    obtain ⟨left, right, hch⟩ := writer_children_exists12 w p 33#usize _ nk hb
    have hz : app_cur_r w p (I3.digestShiftWord 0) = out_pair_r w p := by
      show app_cur_r w p 0#u32 = _
      rw [app_cur_r]
      simp
    rw [hz] at hcur
    exact writer_node_digest_read platform w p 33#usize _ left right current nk hch hb
      (out_pair_children_digest12 w p left right current hch hcur) j hj
  · have lv : (I3.digestShiftWord k).val = k := I3.digest_shift_word k hk
    have pv0 : (appendProducer12 (I3.digestShiftWord k)).val = 33 + (I3.digestShiftWord k).val :=
      usizen9_val _ (by omega)
    have pv : (appendProducer12 (I3.digestShiftWord k)).val = 33 + k := by rw [pv0, lv]
    have hb := hblk (appendProducer12 (I3.digestShiftWord k)) (by rw [pv]; omega)
    rw [pv] at hb
    exact append_current_writer27 std platform w p (I3.digestShiftWord k) current _ (by rw [lv]; exact hk)
      (by rw [lv]; exact hk0) hcur
      hb j hj

#print axioms node_digest_canon30
#print axioms app_cur_exists30
#print axioms app_cur_step30
#print axioms append_cell30
end I2
