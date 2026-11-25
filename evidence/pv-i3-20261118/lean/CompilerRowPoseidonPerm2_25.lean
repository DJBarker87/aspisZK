import CompilerRowPoseidonPerm25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The leading pair: absorb, external linear layer, two external rounds. -/
def leadPair25 (pre ab c0 c1 : Nat → Nat) (i : Nat) : Nat :=
  fullRound25 (fullRound25 (extLin25 (absIn25 pre ab)) c0) c1 i

theorem leading_pair_val25 (platform : I1.PlatformWord64) (pre absorb c0 c1 res : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.leading_pair pre absorb c0 c1 = ok res) :
    ∀ i, i < 16 → (res[i]!).val = leadPair25 (st25 pre) (st25 absorb) (st25 c0) (st25 c1) i := by
  unfold aspis_r0_poseidon_copy.leading_pair at h
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨s, hs, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, h1, h⟩ := I1.bind_returns _ _ _ h
  have va := absorb_into_val25 platform pre absorb a ha
  have vs := external_linear_val25 platform a s hs
  have v1 := full_round_val25 platform s c0 a1 h1
  have v2 := full_round_val25 platform a1 c1 res h
  have hs' : ∀ j, j < 16 → st25 s j = extLin25 (absIn25 (st25 pre) (st25 absorb)) j := by
    intro j hj
    unfold st25
    rw [vs j hj]
    exact extLin_congr25 _ _ (fun j hj => va j hj) j hj
  have h1' : ∀ j, j < 16 → st25 a1 j = fullRound25 (extLin25 (absIn25 (st25 pre) (st25 absorb))) (st25 c0) j := by
    intro j hj
    unfold st25
    rw [v1 j hj]
    exact fullRound_congr25 _ _ _ hs' j hj
  intro i hi
  rw [v2 i hi]
  unfold leadPair25
  exact fullRound_congr25 _ _ _ h1' i hi

/-- Two rounds, the transition from block row t to row t+1 (t at least 1). -/
def rpair25 (s : Nat → Nat) (t i : Nat) : Nat :=
  applyRound25 (fun j => applyRound25 s (2 * t) j) (2 * t + 1) i

theorem perm_step25 (platform : I1.PlatformWord64) (rounds : Array (Array U32 16#usize) 11#usize)
    (state : Array U32 16#usize) (k : Usize) r' (hl : k.val < 11)
    (hh : aspis_r0_poseidon_copy.perm_rounds_loop.body rounds state k = ok r') :
    ∃ state1 a1 k1, r' = .cont (a1, state1, k1) ∧ k1.val = k.val + 1 ∧ state1 = a1[k.val]! ∧
      (∀ j, j ≠ k.val → a1[j]! = rounds[j]!) ∧
      ∀ i, i < 16 → (state1[i]!).val = rpair25 (st25 state) k.val i := by
  unfold aspis_r0_poseidon_copy.perm_rounds_loop.body at hh
  simp only [show k < 11#usize from hl, ↓reduceIte, lift, bind_ok] at hh
  obtain ⟨a, ha, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨state1, hs1, hh⟩ := I1.bind_returns _ _ _ hh
  obtain ⟨a1, ha1, hh⟩ := I1.bind_returns _ _ _ hh
  have e1 : (Usize.wrapping_mul 2#usize k).val = 2 * k.val :=
    wrap_mul_small platform _ _ (by simp only [show (2#usize).val = 2 from rfl]; omega)
  have e2 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize k) 1#usize).val = 2 * k.val + 1 := by
    rw [wrap_add_small platform _ _ (by rw [e1]; simp only [show (1#usize).val = 1 from rfl]; omega), e1]; rfl
  have va := apply_round_val25 platform state a _ ha
  have vb := apply_round_val25 platform a state1 _ hs1
  rw [e1] at va
  rw [e2] at vb
  have u1 := upd_val25 _ _ _ _ ha1
  have hn : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
    wrap_add_small platform k 1#usize (by simp only [show (1#usize).val = 1 from rfl]; omega)
  refine ⟨state1, a1, Usize.wrapping_add k 1#usize, (Result.ok_injective hh).symm, hn, ?_, ?_, ?_⟩
  · rw [u1, if_pos rfl]
  · intro j hj
    rw [u1, if_neg hj]
  · intro i hi
    rw [vb i hi]
    unfold rpair25
    exact applyRound_congr25 _ _ (fun j hj => va j hj) _ i hi

theorem perm_done25 (rounds : Array (Array U32 16#usize) 11#usize) (state : Array U32 16#usize) (k : Usize) r
    (hl : ¬ k.val < 11)
    (hh : aspis_r0_poseidon_copy.perm_rounds_loop.body rounds state k = ok r) : r = .done rounds := by
  unfold aspis_r0_poseidon_copy.perm_rounds_loop.body at hh
  have hn : ¬ k < 11#usize := hl
  simp only [hn, ↓reduceIte] at hh
  exact (Result.ok_injective hh).symm

theorem perm_loop_val25 (platform : I1.PlatformWord64) (rounds : Array (Array U32 16#usize) 11#usize)
    (state r0 : Array U32 16#usize) (res : Array (Array U32 16#usize) 11#usize)
    (h0 : rounds[0]! = r0) (hs : state = r0)
    (h : aspis_r0_poseidon_copy.perm_rounds_loop rounds state 1#usize = ok res) :
    res[0]! = r0 ∧ ∀ t, 1 ≤ t → t < 11 → ∀ i, i < 16 →
      ((res[t]!)[i]!).val = rpair25 (st25 (res[t - 1]!)) t i := by
  have := I1.loop_return_invariant
    (fun p : Array (Array U32 16#usize) 11#usize × Array U32 16#usize × Usize =>
      aspis_r0_poseidon_copy.perm_rounds_loop.body p.1 p.2.1 p.2.2)
    (fun p => 1 ≤ p.2.2.val ∧ p.2.2.val ≤ 11 ∧ p.2.1 = p.1[p.2.2.val - 1]! ∧ p.1[0]! = r0 ∧
      ∀ t, 1 ≤ t → t < p.2.2.val → ∀ i, i < 16 →
        ((p.1[t]!)[i]!).val = rpair25 (st25 (p.1[t - 1]!)) t i)
    (fun b => b[0]! = r0 ∧ ∀ t, 1 ≤ t → t < 11 → ∀ i, i < 16 →
        ((b[t]!)[i]!).val = rpair25 (st25 (b[t - 1]!)) t i)
    ?_ (rounds, state, 1#usize)
    ⟨by change 1 ≤ 1; omega, by change 1 ≤ 11; omega, by
        show state = rounds[(1#usize).val - 1]!
        rw [show (1#usize).val - 1 = 0 from rfl, h0, hs],
      h0, fun t h1 h2 => by change t < 1 at h2; omega⟩ res h
  · exact this
  · rintro ⟨rd, st, kk⟩ ⟨i1, i2, i3, i4, i5⟩ r hr
    dsimp only at i1 i2 i3 i4 i5 ⊢
    by_cases hl : kk.val < 11
    · obtain ⟨state1, a1, k1, hq, hk1, hst, hfr, hv⟩ := perm_step25 platform rd st kk r hl hr
      subst hq
      show 1 ≤ k1.val ∧ k1.val ≤ 11 ∧ state1 = a1[k1.val - 1]! ∧ a1[0]! = r0 ∧
        ∀ t, 1 ≤ t → t < k1.val → ∀ i, i < 16 → ((a1[t]!)[i]!).val = rpair25 (st25 (a1[t - 1]!)) t i
      rw [hk1]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · rw [Nat.add_sub_cancel]; exact hst
      · rw [hfr 0 (by omega)]; exact i4
      · intro t ht1 ht2 i hi
        by_cases he : t = kk.val
        · subst he
          rw [← hst, hv i hi, hfr (kk.val - 1) (by omega), i3]
        · rw [hfr t he, hfr (t - 1) (by omega)]
          exact i5 t ht1 (by omega) i hi
    · have := perm_done25 rd st kk r hl hr
      subst this
      show rd[0]! = r0 ∧ ∀ t, 1 ≤ t → t < 11 → ∀ i, i < 16 → ((rd[t]!)[i]!).val = rpair25 (st25 (rd[t - 1]!)) t i
      have : kk.val = 11 := by omega
      exact ⟨i4, fun t ht1 ht2 i hi => i5 t ht1 (by omega) i hi⟩

/-- The permutation's eleven row-pair states. -/
theorem perm_rounds_val25 (platform : I1.PlatformWord64) (pre ab : Array U32 16#usize)
    (rounds : Array (Array U32 16#usize) 11#usize)
    (h : aspis_r0_poseidon_copy.perm_rounds pre ab = ok rounds) :
    (∀ i, i < 16 → ((rounds[0]!)[i]!).val = leadPair25 (st25 pre) (st25 ab)
      (st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!)) (st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) i) ∧
    ∀ t, 1 ≤ t → t < 11 → ∀ i, i < 16 → ((rounds[t]!)[i]!).val = rpair25 (st25 (rounds[t - 1]!)) t i := by
  unfold aspis_r0_poseidon_copy.perm_rounds at h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a2, ha2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨state, hst, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a3, ha3, h⟩ := I1.bind_returns _ _ _ h
  have r1 := index_read _ _ _ ha1
  have r2 := index_read _ _ _ ha2
  simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl] at r1 r2
  have lp := leading_pair_val25 platform pre ab a1 a2 state hst
  have u3 := upd_val25 _ _ _ _ ha3
  simp only [show (0#usize).val = 0 from rfl] at u3
  have z : a3[0]! = state := by rw [u3 0, if_pos rfl]
  have lo := perm_loop_val25 platform a3 state state rounds z rfl h
  refine ⟨?_, lo.2⟩
  intro i hi
  rw [lo.1, lp i hi, r1, r2]

end I2
