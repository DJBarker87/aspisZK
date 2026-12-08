import R2LInhabBanks
import CompilerRowPoseidonRows25

noncomputable section
namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace pair_forest_copy_builder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

private theorem usize_wrap_add_p (_platform : I1.PlatformWord64) (x y : Usize)
    (h : x.val + y.val < 2 ^ 32) :
    (Std.Usize.wrapping_add x y).val = x.val + y.val :=
  PlatformWord.usize_wrapping_add_val x y h

private theorem usize_wrap_mul_p (_platform : I1.PlatformWord64) (x y : Usize)
    (h : x.val * y.val < 2 ^ 32) :
    (Std.Usize.wrapping_mul x y).val = x.val * y.val :=
  PlatformWord.usize_wrapping_mul_val x y h

private theorem usize_wrap_sub_p (x y : Usize) (h : y.val ≤ x.val) :
    (Std.Usize.wrapping_sub x y).val = x.val - y.val := by
  change (x.bv - y.bv).toNat = x.val - y.val
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat]; exact h),
    UScalar.bv_toNat, UScalar.bv_toNat]

private theorem vec_idx_p {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]!) := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : v[i.val]? = some (v.val[i.val]'hi) := List.getElem?_eq_getElem hi
  rw [e]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem array_upd_get_p {α : Type} [Inhabited α] {n : Usize}
    (a b : Array α n) (i : Usize) (x : α) (hi : i.val < n.val)
    (hupd : Array.update a i x = ok b) (k : Nat) :
    b[k]! = if k = i.val then x else a[k]! := by
  have hl : a.val.length = n.val := a.property
  obtain ⟨out, hout, houtset⟩ := I2.spec_to_ok29 (Array.update_spec a i x (by simp [hl, hi]))
  rw [hupd] at hout
  have hbo : b = out := Result.ok_injective hout
  subst hbo; subst houtset
  simp only [Array.getElem!_Nat_eq, Array.set_val_eq]
  by_cases hki : k = i.val
  · subst hki
    simp only [↓reduceIte, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_self (by omega : i.val < a.val.length), Option.getD_some]
  · simp only [hki, ↓reduceIte, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm hki)]

/-- Rows 13..15 (indices 208..255) of any block written by `write_block` are zero. -/
theorem write_block_tail_zero (platform : I1.PlatformWord64)
    (pre ab : Array U32 16#usize) (rounds : Array (Array U32 16#usize) 11#usize)
    (blk : Array U32 256#usize)
    (hw : aspis_r0_block_writer_copies.write_block pre ab rounds = ok blk) :
    ∀ j : Nat, 208 ≤ j → j < 256 → blk[j]! = 0#u32 := by
  unfold aspis_r0_block_writer_copies.write_block at hw
  obtain ⟨b, hb, hr⟩ := I1.bind_returns _ _ _ hw
  have hfr := I2.rounds_frame25 platform rounds b blk hr
  let a0 : Array U32 256#usize := Array.repeat 256#usize 0#u32
  have hends : ∀ j : Nat, 208 ≤ j → j < 256 → b[j]! = a0[j]! := by
    apply I2.writer_read_invariant
      (fun s => aspis_r0_block_writer_copies.write_block_ends_loop.body pre ab s.1 s.2)
      (fun s => s.2.val ≤ 16 ∧ ∀ j, 208 ≤ j → j < 256 → s.1[j]! = a0[j]!)
      (fun out => ∀ j, 208 ≤ j → j < 256 → out[j]! = a0[j]!)
      ?_ a0 0#usize b ⟨by decide, fun _ _ _ => rfl⟩ hb
    intro bl lane res hi hh
    dsimp only at hi
    unfold aspis_r0_block_writer_copies.write_block_ends_loop.body at hh
    split at hh
    · rename_i hl
      have h16 : (16#usize).val = 16 := rfl
      have h192 : (192#usize).val = 192 := rfl
      have hl' : lane.val < 16 := by have := (UScalar.lt_equiv _ _).mp hl; rw [h16] at this; exact this
      obtain ⟨v0, _, hh⟩ := I1.bind_returns _ _ _ hh
      obtain ⟨bl1, hu1, hh⟩ := I1.bind_returns _ _ _ hh
      obtain ⟨v1, _, hh⟩ := I1.bind_returns _ _ _ hh
      simp only [lift, bind_ok] at hh
      obtain ⟨bl2, hu2, hh⟩ := I1.bind_returns _ _ _ hh
      cases Result.ok_injective hh
      have h192a : (Std.Usize.wrapping_add 192#usize lane).val = 192 + lane.val := by
        have := usize_wrap_add_p platform 192#usize lane (by rw [h192]; omega)
        rw [h192] at this; exact this
      have hn : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 := by
        have h1 : (1#usize).val = 1 := rfl
        have := usize_wrap_add_p platform lane 1#usize (by rw [h1]; omega)
        rw [h1] at this; exact this
      refine ⟨by dsimp only; rw [hn]; omega, fun j hj1 hj2 => ?_⟩
      dsimp only
      have h2 := I2.update_read_frame bl1 bl2 (Std.Usize.wrapping_add 192#usize lane) v1 j (by rw [h192a]; omega) hu2
      have h1 := I2.update_read_frame bl bl1 lane v0 j (by omega) hu1
      exact h2.trans (h1.trans (hi.2 j hj1 hj2))
    · cases Result.ok_injective hh
      exact hi.2
  intro j hj1 hj2
  rw [hfr j (Or.inr (by omega)), hends j hj1 hj2]
  rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
  change (List.replicate 256 0#u32)[j]?.getD default = 0#u32
  rw [List.getElem?_replicate, if_pos hj2]; rfl

private theorem sbox_apply_loop0_ok (platform : I1.PlatformWord64)
    (state c : Array U32 16#usize)
    (hs : ∀ j < 16, (state[j]!).val < I2.pM25)
    (hc : ∀ j < 16, (c[j]!).val < I2.pM25) :
    ∃ out,
      aspis_statement.poseidon2.apply_round_by_index_loop0
        { start := 0#usize, «end» := aspis_statement.poseidon2.POSEIDON2_WIDTH } state c = ok out ∧
      ∀ j < 16, (out[j]!).val = I2.pow5Nat25 ((state[j]!.val + c[j]!.val) % I2.pM25) ∧
        (out[j]!).val < I2.pM25 := by
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_statement.poseidon2.apply_round_by_index_loop0
  exact I2.loop_ok_inv30
    (fun st : (core.ops.range.Range Usize) × (Array U32 16#usize) =>
      aspis_statement.poseidon2.apply_round_by_index_loop0.body c st.1 st.2)
    (fun st => 16 - st.1.start.val)
    (fun st => st.1.«end» = 16#usize ∧ st.1.start.val ≤ 16 ∧
      (∀ j < st.1.start.val, (st.2[j]!).val = I2.pow5Nat25 ((state[j]!.val + c[j]!.val) % I2.pM25) ∧
        (st.2[j]!).val < I2.pM25) ∧
      (∀ j, st.1.start.val ≤ j → j < 16 → st.2[j]! = state[j]!))
    (fun out => ∀ j < 16, (out[j]!).val = I2.pow5Nat25 ((state[j]!.val + c[j]!.val) % I2.pM25) ∧
      (out[j]!).val < I2.pM25)
    ({ start := 0#usize, «end» := aspis_statement.poseidon2.POSEIDON2_WIDTH }, state)
    ⟨by unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; rfl, by simp, fun j hj => by simp at hj,
      fun _ _ _ => rfl⟩ (by
      rintro ⟨iter, st⟩ ⟨hend, hle, hdone, hrest⟩
      dsimp only at hend hle hdone hrest
      unfold aspis_statement.poseidon2.apply_round_by_index_loop0.body
      have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
        have := PlatformWord.uscalar_usize_max_ge; omega
      by_cases hlt_nat : iter.start.val < 16
      · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h16]; exact hlt_nat
        have hnext : ∃ iter1 : core.ops.range.Range Usize,
            core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
              ok (some iter.start, iter1) ∧
            iter1.«end» = 16#usize ∧ iter1.start.val = iter.start.val + 1 := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
            hlt_v, hmax]
          exact hend
        obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
        have hcur : st[iter.start.val]! = state[iter.start.val]! := hrest _ (le_refl _) hlt_nat
        obtain ⟨m1, hm1⟩ := I2.add_ex29 (st[iter.start.val]!) (c[iter.start.val]!)
        obtain ⟨hm1v, _⟩ := I2.stmt_add_val29 _ _ m1 (by rw [hcur]; exact hs _ hlt_nat) (hc _ hlt_nat) hm1
        obtain ⟨m2, hm2⟩ := I2.pow5_ex29 m1
        obtain ⟨hm2v, hm2lt⟩ := I2.stmt_pow5_val29 m1 m2 hm2
        obtain ⟨st1, hupd⟩ := I2.upd_ex29 st iter.start m2 (by rw [h16]; exact hlt_nat)
        refine ⟨.cont (iter1, st1), ?_, ⟨hend1, by rw [hstart1]; omega, ?_, ?_⟩, by dsimp only; omega⟩
        · simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hm1
          rw [hnext_eq, bind_ok]
          simp [I2.idx_ok29 st iter.start (by rw [h16]; exact hlt_nat),
            I2.idx_ok29 c iter.start (by rw [h16]; exact hlt_nat), hm1, hm2, hupd]
        · intro j hj
          have hget := array_upd_get_p st st1 iter.start m2 (by rw [h16]; exact hlt_nat) hupd j
          by_cases hjeq : j = iter.start.val
          · subst hjeq
            rw [hget, if_pos rfl]
            exact ⟨by rw [hm2v, hm1v, hcur], hm2lt⟩
          · rw [hget, if_neg hjeq]
            exact hdone j (by rw [hstart1] at hj; omega)
        · intro j hj1 hj2
          have hget := array_upd_get_p st st1 iter.start m2 (by rw [h16]; exact hlt_nat) hupd j
          rw [hget, if_neg (by rw [hstart1] at hj1; omega)]
          exact hrest j (by rw [hstart1] at hj1; omega) hj2
      · have heq : iter.start.val = 16 := by omega
        have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend, h16]; omega
        have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
            ok (none, iter) := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, hnlt]
        refine ⟨.done st, ?_, fun j hj => hdone j (by omega)⟩
        rw [hnext, bind_ok]; simp)

private theorem sbox_apply_loop1_ok (platform : I1.PlatformWord64)
    (state c : Array U32 16#usize)
    (hs : ∀ j < 16, (state[j]!).val < I2.pM25)
    (hc : ∀ j < 16, (c[j]!).val < I2.pM25) :
    ∃ out,
      aspis_statement.poseidon2.apply_round_by_index_loop1
        { start := 0#usize, «end» := aspis_statement.poseidon2.POSEIDON2_WIDTH } state c = ok out ∧
      ∀ j < 16, (out[j]!).val = I2.pow5Nat25 ((state[j]!.val + c[j]!.val) % I2.pM25) ∧
        (out[j]!).val < I2.pM25 := by
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_statement.poseidon2.apply_round_by_index_loop1
  exact I2.loop_ok_inv30
    (fun st : (core.ops.range.Range Usize) × (Array U32 16#usize) =>
      aspis_statement.poseidon2.apply_round_by_index_loop1.body c st.1 st.2)
    (fun st => 16 - st.1.start.val)
    (fun st => st.1.«end» = 16#usize ∧ st.1.start.val ≤ 16 ∧
      (∀ j < st.1.start.val, (st.2[j]!).val = I2.pow5Nat25 ((state[j]!.val + c[j]!.val) % I2.pM25) ∧
        (st.2[j]!).val < I2.pM25) ∧
      (∀ j, st.1.start.val ≤ j → j < 16 → st.2[j]! = state[j]!))
    (fun out => ∀ j < 16, (out[j]!).val = I2.pow5Nat25 ((state[j]!.val + c[j]!.val) % I2.pM25) ∧
      (out[j]!).val < I2.pM25)
    ({ start := 0#usize, «end» := aspis_statement.poseidon2.POSEIDON2_WIDTH }, state)
    ⟨by unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; rfl, by simp, fun j hj => by simp at hj,
      fun _ _ _ => rfl⟩ (by
      rintro ⟨iter, st⟩ ⟨hend, hle, hdone, hrest⟩
      dsimp only at hend hle hdone hrest
      unfold aspis_statement.poseidon2.apply_round_by_index_loop1.body
      have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
        have := PlatformWord.uscalar_usize_max_ge; omega
      by_cases hlt_nat : iter.start.val < 16
      · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h16]; exact hlt_nat
        have hnext : ∃ iter1 : core.ops.range.Range Usize,
            core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
              ok (some iter.start, iter1) ∧
            iter1.«end» = 16#usize ∧ iter1.start.val = iter.start.val + 1 := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
            hlt_v, hmax]
          exact hend
        obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
        have hcur : st[iter.start.val]! = state[iter.start.val]! := hrest _ (le_refl _) hlt_nat
        obtain ⟨m1, hm1⟩ := I2.add_ex29 (st[iter.start.val]!) (c[iter.start.val]!)
        obtain ⟨hm1v, _⟩ := I2.stmt_add_val29 _ _ m1 (by rw [hcur]; exact hs _ hlt_nat) (hc _ hlt_nat) hm1
        obtain ⟨m2, hm2⟩ := I2.pow5_ex29 m1
        obtain ⟨hm2v, hm2lt⟩ := I2.stmt_pow5_val29 m1 m2 hm2
        obtain ⟨st1, hupd⟩ := I2.upd_ex29 st iter.start m2 (by rw [h16]; exact hlt_nat)
        refine ⟨.cont (iter1, st1), ?_, ⟨hend1, by rw [hstart1]; omega, ?_, ?_⟩, by dsimp only; omega⟩
        · simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hm1
          rw [hnext_eq, bind_ok]
          simp [I2.idx_ok29 st iter.start (by rw [h16]; exact hlt_nat),
            I2.idx_ok29 c iter.start (by rw [h16]; exact hlt_nat), hm1, hm2, hupd]
        · intro j hj
          have hget := array_upd_get_p st st1 iter.start m2 (by rw [h16]; exact hlt_nat) hupd j
          by_cases hjeq : j = iter.start.val
          · subst hjeq
            rw [hget, if_pos rfl]
            exact ⟨by rw [hm2v, hm1v, hcur], hm2lt⟩
          · rw [hget, if_neg hjeq]
            exact hdone j (by rw [hstart1] at hj; omega)
        · intro j hj1 hj2
          have hget := array_upd_get_p st st1 iter.start m2 (by rw [h16]; exact hlt_nat) hupd j
          rw [hget, if_neg (by rw [hstart1] at hj1; omega)]
          exact hrest j (by rw [hstart1] at hj1; omega) hj2
      · have heq : iter.start.val = 16 := by omega
        have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend, h16]; omega
        have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
            ok (none, iter) := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, hnlt]
        refine ⟨.done st, ?_, fun j hj => hdone j (by omega)⟩
        rw [hnext, bind_ok]; simp)

/-- `apply_round_by_index` succeeds for every round `< 22` and computes `I2.applyRound25`. -/
theorem apply_round_by_index_ok (platform : I1.PlatformWord64)
    (state : Array U32 16#usize) (round : Usize)
    (hs : ∀ j < 16, (state[j]!).val < I2.pM25) (hr : round.val < 22) :
    ∃ out,
      aspis_statement.poseidon2.apply_round_by_index state round = ok (some (), out) ∧
      ∀ j < 16, (out[j]!).val = I2.applyRound25 (I2.st25 state) round.val j ∧
        (out[j]!).val < I2.pM25 := by
  have h4 : (4#usize).val = 4 := rfl
  have h14 : (14#usize).val = 14 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h18 : (18#usize).val = 18 := rfl
  have h22 : (22#usize).val = 22 := rfl
  unfold aspis_statement.poseidon2.apply_round_by_index
  simp only [lift, bind_ok, I2.len_ext_init29, I2.len_internal29]
  by_cases hr4 : round.val < 4
  · have hlt : round < 4#usize := (UScalar.lt_equiv _ _).mpr (by rw [h4]; exact hr4)
    obtain ⟨s1, hs1, hs1v⟩ := sbox_apply_loop0_ok platform state
      (aspis_statement.poseidon2.EXTERNAL_INITIAL[round.val]!) hs
      (I2.ext_init_canon29 round.val hr4)
    obtain ⟨s2, hs2⟩ := I2.ext_ex29 s1
    have hs2v := I2.ext_lazy_val29 s1 s2 hs2
    refine ⟨s2, ?_, fun j hj => ?_⟩
    · simp only [hlt, ↓reduceIte,
        I2.idx_ok29 aspis_statement.poseidon2.EXTERNAL_INITIAL round (by rw [h4]; exact hr4),
        bind_ok, hs1, hs2]
    · rw [hs2v j hj, I2.full_round_step29 _ _ hr4 j]
      refine ⟨?_, by unfold I2.extLin25; exact Nat.mod_lt _ (by decide)⟩
      unfold I2.fullRound25
      exact I2.extLin_congr25 _ _ (fun k hk => (hs1v k hk).1) j hj
  · have hnlt4 : ¬ round < 4#usize := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h4] at this; omega
    have h4add14 : (Std.Usize.wrapping_add 4#usize 14#usize).val = 18 := by
      have := usize_wrap_add_p platform 4#usize 14#usize (by rw [h4, h14]; omega)
      rw [h4, h14] at this; exact this
    simp only [hnlt4, ↓reduceIte]
    by_cases hr18 : round.val < 18
    · have hlt18 : round < Std.Usize.wrapping_add 4#usize 14#usize :=
        (UScalar.lt_equiv _ _).mpr (by rw [h4add14]; exact hr18)
      have hsub4 : (Std.Usize.wrapping_sub round 4#usize).val = round.val - 4 := by
        have := usize_wrap_sub_p round 4#usize (by rw [h4]; omega)
        rw [h4] at this; exact this
      obtain ⟨m1, hm1⟩ := I2.add_ex29 (state[0]!) (aspis_statement.poseidon2.INTERNAL[round.val - 4]!)
      obtain ⟨hm1v, _⟩ := I2.stmt_add_val29 _ _ m1 (hs 0 (by omega))
        (I2.internal_canon29 (round.val - 4) (by omega)) hm1
      obtain ⟨m2, hm2⟩ := I2.pow5_ex29 m1
      obtain ⟨hm2v, hm2lt⟩ := I2.stmt_pow5_val29 m1 m2 hm2
      obtain ⟨s1, hs1⟩ := I2.upd_ex29 state 0#usize m2 (by decide)
      obtain ⟨s2, hs2⟩ := I2.int_ex29 s1
      have hs1_0 : s1[0]! = m2 := by
        have := array_upd_get_p state s1 0#usize m2 (by decide) hs1 0
        simpa using this
      have hs1_gt : ∀ k, 1 ≤ k → k < 16 → s1[k]! = state[k]! := by
        intro k hk1 _
        have := array_upd_get_p state s1 0#usize m2 (by decide) hs1 k
        have hk0 : k ≠ (0#usize).val := by change k ≠ 0; omega
        rw [if_neg hk0] at this; exact this
      have hs2v := I2.int_lazy_val29 s1 s2 (by rw [hs1_0]; exact hm2lt) hs2
      refine ⟨s2, ?_, fun j hj => ?_⟩
      · have hidx_int : Array.index_usize aspis_statement.poseidon2.INTERNAL (Std.Usize.wrapping_sub round 4#usize) =
            ok (aspis_statement.poseidon2.INTERNAL[round.val - 4]!) := by
          rw [I2.idx_ok29 aspis_statement.poseidon2.INTERNAL _ (by rw [h14, hsub4]; omega), hsub4]
        have hidx0 : Array.index_usize state 0#usize = ok (state[0]!) :=
          I2.idx_ok29 state 0#usize (by decide)
        simp only [hlt18, ↓reduceIte, hidx_int, bind_ok, hidx0, hm1, hm2, hs1, hs2]
      · rw [I2.internal_round_step29 _ _ (by omega) hr18 j]
        have hlt_p : I2.intRound25 (I2.st25 state) (aspis_statement.poseidon2.INTERNAL[round.val - 4]!).val
            (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) j < I2.pM25 := by
          rw [← I2.internal_round_step29 _ _ (by omega) hr18 j]
          exact I2.applyRound_lt29 _ _ _
        have heq_j : (s2[j]!).val =
            I2.intRound25 (I2.st25 state) (aspis_statement.poseidon2.INTERNAL[round.val - 4]!).val
              (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) j := by
          unfold I2.intRound25
          have hst_congr : ∀ k < 16, I2.st25 s1 k =
              (if k = 0 then I2.pow5Nat25 ((I2.st25 state 0 + (aspis_statement.poseidon2.INTERNAL[round.val - 4]!).val) % I2.pM25)
               else I2.st25 state k) := by
            intro k hk
            unfold I2.st25
            by_cases hk0 : k = 0
            · subst hk0; rw [if_pos rfl, hs1_0, hm2v, hm1v]
            · rw [if_neg hk0, hs1_gt k (by omega) hk]
          by_cases hj0 : j = 0
          · subst hj0
            rw [hs2v.1, I2.intLin_zero29]
            have := I2.intLin_congr29 (I2.st25 s1) _ hst_congr
              (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) 0 (by omega)
            rw [I2.intLin_zero29, I2.intLin_zero29] at this
            exact this
          · rw [hs2v.2 j (by omega) hj, I2.intLin_succ29 _ _ j hj0]
            have := I2.intLin_congr29 (I2.st25 s1) _ hst_congr
              (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) j hj
            rw [I2.intLin_succ29 _ _ j hj0, I2.intLin_succ29 _ _ j hj0] at this
            exact this
        exact ⟨heq_j, by rw [heq_j]; exact hlt_p⟩
    · have hnlt18 : ¬ round < Std.Usize.wrapping_add 4#usize 14#usize := by
        intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h4add14] at this; omega
      have hlt22 : round < aspis_statement.poseidon2.POSEIDON2_ROUNDS := by
        unfold aspis_statement.poseidon2.POSEIDON2_ROUNDS
        exact (UScalar.lt_equiv _ _).mpr (by rw [h22]; exact hr)
      have hsub4 : (Std.Usize.wrapping_sub round 4#usize).val = round.val - 4 := by
        have := usize_wrap_sub_p round 4#usize (by rw [h4]; omega)
        rw [h4] at this; exact this
      have hsub18 : (Std.Usize.wrapping_sub (Std.Usize.wrapping_sub round 4#usize) 14#usize).val =
          round.val - 18 := by
        have := usize_wrap_sub_p (Std.Usize.wrapping_sub round 4#usize) 14#usize (by rw [h14, hsub4]; omega)
        rw [h14, hsub4] at this; omega
      obtain ⟨s1, hs1, hs1v⟩ := sbox_apply_loop1_ok platform state
        (aspis_statement.poseidon2.EXTERNAL_FINAL[round.val - 18]!) hs
        (I2.ext_final_canon29 (round.val - 18) (by omega))
      obtain ⟨s2, hs2⟩ := I2.ext_ex29 s1
      have hs2v := I2.ext_lazy_val29 s1 s2 hs2
      refine ⟨s2, ?_, fun j hj => ?_⟩
      · have hidx_fin : Array.index_usize aspis_statement.poseidon2.EXTERNAL_FINAL
            (Std.Usize.wrapping_sub (Std.Usize.wrapping_sub round 4#usize) 14#usize) =
            ok (aspis_statement.poseidon2.EXTERNAL_FINAL[round.val - 18]!) := by
          rw [I2.idx_ok29 aspis_statement.poseidon2.EXTERNAL_FINAL _ (by rw [h4, hsub18]; omega), hsub18]
        simp only [hnlt18, ↓reduceIte, hlt22, hidx_fin, bind_ok, hs1, hs2]
      · rw [hs2v j hj, I2.full_round_final29 _ _ (by omega) j]
        refine ⟨?_, by unfold I2.extLin25; exact Nat.mod_lt _ (by decide)⟩
        unfold I2.fullRound25
        exact I2.extLin_congr25 _ _ (fun k hk => (hs1v k hk).1) j hj

/-- `validate_forest_poseidon_row` returns `ok (.Ok ())` when all 16 lanes of `(block, local_row)` match `expected`. -/
theorem validate_forest_poseidon_row_ok (platform : I1.PlatformWord64)
    (columns : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (block local_row : Usize) (expected : Array aspis_core.field.M31 16#usize)
    (hblock : block.val < 57) (hrow : local_row.val < 16)
    (hlen : ∀ c < 16, (columns[c]!).val.length = 1024)
    (hmatch : ∀ c < 16, (columns[c]!).val[block.val * 16 + local_row.val]! = expected[c]!) :
    validate_forest_poseidon_row columns block local_row expected = ok (.Ok ()) := by
  have h16 : (16#usize).val = 16 := rfl
  unfold validate_forest_poseidon_row validate_forest_poseidon_row_loop
  obtain ⟨res, hres, hok⟩ := I2.loop_ok_inv30
    (fun iter : core.ops.range.Range Usize =>
      validate_forest_poseidon_row_loop.body columns block local_row expected iter)
    (fun iter => 16 - iter.start.val)
    (fun iter => iter.«end» = 16#usize ∧ iter.start.val ≤ 16)
    (fun r => r = .Ok ())
    { start := 0#usize, «end» := 16#usize } ⟨rfl, by simp⟩ (by
      intro iter ⟨hend, hle⟩
      unfold validate_forest_poseidon_row_loop.body
      have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
        have := PlatformWord.uscalar_usize_max_ge; omega
      by_cases hlt_nat : iter.start.val < 16
      · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h16]; exact hlt_nat
        have hnext : ∃ iter1 : core.ops.range.Range Usize,
            core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
              ok (some iter.start, iter1) ∧
            iter1.«end» = 16#usize ∧ iter1.start.val = iter.start.val + 1 := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
            hlt_v, hmax]
          exact hend
        obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
        have hmul : (Std.Usize.wrapping_mul block 16#usize).val = block.val * 16 := by
          have := usize_wrap_mul_p platform block 16#usize (by rw [h16]; omega)
          rw [h16] at this; exact this
        have hadd : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul block 16#usize) local_row).val =
            block.val * 16 + local_row.val := by
          have := usize_wrap_add_p platform (Std.Usize.wrapping_mul block 16#usize) local_row (by rw [hmul]; omega)
          rw [hmul] at this; exact this
        have hlen_c : (columns[iter.start.val]!).val.length = 1024 := hlen _ hlt_nat
        have hvec_lt : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul block 16#usize) local_row).val <
            (columns[iter.start.val]!).val.length := by rw [hlen_c, hadd]; omega
        have hcol_get : ((columns[iter.start.val]!).val)[(Std.Usize.wrapping_add (Std.Usize.wrapping_mul block 16#usize) local_row).val]'hvec_lt =
            expected[iter.start.val]! := by
          have := hmatch iter.start.val hlt_nat
          rw [← hadd, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvec_lt, Option.getD_some] at this
          exact this
        have hne_self :
            core.cmp.PartialEq.ne.trait_default
              aspis_core.field.M31.Insts.CoreCmpPartialEqM31
              (expected[iter.start.val]!) (expected[iter.start.val]!) = ok false := by
          unfold core.cmp.PartialEq.ne.trait_default
          exact m31_ne_self _
        have hmod_sz : (block.val * 16 + local_row.val) % Usize.size = block.val * 16 + local_row.val :=
          Nat.mod_eq_of_lt (by
            have hsz := PlatformWord.usize_size_ge
            omega)
        have hvec_lt' : (block.val * 16 + local_row.val) < (columns[iter.start.val]!).val.length := by
          rw [hlen_c]; omega
        have hcol_get' : ((columns[iter.start.val]!).val)[block.val * 16 + local_row.val]'hvec_lt' =
            expected[iter.start.val]! := by
          have := hmatch iter.start.val hlt_nat
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvec_lt', Option.getD_some] at this
          exact this
        refine ⟨.cont iter1, ?_, ⟨hend1, by rw [hstart1]; omega⟩, by omega⟩
        rw [hnext_eq, bind_ok]
        simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hne_self hvec_lt' hcol_get'
        simp [I2.idx_ok29 columns iter.start (by rw [h16]; exact hlt_nat),
          lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
          hmod_sz, List.getElem?_eq_getElem hvec_lt', hcol_get',
          I2.idx_ok29 expected iter.start (by rw [h16]; exact hlt_nat), hne_self]
      · have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend, h16]; omega
        have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
            ok (none, iter) := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, hnlt]
        refine ⟨.done (.Ok ()), ?_, rfl⟩
        rw [hnext, bind_ok]; simp)
  rw [hres, hok]

/-- Standard-library behavioral row for the opaque `Option::branch` (`?` operator) axiom
(`FunsExternal.lean:194`) on `Option Unit`. -/
def StdOptionTryBranchUnit : Prop :=
  core.option.Option.Insts.CoreOpsTry_traitTry.branch (some ()) =
    ok (core.ops.control_flow.ControlFlow.Continue ())

/-- `validate_forest_poseidon_block` returns `ok (.Ok ())` on any block produced by `rust_writer_chain`
whose input/absorb lanes are canonical. -/
theorem validate_forest_poseidon_block_ok (platform : I1.PlatformWord64)
    (optBr : StdOptionTryBranchUnit)
    (w : RW) (p : RP) (block : Usize) (blk : Array U32 256#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (hblock : block.val < 57)
    (hchain : rust_writer_chain w p block = ok blk)
    (hpre_canon : ∀ j < 16, (blk[j]!).val < I2.pM25)
    (hab_canon : ∀ j < 8, (blk[192 + j]!).val < I2.pM25)
    (hlen : ∀ c < 16, (columns[c]!).val.length = 1024)
    (hcol_blk : ∀ r < 16, ∀ c < 16, (columns[c]!).val[block.val * 16 + r]! = blk[r * 16 + c]!) :
    validate_forest_poseidon_block columns block = ok (.Ok ()) := by
  have h8 : (8#usize).val = 8 := rfl
  have h11 : (11#usize).val = 11 := rfl
  have h12 : (12#usize).val = 12 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h22 : (22#usize).val = 22 := rfl
  have hrows := I2.block_poseidon_rows25 platform w p block blk hchain
  obtain ⟨pre, ab, rounds, _, hwb⟩ := I2.writer_chain_perm25 w p block blk hchain
  have htail := write_block_tail_zero platform pre ab rounds blk hwb
  have hbase : (Std.Usize.wrapping_mul block 16#usize).val = block.val * 16 := by
    have := usize_wrap_mul_p platform block 16#usize (by rw [h16]; omega)
    rw [h16] at this; exact this
  -- Step A: initial `from_fn` reads row 0 of `block`
  have hstate0_spec := core.array.from_fn.spec_getElem! 16#usize
    validate_forest_poseidon_block.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31
    (inv := fun _ st => st = (columns, Std.Usize.wrapping_mul block 16#usize))
    (post := fun c v => v = blk[c]!)
    (columns, Std.Usize.wrapping_mul block 16#usize) rfl (by
      intro i st hi hst
      subst st
      rw [h16] at hi
      have hmod_sz : (block.val * 16) % Usize.size = block.val * 16 :=
        Nat.mod_eq_of_lt (by
          have hsz := PlatformWord.usize_size_ge
          omega)
      have hvec_lt : block.val * 16 < (columns[i.val]!).val.length := by rw [hlen _ hi]; omega
      have hcol_get : ((columns[i.val]!).val)[block.val * 16]'hvec_lt = blk[i.val]! := by
        have := hcol_blk 0 (by omega) i.val hi
        simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add] at this
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvec_lt, Option.getD_some] at this
        exact this
      have hbody :
          validate_forest_poseidon_block.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
            (columns, Std.Usize.wrapping_mul block 16#usize) i =
          ok (blk[i.val]!, (columns, Std.Usize.wrapping_mul block 16#usize)) := by
        unfold validate_forest_poseidon_block.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
        simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hvec_lt hcol_get
        simp [I2.idx_ok29 columns i (by rw [h16]; exact hi),
          alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
          hmod_sz, List.getElem?_eq_getElem hvec_lt, hcol_get]
      dsimp only [validate_forest_poseidon_block.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31]
      rw [hbody]
      simp only [WP.spec_ok]
      exact ⟨rfl, rfl⟩)
  obtain ⟨state0, hstate0, hstate0_get⟩ := I2.spec_to_ok29 hstate0_spec
  -- Step B: `loop0` absorbs row 12 (`blk[192..200]`) into lanes 0..7
  have hloop0 : ∃ state1,
      validate_forest_poseidon_block_loop0
        { start := 0#usize, «end» := aspis_statement.poseidon2.RATE } columns
        (Std.Usize.wrapping_mul block 16#usize) state0 = ok state1 ∧
      (∀ j < 16, (state1[j]!).val = I2.absIn25 (fun k => (blk[k]!).val) (fun k => (blk[192 + k]!).val) j ∧
        (state1[j]!).val < I2.pM25) := by
    unfold validate_forest_poseidon_block_loop0
    exact I2.loop_ok_inv30
      (fun st : (core.ops.range.Range Usize) × (Array U32 16#usize) =>
        validate_forest_poseidon_block_loop0.body columns (Std.Usize.wrapping_mul block 16#usize) st.1 st.2)
      (fun st => 8 - st.1.start.val)
      (fun st => st.1.«end» = 8#usize ∧ st.1.start.val ≤ 8 ∧
        (∀ j < st.1.start.val, (st.2[j]!).val = ((blk[j]!).val + (blk[192 + j]!).val) % I2.pM25 ∧
          (st.2[j]!).val < I2.pM25) ∧
        (∀ j, st.1.start.val ≤ j → j < 16 → st.2[j]! = blk[j]!))
      (fun state1 => ∀ j < 16,
        (state1[j]!).val = I2.absIn25 (fun k => (blk[k]!).val) (fun k => (blk[192 + k]!).val) j ∧
        (state1[j]!).val < I2.pM25)
      ({ start := 0#usize, «end» := aspis_statement.poseidon2.RATE }, state0)
      ⟨by unfold aspis_statement.poseidon2.RATE; rfl, by simp, fun j hj => by simp at hj,
        fun j _ hj => hstate0_get j (by rw [h16]; exact hj)⟩ (by
        rintro ⟨iter, st⟩ ⟨hend, hle, hdone, hrest⟩
        dsimp only at hend hle hdone hrest
        unfold validate_forest_poseidon_block_loop0.body
        have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
          have := PlatformWord.uscalar_usize_max_ge; omega
        by_cases hlt_nat : iter.start.val < 8
        · have hlt_v : iter.start.val < iter.«end».val := by rw [hend, h8]; exact hlt_nat
          have hnext : ∃ iter1 : core.ops.range.Range Usize,
              core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
                ok (some iter.start, iter1) ∧
              iter1.«end» = 8#usize ∧ iter1.start.val = iter.start.val + 1 := by
            simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
              core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
              core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
              hlt_v, hmax]
            exact hend
          obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
          have hbase12 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul block 16#usize) 12#usize).val =
              block.val * 16 + 12 := by
            have := usize_wrap_add_p platform (Std.Usize.wrapping_mul block 16#usize) 12#usize (by rw [hbase, h12]; omega)
            rw [hbase, h12] at this; exact this
          have hvec := vec_idx_p (columns[iter.start.val]!)
            (Std.Usize.wrapping_add (Std.Usize.wrapping_mul block 16#usize) 12#usize)
            (by rw [hlen _ (by omega), hbase12]; omega)
          rw [hbase12] at hvec
          have h12col := hcol_blk 12 (by omega) iter.start.val (by omega)
          have h12eq : 12 * 16 + iter.start.val = 192 + iter.start.val := by omega
          rw [h12eq] at h12col
          rw [h12col] at hvec
          have hcur : st[iter.start.val]! = blk[iter.start.val]! := hrest _ (le_refl _) (by omega)
          obtain ⟨m2, hm2⟩ := I2.add_ex29 (st[iter.start.val]!) (blk[192 + iter.start.val]!)
          obtain ⟨hm2v, hm2lt⟩ := I2.stmt_add_val29 _ _ m2
            (by rw [hcur]; exact hpre_canon _ (by omega)) (hab_canon _ hlt_nat) hm2
          obtain ⟨st1, hupd⟩ := I2.upd_ex29 st iter.start m2 (by rw [h16]; omega)
          refine ⟨.cont (iter1, st1), ?_, ⟨hend1, by rw [hstart1]; omega, ?_, ?_⟩, by dsimp only; omega⟩
          · have hmod_sz : (block.val * 16 + 12) % Usize.size = block.val * 16 + 12 :=
              Nat.mod_eq_of_lt (by
                have hsz := PlatformWord.usize_size_ge
                omega)
            have hvec_lt' : block.val * 16 + 12 < (columns[iter.start.val]!).val.length := by
              rw [hlen _ (by omega)]; omega
            have hcol_get' : ((columns[iter.start.val]!).val)[block.val * 16 + 12]'hvec_lt' =
                blk[192 + iter.start.val]! := by
              have := h12col
              rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvec_lt', Option.getD_some] at this
              exact this
            simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hm2 hvec_lt' hcol_get'
            rw [hnext_eq, bind_ok]
            simp [I2.idx_ok29 st iter.start (by rw [h16]; omega),
              I2.idx_ok29 columns iter.start (by rw [h16]; omega), lift,
              alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
              hmod_sz, List.getElem?_eq_getElem hvec_lt', hcol_get', hm2, hupd]
          · intro j hj
            have hget := array_upd_get_p st st1 iter.start m2 (by rw [h16]; omega) hupd j
            by_cases hjeq : j = iter.start.val
            · subst hjeq
              rw [hget, if_pos rfl]
              exact ⟨by rw [hm2v, hcur], hm2lt⟩
            · rw [hget, if_neg hjeq]
              exact hdone j (by rw [hstart1] at hj; omega)
          · intro j hj1 hj2
            have hget := array_upd_get_p st st1 iter.start m2 (by rw [h16]; omega) hupd j
            rw [hget, if_neg (by rw [hstart1] at hj1; omega)]
            exact hrest j (by rw [hstart1] at hj1; omega) hj2
        · have heq : iter.start.val = 8 := by omega
          have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend, h8]; omega
          have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
              ok (none, iter) := by
            simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
              core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
              core.cmp.impls.PartialOrdUsize.lt, hnlt]
          refine ⟨.done st, ?_, fun j hj => ?_⟩
          · rw [hnext, bind_ok]; simp
          · unfold I2.absIn25
            by_cases hj8 : j < 8
            · rw [if_pos hj8]; exact hdone j (by omega)
            · rw [if_neg hj8, hrest j (by omega) hj]; exact ⟨rfl, hpre_canon j hj⟩)
  obtain ⟨state1, hstate1, hstate1_val⟩ := hloop0
  -- Step C: `loop1` checks rows 1..11 using `evaluate_trace_round_pair`
  have hdiv22 : aspis_statement.poseidon2.POSEIDON2_ROUNDS / 2#usize = ok 11#usize := by
    unfold aspis_statement.poseidon2.POSEIDON2_ROUNDS
    have h2 : (2#usize).val = 2 := rfl
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := 22#usize) (y := 2#usize) (by decide)
    have hqe : q = 11#usize := by
      apply UScalar.eq_of_val_eq
      rw [hqv, h22, h2, h11]
    rw [hq, hqe]
  have hloop1 :
      validate_forest_poseidon_block_loop1 columns block state1 (.Ok ()) 0#usize = ok (.Ok ()) := by
    unfold validate_forest_poseidon_block_loop1
    obtain ⟨res, hres, hok⟩ := I2.loop_ok_inv30
      (fun st : (Array U32 16#usize) × (core.result.Result Unit pair_trace.PoolV1PairTraceErrorV1) × Usize =>
        validate_forest_poseidon_block_loop1.body columns block st.1 st.2.1 st.2.2)
      (fun st => 11 - st.2.2.val)
      (fun st => st.2.1 = .Ok () ∧ st.2.2.val ≤ 11 ∧
        (∀ j < 16, (st.1[j]!).val < I2.pM25) ∧
        (st.2.2.val = 0 → ∀ j < 16,
          (st.1[j]!).val = I2.absIn25 (fun k => (blk[k]!).val) (fun k => (blk[192 + k]!).val) j) ∧
        (1 ≤ st.2.2.val → ∀ j < 16, (st.1[j]!).val = (blk[st.2.2.val * 16 + j]!).val))
      (fun r => r = .Ok ())
      (state1, .Ok (), 0#usize)
      ⟨rfl, by simp, fun j hj => (hstate1_val j hj).2, fun _ j hj => (hstate1_val j hj).1,
        fun h => by simp at h⟩ (by
        rintro ⟨st, res, lrow⟩ ⟨hres_ok, hle, hst_can, hst0, hst_pos⟩
        dsimp only at hres_ok hle hst_can hst0 hst_pos
        subst hres_ok
        unfold validate_forest_poseidon_block_loop1.body
        by_cases hlt_nat : lrow.val < 11
        · have hlt : lrow < 11#usize := (UScalar.lt_equiv _ _).mpr (by rw [h11]; exact hlt_nat)
          have hge11 : ¬ lrow ≥ 11#usize := by
            intro h; have := (UScalar.le_equiv _ _).mp h; rw [h11] at this; omega
          have h2l : (Std.Usize.wrapping_mul 2#usize lrow).val = 2 * lrow.val := by
            have h2 : (2#usize).val = 2 := rfl
            have := usize_wrap_mul_p platform 2#usize lrow (by rw [h2]; omega)
            rw [h2] at this; exact this
          have h2l1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize lrow) 1#usize).val =
              2 * lrow.val + 1 := by
            have h1 : (1#usize).val = 1 := rfl
            have := usize_wrap_add_p platform (Std.Usize.wrapping_mul 2#usize lrow) 1#usize (by rw [h2l, h1]; omega)
            rw [h2l, h1] at this; exact this
          have hl1 : (Std.Usize.wrapping_add lrow 1#usize).val = lrow.val + 1 := by
            have h1 : (1#usize).val = 1 := rfl
            have := usize_wrap_add_p platform lrow 1#usize (by rw [h1]; omega)
            rw [h1] at this; exact this
          -- Evaluate `evaluate_trace_round_pair st lrow`
          have heval : ∃ s2 s3,
              aspis_statement.poseidon2.evaluate_trace_round_pair st lrow = ok (some (s2, s3)) ∧
              ∀ j < 16, (s3[j]!).val = (blk[(lrow.val + 1) * 16 + j]!).val ∧ (s3[j]!).val < I2.pM25 := by
            unfold aspis_statement.poseidon2.evaluate_trace_round_pair
            rw [hdiv22, bind_ok]
            simp only [hge11, ↓reduceIte]
            by_cases hl0 : lrow = 0#usize
            · have hl0v : lrow.val = 0 := by rw [hl0]; rfl
              obtain ⟨s1, hs1⟩ := I2.ext_ex29 st
              have hs1v := I2.ext_lazy_val29 st s1 hs1
              have hs1_can : ∀ j < 16, (s1[j]!).val < I2.pM25 := by
                intro j hj; rw [hs1v j hj]; unfold I2.extLin25; exact Nat.mod_lt _ (by decide)
              obtain ⟨s2, hs2, hs2v⟩ := apply_round_by_index_ok platform s1
                (Std.Usize.wrapping_mul 2#usize lrow) hs1_can (by omega)
              obtain ⟨s3, hs3, hs3v⟩ := apply_round_by_index_ok platform s2
                (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize lrow) 1#usize)
                (fun j hj => (hs2v j hj).2) (by omega)
              refine ⟨s2, s3, ?_, fun j hj => ?_⟩
              · rw [hl0] at hs2 hs3
                have hbr : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some ()) =
                    ok (core.ops.control_flow.ControlFlow.Continue ()) := optBr
                simp [hl0, hs1, lift, hs2, hs3, hbr]
              · refine ⟨?_, (hs3v j hj).2⟩
                rw [(hs3v j hj).1, h2l1, hl0v]
                have hblk1 := hrows.1 j hj
                rw [show (0 + 1) * 16 + j = 16 + j by omega, hblk1]
                rw [I2.full_round_step29 _ 1 (by omega) j]
                unfold I2.leadPair25
                rw [I2.external_initial_agree25]
                apply I2.fullRound_congr25 _ _ _ _ j hj
                intro k hk
                unfold I2.st25
                rw [(hs2v k hk).1, h2l, hl0v, I2.full_round_step29 _ 0 (by omega) k]
                apply I2.fullRound_congr25 _ _ _ _ k hk
                intro m hm
                unfold I2.st25
                rw [hs1v m hm]
                exact I2.extLin_congr25 _ _ (fun n hn => hst0 hl0v n hn) m hm
            · have hlpos : 1 ≤ lrow.val := by
                have hne0 : lrow.val ≠ 0 := by intro h; apply hl0; apply UScalar.eq_of_val_eq; exact h
                omega
              obtain ⟨s2, hs2, hs2v⟩ := apply_round_by_index_ok platform st
                (Std.Usize.wrapping_mul 2#usize lrow) hst_can (by omega)
              obtain ⟨s3, hs3, hs3v⟩ := apply_round_by_index_ok platform s2
                (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize lrow) 1#usize)
                (fun j hj => (hs2v j hj).2) (by omega)
              refine ⟨s2, s3, ?_, fun j hj => ?_⟩
              · have hbr : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some ()) =
                    ok (core.ops.control_flow.ControlFlow.Continue ()) := optBr
                simp [hl0, lift, hs2, hs3, hbr]
              · refine ⟨?_, (hs3v j hj).2⟩
                rw [(hs3v j hj).1, h2l1, hrows.2 lrow.val hlpos hlt_nat j hj]
                unfold I2.rpair25
                apply I2.applyRound_congr25 _ _ _ _ j hj
                intro k hk
                unfold I2.st25
                rw [(hs2v k hk).1, h2l]
                exact I2.applyRound_congr25 _ _ (fun m hm => hst_pos hlpos m hm) _ k hk
          obtain ⟨s2, s3, heval_eq, hs3_val⟩ := heval
          have hrow_ok : validate_forest_poseidon_row columns block (Std.Usize.wrapping_add lrow 1#usize) s3 =
              ok (.Ok ()) := by
            apply validate_forest_poseidon_row_ok platform columns block _ s3 hblock (by omega) hlen
            intro c hc
            rw [hl1, hcol_blk (lrow.val + 1) (by omega) c hc]
            apply UScalar.eq_of_val_eq
            exact (hs3_val c hc).1.symm
          refine ⟨.cont (s3, .Ok (), Std.Usize.wrapping_add lrow 1#usize), ?_,
            ⟨rfl, by dsimp only; omega, fun j hj => (hs3_val j hj).2,
             fun h0 => by dsimp only at h0; omega,
             fun _ j hj => by dsimp only; rw [hl1]; exact (hs3_val j hj).1⟩,
            by dsimp only; omega⟩
          simp [hlt, core.result.Result.is_ok, heval_eq, lift, hrow_ok]
        · have hnlt : ¬ lrow < 11#usize := by
            intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h11] at this; omega
          refine ⟨.done (.Ok ()), ?_, rfl⟩
          simp only [hnlt, ↓reduceIte])
    rw [hres, hok]
  -- Step D: `loop2` checks rows 13..15 are all zero
  have hloop2 :
      validate_forest_poseidon_block_loop2 columns block (.Ok ()) 13#usize = ok (.Ok ()) := by
    unfold validate_forest_poseidon_block_loop2
    obtain ⟨res, hres, hok⟩ := I2.loop_ok_inv30
      (fun st : (core.result.Result Unit pair_trace.PoolV1PairTraceErrorV1) × Usize =>
        validate_forest_poseidon_block_loop2.body columns block st.1 st.2)
      (fun st => 16 - st.2.val)
      (fun st => st.1 = .Ok () ∧ 13 ≤ st.2.val ∧ st.2.val ≤ 16)
      (fun r => r = .Ok ())
      (.Ok (), 13#usize) ⟨rfl, by decide, by decide⟩ (by
        rintro ⟨res, lrow⟩ ⟨hres_ok, hge13, hle16⟩
        dsimp only at hres_ok hge13 hle16
        subst hres_ok
        unfold validate_forest_poseidon_block_loop2.body
        by_cases hlt_nat : lrow.val < 16
        · have hlt : lrow < 16#usize := (UScalar.lt_equiv _ _).mpr (by rw [h16]; exact hlt_nat)
          have hl1 : (Std.Usize.wrapping_add lrow 1#usize).val = lrow.val + 1 := by
            have h1 : (1#usize).val = 1 := rfl
            have := usize_wrap_add_p platform lrow 1#usize (by rw [h1]; omega)
            rw [h1] at this; exact this
          have hrow_ok : validate_forest_poseidon_row columns block lrow
              (Array.repeat 16#usize aspis_core.field.M31.ZERO) = ok (.Ok ()) := by
            apply validate_forest_poseidon_row_ok platform columns block lrow _ hblock hlt_nat hlen
            intro c hc
            rw [hcol_blk lrow.val hlt_nat c hc, htail (lrow.val * 16 + c) (by omega) (by omega)]
            rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD]
            change 0#u32 = (List.replicate 16 aspis_core.field.M31.ZERO)[c]?.getD default
            rw [List.getElem?_replicate, if_pos hc]
            unfold aspis_core.field.M31.ZERO; rfl
          refine ⟨.cont (.Ok (), Std.Usize.wrapping_add lrow 1#usize), ?_,
            ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
          simp only [hlt, ↓reduceIte, core.result.Result.is_ok, bind_ok, hrow_ok, lift]
        · have hnlt : ¬ lrow < 16#usize := by
            intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h16] at this; omega
          refine ⟨.done (.Ok ()), ?_, rfl⟩
          simp only [hnlt, ↓reduceIte])
    rw [hres, hok]
  unfold validate_forest_poseidon_block
  simp only [lift, bind_ok, hstate0, hstate1, hloop1, hloop2]

/-- Step 16: `validate_forest_poseidon_rows` returns `ok (.Ok ())` on banks produced by `CopyRecords.banks`
from `parts` with canonical block inputs. -/
theorem validate_forest_poseidon_rows_ok (platform : I1.PlatformWord64)
    (optBr : StdOptionTryBranchUnit)
    (w : RW) (p : RP) (pt : Parts) (banks : CopyBanks)
    (hchain : ∀ b : Usize, b.val < 57 → rust_writer_chain w p b = ok (pt.blocks.val[b.val]!))
    (hcanon_blk : ∀ b : Nat, b < 57 →
      (∀ j < 16, ((pt.blocks.val[b]!)[j]!).val < I2.pM25) ∧
      (∀ j < 8, ((pt.blocks.val[b]!)[192 + j]!).val < I2.pM25))
    (hlen : ∀ c < 16, (banks.stable[c]!).val.length = 1024 ∧ (banks.late[c]!).val.length = 1024)
    (hcells : ∀ block < 57, ∀ r < 16, ∀ c < 16,
      (if 34 ≤ block ∧ block < 54 then (banks.late[c]!).val[block * 16 + r]!
       else (banks.stable[c]!).val[block * 16 + r]!) =
      (pt.blocks.val[block]!)[r * 16 + c]!) :
    validate_forest_poseidon_rows banks = ok (.Ok ()) := by
  have h34 : (34#usize).val = 34 := rfl
  have h54 : (54#usize).val = 54 := rfl
  have h57 : (57#usize).val = 57 := rfl
  unfold validate_forest_poseidon_rows validate_forest_poseidon_rows_loop
  obtain ⟨res, hres, hok⟩ := I2.loop_ok_inv30
    (fun st : CopyBanks × (core.result.Result Unit pair_trace.PoolV1PairTraceErrorV1) × Usize =>
      validate_forest_poseidon_rows_loop.body st.1 st.2.1 st.2.2)
    (fun st => 57 - st.2.2.val)
    (fun st => st.1 = banks ∧ st.2.1 = .Ok () ∧ st.2.2.val ≤ 57)
    (fun r => r = .Ok ())
    (banks, .Ok (), 0#usize) ⟨rfl, rfl, by simp⟩ (by
      rintro ⟨banks', res, block⟩ ⟨hbanks_eq, hres_ok, hle⟩
      dsimp only at hbanks_eq hres_ok hle
      subst banks'
      subst res
      unfold validate_forest_poseidon_rows_loop.body
      by_cases hlt_nat : block.val < 57
      · have hlt : block < 57#usize := (UScalar.lt_equiv _ _).mpr (by rw [h57]; exact hlt_nat)
        have hb1 : (Std.Usize.wrapping_add block 1#usize).val = block.val + 1 := by
          have h1 : (1#usize).val = 1 := rfl
          have := usize_wrap_add_p platform block 1#usize (by rw [h1]; omega)
          rw [h1] at this; exact this
        by_cases hlate : 34 ≤ block.val ∧ block.val < 54
        · have hge34 : 34#usize ≤ block := (UScalar.le_equiv _ _).mpr (by rw [h34]; exact hlate.1)
          have hlt54 : block < 54#usize := (UScalar.lt_equiv _ _).mpr (by rw [h54]; exact hlate.2)
          have hblk_ok : validate_forest_poseidon_block banks.late block = ok (.Ok ()) := by
            apply validate_forest_poseidon_block_ok platform optBr w p block (pt.blocks.val[block.val]!)
              banks.late hlt_nat (hchain block hlt_nat)
              (hcanon_blk block.val hlt_nat).1 (hcanon_blk block.val hlt_nat).2
              (fun c hc => (hlen c hc).2)
              (fun r hr c hc => by
                have := hcells block.val hlt_nat r hr c hc
                simpa [hlate] using this)
          refine ⟨.cont (banks, .Ok (), Std.Usize.wrapping_add block 1#usize), ?_,
            ⟨rfl, rfl, by dsimp only; omega⟩, by dsimp only; omega⟩
          simp only [hlt, ↓reduceIte, core.result.Result.is_ok, bind_ok, hge34, hlt54, lift]
          change (validate_forest_poseidon_block banks.late block >>= fun result1 =>
            ok (ControlFlow.cont (banks, result1, block.wrapping_add 1#usize))) = _
          simp only [hblk_ok, bind_tc_eq, bind_ok]
        · have hblk_ok : validate_forest_poseidon_block banks.stable block = ok (.Ok ()) := by
            apply validate_forest_poseidon_block_ok platform optBr w p block (pt.blocks.val[block.val]!)
              banks.stable hlt_nat (hchain block hlt_nat)
              (hcanon_blk block.val hlt_nat).1 (hcanon_blk block.val hlt_nat).2
              (fun c hc => (hlen c hc).1)
              (fun r hr c hc => by
                have := hcells block.val hlt_nat r hr c hc
                simpa [hlate] using this)
          refine ⟨.cont (banks, .Ok (), Std.Usize.wrapping_add block 1#usize), ?_,
            ⟨rfl, rfl, by dsimp only; omega⟩, by dsimp only; omega⟩
          by_cases hge34 : 34#usize ≤ block
          · have hge34' : 34 ≤ block.val := by
              have := (UScalar.le_equiv _ _).mp hge34; rw [h34] at this; exact this
            have hnlt54 : ¬ block < 54#usize := by
              intro hc; have := (UScalar.lt_equiv _ _).mp hc; rw [h54] at this; omega
            simp only [hlt, ↓reduceIte, core.result.Result.is_ok, bind_ok, hge34, hnlt54, lift]
            change (validate_forest_poseidon_block banks.stable block >>= fun result1 =>
              ok (ControlFlow.cont (banks, result1, block.wrapping_add 1#usize))) = _
            simp only [hblk_ok, bind_tc_eq, bind_ok]
          · simp only [hlt, ↓reduceIte, core.result.Result.is_ok, bind_ok, hge34, lift]
            change (validate_forest_poseidon_block banks.stable block >>= fun result1 =>
              ok (ControlFlow.cont (banks, result1, block.wrapping_add 1#usize))) = _
            simp only [hblk_ok, bind_tc_eq, bind_ok]
      · have hnlt : ¬ block < 57#usize := by
          intro h; have := (UScalar.lt_equiv _ _).mp h; rw [h57] at this; omega
        refine ⟨.done (.Ok ()), ?_, rfl⟩
        simp only [hnlt, ↓reduceIte])
  rw [hres, hok]

#print axioms write_block_tail_zero
#print axioms apply_round_by_index_ok
#print axioms validate_forest_poseidon_row_ok
#print axioms validate_forest_poseidon_block_ok
#print axioms validate_forest_poseidon_rows_ok
end PTOP.R2L.Inhab
