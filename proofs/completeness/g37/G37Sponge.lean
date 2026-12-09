import CompilerRowPoseidonWriter29e
import CompilerRowOccTwo27
import G37Poseidon
import G37Append
import SpendRelation

/-! G37 Part 5: Value refinement of `pair_forest_copy_builder` (raw, sponge_init, sponge_absorb,
sponge_step, sponge_digest_r, owner_d, note_c2r, note_c3r, note_digest_r, node_digest_r,
out_pair_r, tree_cur_r, records), `PoolV1PairLeafWitnessV1.require_selected_spendable`,
`forest_witness_canonical`, and `PartialEqArray.ne` on M31 digests. 32-bit unconditional. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AspisRefine.G37
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open AspisV8R15.ExactTowerBase
open AspisRefine.Semantic

/-! ### Helper: `PartialEqArray.ne` and `PartialEqShared.ne` on 8-element M31 arrays -/

private theorem usize_sub_of_le (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hlt : a.val < UScalar.size .Usize := by
    have := a.hBounds
    rw [← UScalar.size_def] at this; exact this
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem m31_ne_false_eq (x y : aspis_core.field.M31)
    (h : core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x y = ok false) :
    x = y := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  have hnb : (!b) = false := Result.ok_injective h
  have hbt : b = true := by cases b <;> simp_all
  exact (I2.eq_m31_27 x y b hb).mp hbt

theorem array8_ne_false_eq (a b : Array aspis_core.field.M31 8#usize)
    (h : core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = ok false) :
    a = b := by
  unfold core.array.equality.PartialEqArray.ne at h
  obtain ⟨res, hres, h⟩ := I1.bind_returns _ _ _ h
  have hrt : res = true := by
    have := Result.ok_injective h
    cases res <;> simp_all
  exact (array8_eq_m31_iff a b res hres).mp hrt

theorem array8_shared_ne_false_eq (a b : Array aspis_core.field.M31 8#usize)
    (h : core.cmp.impls.PartialEqShared.ne
      (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31) a b = ok false) :
    a = b := by
  unfold core.cmp.impls.PartialEqShared.ne Array.Insts.CoreCmpPartialEqArray at h
  exact array8_ne_false_eq a b h

/-! ### `raw`, `note_c2r`, `note_c3r` via `from_fn_indexed` -/

theorem raw_eq (d : Array aspis_core.field.M31 8#usize) (r : Array U32 8#usize)
    (h : pair_forest_copy_builder.raw d = ok r) : r = d := by
  unfold pair_forest_copy_builder.raw at h
  have key := I2.from_fn_indexed 8#usize
    pair_forest_copy_builder.raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (fun j x => x = d[j]!) (fun c => c = d) d r rfl ?_ h
  · apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · rw [r.property, d.property]
    · intro i hi1 hi2
      have hi8 : i < 8 := by have := r.property; simpa using hi1
      have hk := key i (by change i < 8; omega)
      simpa [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using hk
  · intro c i x c' hc hi hcall
    subst hc
    simp only [pair_forest_copy_builder.raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
      pair_forest_copy_builder.raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut] at hcall
    obtain ⟨x0, hx0, hcall⟩ := I1.bind_returns _ _ _ hcall
    cases Result.ok_injective hcall
    exact ⟨I2.index_read _ _ _ hx0, rfl⟩

theorem note_c2r_val (v a : U32) (salt c : Array U32 8#usize)
    (h : note_c2r v a salt = ok c) :
    ∀ j < 8, c[j]! = if j = 0 then v else if j = 1 then a else salt[j - 2]! := by
  unfold note_c2r at h
  have key := I2.from_fn_indexed 8#usize
    note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (fun j x => x = if j = 0 then v else if j = 1 then a else salt[j - 2]!)
    (fun st => st = (v, a, salt)) (v, a, salt) c rfl ?_ h
  · intro j hj; exact key j (by change j < 8; omega)
  · intro st i x st' hst hi hcall
    subst hst
    unfold note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 at hcall
    dsimp only at hcall
    unfold note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut at hcall
    change (if i = 0#usize then ok (v, (v, a, salt))
      else if i = 1#usize then ok (a, (v, a, salt))
      else do
        let i2 ← lift (Usize.wrapping_sub i 2#usize)
        let i3 ← Array.index_usize salt i2
        ok (i3, (v, a, salt))) = ok (x, st') at hcall
    by_cases h0 : i = 0#usize
    · rw [if_pos h0] at hcall
      cases Result.ok_injective hcall
      subst h0; exact ⟨rfl, rfl⟩
    · rw [if_neg h0] at hcall
      by_cases h1 : i = 1#usize
      · rw [if_pos h1] at hcall
        cases Result.ok_injective hcall
        subst h1; exact ⟨rfl, rfl⟩
      · rw [if_neg h1] at hcall
        have hi_ge : 2 ≤ i.val := by
          have hne0 : i.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
          have hne1 : i.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq e)
          omega
        simp only [lift, bind_ok] at hcall
        obtain ⟨x0, hx0, hcall⟩ := I1.bind_returns _ _ _ hcall
        have hpair := Prod.mk.inj (Result.ok_injective hcall)
        have hsub : (Usize.wrapping_sub i 2#usize).val = i.val - 2 :=
          usize_sub_of_le i 2#usize (by change 2 ≤ i.val; omega)
        have hr := I2.index_read salt (Usize.wrapping_sub i 2#usize) x0 hx0
        rw [hsub] at hr
        have hne0 : i.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
        have hne1 : i.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq e)
        simp only [hne0, hne1, ↓reduceIte]
        exact ⟨by rw [← hpair.1]; exact hr, hpair.2.symm⟩

theorem note_c3r_val (salt c : Array U32 8#usize)
    (h : note_c3r salt = ok c) :
    ∀ j < 8, c[j]! = if j < 2 then salt[j + 6]! else 0#u32 := by
  unfold note_c3r at h
  have key := I2.from_fn_indexed 8#usize
    note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (fun j x => x = if j < 2 then salt[j + 6]! else 0#u32)
    (fun st => st = salt) salt c rfl ?_ h
  · intro j hj; exact key j (by change j < 8; omega)
  · intro st i x st' hst hi hcall
    subst st
    simp only [note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
      note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut] at hcall
    by_cases h0 : i = 0#usize
    · rw [if_pos h0] at hcall
      obtain ⟨x0, hx0, hcall⟩ := I1.bind_returns _ _ _ hcall
      have hpair := Prod.mk.inj (Result.ok_injective hcall)
      subst h0
      exact ⟨by rw [← hpair.1]; exact I2.index_read salt 6#usize x0 hx0, hpair.2.symm⟩
    · rw [if_neg h0] at hcall
      by_cases h1 : i = 1#usize
      · rw [if_pos h1] at hcall
        obtain ⟨x0, hx0, hcall⟩ := I1.bind_returns _ _ _ hcall
        have hpair := Prod.mk.inj (Result.ok_injective hcall)
        subst h1
        exact ⟨by rw [← hpair.1]; exact I2.index_read salt 7#usize x0 hx0, hpair.2.symm⟩
      · rw [if_neg h1] at hcall
        have hpair := Prod.mk.inj (Result.ok_injective hcall)
        have hne0 : i.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
        have hne1 : i.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq e)
        have hge2 : ¬ i.val < 2 := by omega
        simp only [hge2, ↓reduceIte]
        exact ⟨hpair.1.symm, hpair.2.symm⟩

/-! ### Sponge state abstraction and `sponge_init` / `sponge_absorb` / `sponge_step` / `sponge_digest_r` -/

def absStatePA (s : Array U32 16#usize) : Fin 16 → M31Exact :=
  fun i => absM31PA (s[i.val]!)

theorem sponge_init_abs (domain len : U32) (s : Array U32 16#usize)
    (h : aspis_r0_block_writer_copies.sponge_init domain len = ok s) :
    absStatePA s = R0P.spongeInit (absM31PA domain) (absM31PA len) := by
  unfold aspis_r0_block_writer_copies.sponge_init at h
  obtain ⟨s1, hs1, h⟩ := I1.bind_returns _ _ _ h
  have u1 := I2.upd_val25 _ _ _ _ hs1
  have u2 := I2.upd_val25 _ _ _ _ h
  funext i
  unfold absStatePA R0P.spongeInit
  rw [u2]
  by_cases h9 : i.val = 9
  · have hi9 : i = 9 := Fin.ext h9
    have hi8 : i ≠ 8 := fun e => by have := congrArg Fin.val e; omega
    rw [if_pos (by change i.val = 9; exact h9), if_neg hi8, if_pos hi9]
  · rw [if_neg (by change i.val ≠ 9; exact h9), u1]
    by_cases h8 : i.val = 8
    · have hi8 : i = 8 := Fin.ext h8
      rw [if_pos (by change i.val = 8; exact h8), if_pos hi8]
    · have hi8 : i ≠ 8 := fun e => h8 (congrArg Fin.val e)
      have hi9 : i ≠ 9 := fun e => h9 (congrArg Fin.val e)
      rw [if_neg (by change i.val ≠ 8; exact h8), if_neg hi8, if_neg hi9,
        I2.zero16_lane29 i.val i.isLt]
      rfl

private theorem sponge_absorb_loop_val (chunk : Array U32 8#usize) (len : Usize)
    (lane : Usize) (hl8 : lane.val ≤ 8) (ab ab' : Array U32 16#usize)
    (hinv_lo : ∀ k < lane.val, ab[k]! = if k < len.val then chunk[k]! else 0#u32)
    (hinv_hi : ∀ k, lane.val ≤ k → k < 16 → ab[k]! = 0#u32)
    (h : aspis_r0_block_writer_copies.sponge_absorb_loop chunk len ab lane = ok ab') :
    (∀ k < 8, ab'[k]! = if k < len.val then chunk[k]! else 0#u32) ∧
    (∀ k, 8 ≤ k → k < 16 → ab'[k]! = 0#u32) := by
  unfold aspis_r0_block_writer_copies.sponge_absorb_loop at h
  rw [loop.eq_1] at h
  dsimp only at h
  obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
  unfold aspis_r0_block_writer_copies.sponge_absorb_loop.body at hbody
  by_cases hlt : lane < 8#usize
  · rw [if_pos hlt] at hbody
    have hl : lane.val < 8 := by simpa using hlt
    have hinc : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      I2.usize_succ30 platformWord_holds lane (by omega)
    obtain ⟨ab1, hab1, hbody⟩ := I1.bind_returns _ _ _ hbody
    simp only [lift, bind_ok] at hbody
    have hcf : cf = .cont (ab1, Usize.wrapping_add lane 1#usize) := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    have hab1_eq : ∀ k < 16, ab1[k]! =
        if k = lane.val then (if lane.val < len.val then chunk[lane.val]! else 0#u32) else ab[k]! := by
      intro k hk
      by_cases hll : lane < len
      · rw [if_pos hll] at hab1
        have hll' : lane.val < len.val := by simpa using hll
        obtain ⟨x, hx, hab1⟩ := I1.bind_returns _ _ _ hab1
        have hxr := I2.index_read chunk lane x hx
        have hu := I2.upd_val25 _ _ _ _ hab1 k
        rw [hu, hxr, if_pos hll']
      · rw [if_neg hll] at hab1
        have hll' : ¬ lane.val < len.val := by simpa using hll
        have heq : ab = ab1 := Result.ok_injective hab1
        subst heq
        rw [if_neg hll']
        by_cases hkl : k = lane.val
        · rw [if_pos hkl, hkl]; exact hinv_hi lane.val (le_refl _) (by omega)
        · rw [if_neg hkl]
    exact sponge_absorb_loop_val chunk len (Usize.wrapping_add lane 1#usize) (by rw [hinc]; omega) ab1 ab'
      (fun k hk => by
        rw [hab1_eq k (by omega)]
        by_cases hkl : k = lane.val
        · subst hkl; simp
        · rw [if_neg hkl]; exact hinv_lo k (by rw [hinc] at hk; omega))
      (fun k hk1 hk2 => by
        rw [hab1_eq k hk2, if_neg (by rw [hinc] at hk1; omega)]
        exact hinv_hi k (by rw [hinc] at hk1; omega) hk2)
      h
  · rw [if_neg hlt] at hbody
    have hl : lane.val = 8 := by
      have hge : 8 ≤ lane.val := by simpa using hlt
      omega
    have hcf : cf = .done ab := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    have hab : ab = ab' := Result.ok_injective h
    subst hab
    exact ⟨fun k hk => hinv_lo k (by omega), fun k hk1 hk2 => hinv_hi k (by omega) hk2⟩
termination_by 8 - lane.val
decreasing_by simp only [hinc]; omega

theorem sponge_absorb_val (chunk : Array U32 8#usize) (len : Usize) (ab : Array U32 16#usize)
    (h : aspis_r0_block_writer_copies.sponge_absorb chunk len = ok ab) :
    (∀ k < 8, ab[k]! = if k < len.val then chunk[k]! else 0#u32) ∧
    (∀ k, 8 ≤ k → k < 16 → ab[k]! = 0#u32) := by
  unfold aspis_r0_block_writer_copies.sponge_absorb at h
  exact sponge_absorb_loop_val chunk len 0#usize (by decide) _ ab
    (fun k hk => by simp at hk) (fun k _ hk => I2.zero16_lane29 k hk) h

theorem sponge_step_abs (pre : Array U32 16#usize) (chunk : Array U32 8#usize) (len : Usize)
    (out : Array U32 16#usize)
    (h : pair_forest_copy_builder.sponge_step pre chunk len = ok out) :
    (∀ k < 16, (out[k]!).val < I2.pM25) ∧
    absStatePA out = R0P.spongeStep (absStatePA pre)
      (fun i => if i.val < len.val then absM31PA (chunk[i.val]!) else 0) := by
  unfold pair_forest_copy_builder.sponge_step at h
  obtain ⟨ab, hab, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨rounds, hperm, h⟩ := I1.bind_returns _ _ _ h
  unfold pair_forest_copy_builder.perm at hperm
  have pm := I2.perm_rounds_model29 platformWord_holds pre ab rounds hperm 10 (by omega)
  have r10 : out = rounds[10]! := I2.index_read rounds 10#usize out h
  have ⟨hab_lo, hab_hi⟩ := sponge_absorb_val chunk len ab hab
  have hcanon : ∀ k < 16, (out[k]!).val < I2.pM25 := by
    intro k hk
    have h10 := (I2.perm_rounds_val25 platformWord_holds pre ab rounds hperm).2 10 (by omega) (by omega) k hk
    rw [r10, h10]
    unfold I2.rpair25
    change I2.extLin25 _ k < I2.pM25
    unfold I2.extLin25
    exact Nat.mod_lt _ (by decide)
  refine ⟨hcanon, ?_⟩
  funext i
  unfold absStatePA R0P.spongeStep absM31PA
  rw [r10, pm i.val i.isLt, ← I2.permModel_eq_iter29 _ i.val i.isLt, permModel29_cast_eq _ i]
  apply congrFun (congrArg R0P.poseidonPermutation _) i
  funext j
  unfold I2.absIn25 I2.st25 R0P.absorb
  by_cases hj8 : j.val < 8
  · rw [if_pos hj8, dif_pos hj8, hab_lo j.val hj8]
    change ((((pre[j.val]!).val + (if j.val < len.val then chunk[j.val]! else 0#u32).val) % I2.pM25 : Nat) : M31Exact) =
      ((pre[j.val]!).val : M31Exact) + (if j.val < len.val then ((chunk[j.val]!).val : M31Exact) else 0)
    by_cases hjl : j.val < len.val
    · rw [if_pos hjl, if_pos hjl, ZMod.natCast_mod]
      push_cast; rfl
    · rw [if_neg hjl, if_neg hjl]
      have h0 : (0#u32).val = 0 := rfl
      rw [h0, Nat.add_zero, ZMod.natCast_mod, add_zero]
  · rw [if_neg hj8, dif_neg hj8]

theorem sponge_digest_r_abs (pre : Array U32 16#usize) (chunk : Array U32 8#usize) (len : Usize)
    (d : Array U32 8#usize)
    (h : pair_forest_copy_builder.sponge_digest_r pre chunk len = ok d) :
    (∀ k < 8, (d[k]!).val < I2.pM25) ∧
    absDigestPA d = R0P.digestOf (R0P.spongeStep (absStatePA pre)
      (fun i => if i.val < len.val then absM31PA (chunk[i.val]!) else 0)) := by
  unfold pair_forest_copy_builder.sponge_digest_r pair_forest_copy_builder.block_digest_r at h
  obtain ⟨ab, hab, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨rounds, hperm, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  have hstep : pair_forest_copy_builder.sponge_step pre chunk len = ok a1 := by
    unfold pair_forest_copy_builder.sponge_step
    rw [hab, bind_ok, hperm, bind_ok, ha1]
  have ⟨hc, hs⟩ := sponge_step_abs pre chunk len a1 hstep
  have hd := I2.digest8_val29 a1 d h
  refine ⟨fun k hk => by rw [hd k hk]; exact hc k (by omega), ?_⟩
  funext i
  have hdi := hd i.val i.isLt
  have hsi := congrFun hs ⟨i.val, by omega⟩
  simpa [absDigestPA, absStatePA, R0P.digestOf, hdi] using hsi

/-! ### `owner_d` and `note_digest_r` (for `h = 3, 26, 29, 32`) -/

theorem owner_d_abs (w : RW) (d : Array U32 8#usize)
    (h : owner_d w = ok d) :
    (∀ k < 8, (d[k]!).val < I2.pM25) ∧ absDigestPA d = R0P.ownerKey (absDigestPA w.sk) := by
  unfold owner_d init_owner at h
  obtain ⟨s0, hs0, h⟩ := I1.bind_returns _ _ _ h
  have ⟨hc, hd⟩ := sponge_digest_r_abs s0 w.sk 8#usize d h
  refine ⟨hc, ?_⟩
  rw [hd, sponge_init_abs _ _ s0 hs0]
  unfold R0P.ownerKey
  have hdom : absM31PA 1095958529#u32 = (0x4153_0001 : M31Exact) := rfl
  have hlen : absM31PA 8#u32 = (8 : M31Exact) := rfl
  have hsk : (fun i : Fin 8 => if i.val < (8#usize).val then absM31PA w.sk[i.val]! else 0) = absDigestPA w.sk := by
    funext i; simp [absDigestPA, i.isLt]
  rw [hdom, hlen, hsk]

private theorem note_commitment_chain_abs (pk : Array U32 8#usize) (v a : U32) (salt : Array U32 8#usize)
    (s0 s1 s2 : Array U32 16#usize) (c2 c3 d : Array U32 8#usize)
    (hs0 : init_note = ok s0)
    (hs1 : pair_forest_copy_builder.sponge_step s0 pk 8#usize = ok s1)
    (hc2 : note_c2r v a salt = ok c2)
    (hs2 : pair_forest_copy_builder.sponge_step s1 c2 8#usize = ok s2)
    (hc3 : note_c3r salt = ok c3)
    (hd : sponge_digest_r s2 c3 2#usize = ok d) :
    (∀ k < 8, (d[k]!).val < I2.pM25) ∧
    absDigestPA d = R0P.noteCommitment (absDigestPA pk) (absM31PA v) (absM31PA a) (absDigestPA salt) := by
  have h0 := sponge_init_abs 1095958531#u32 18#u32 s0 hs0
  have ⟨_, h1⟩ := sponge_step_abs s0 pk 8#usize s1 hs1
  have ⟨_, h2⟩ := sponge_step_abs s1 c2 8#usize s2 hs2
  have ⟨hcan, h3⟩ := sponge_digest_r_abs s2 c3 2#usize d hd
  have vc2 := note_c2r_val v a salt c2 hc2
  have vc3 := note_c3r_val salt c3 hc3
  refine ⟨hcan, ?_⟩
  rw [h3, h2, h1, h0]
  unfold R0P.noteCommitment
  have hdom : absM31PA 1095958531#u32 = (0x4153_0003 : M31Exact) := by rfl
  have hlen : absM31PA 18#u32 = (18 : M31Exact) := by rfl
  rw [hdom, hlen]
  have hpk : (fun i : Fin 8 => if i.val < (8#usize).val then absM31PA pk[i.val]! else 0) = absDigestPA pk := by
    funext i; simp [absDigestPA, i.isLt]
  have hch2 : (fun i : Fin 8 => if i.val < (8#usize).val then absM31PA c2[i.val]! else 0) =
      (fun i : Fin 8 => if i.val = 0 then absM31PA v else if i.val = 1 then absM31PA a else absDigestPA salt ⟨i.val - 2, by omega⟩) := by
    funext i
    simp only [show i.val < (8#usize).val from i.isLt, ↓reduceIte, vc2 i.val i.isLt]
    by_cases h0' : i.val = 0
    · simp [h0']
    · by_cases h1' : i.val = 1
      · simp [h0', h1']
      · simp [h0', h1', absDigestPA]
  have hch3 : (fun i : Fin 8 => if i.val < (2#usize).val then absM31PA c3[i.val]! else 0) =
      (fun i : Fin 8 => if h : i.val < 2 then absDigestPA salt ⟨i.val + 6, by omega⟩ else 0) := by
    funext i
    have h2' : (2#usize).val = 2 := rfl
    rw [h2']
    by_cases hi2 : i.val < 2
    · rw [if_pos hi2, dif_pos hi2, vc3 i.val i.isLt, if_pos hi2]; rfl
    · rw [if_neg hi2, dif_neg hi2]
  rw [hpk, hch2, hch3]

theorem note_digest_r_input_abs (w : RW) (p : RP) (d : Array U32 8#usize)
    (h : note_digest_r w p 3#usize = ok d) :
    (∀ k < 8, (d[k]!).val < I2.pM25) ∧
    absDigestPA d = R0P.noteCommitment (R0P.ownerKey (absDigestPA w.sk))
      (absM31PA w.input_value) (absM31PA p.asset) (absDigestPA w.salt) := by
  unfold note_digest_r at h
  obtain ⟨pre, hpre, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨ch3, hch3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨len3, hlen3, h⟩ := I1.bind_returns _ _ _ h
  have hlen3' : len3 = 2#usize := by
    unfold sclen at hlen3; exact (Result.ok_injective hlen3).symm
  subst hlen3'
  have hch3 : note_c3r w.salt = ok ch3 := by
    unfold schunk at hch3; exact hch3
  unfold sponge_pre at hpre
  obtain ⟨s0, hs0, hpre⟩ := I1.bind_returns _ _ _ hpre
  obtain ⟨pk, hpk, hpre⟩ := I1.bind_returns _ _ _ hpre
  obtain ⟨l1, hl1, hpre⟩ := I1.bind_returns _ _ _ hpre
  obtain ⟨s1, hs1, hpre⟩ := I1.bind_returns _ _ _ hpre
  obtain ⟨c2, hc2, hpre⟩ := I1.bind_returns _ _ _ hpre
  obtain ⟨l2, hl2, hpre⟩ := I1.bind_returns _ _ _ hpre
  have hl1' : l1 = 8#usize := by unfold sclen at hl1; exact (Result.ok_injective hl1).symm
  have hl2' : l2 = 8#usize := by unfold sclen at hl2; exact (Result.ok_injective hl2).symm
  subst hl1' hl2'
  have hpk' : owner_d w = ok pk := by unfold schunk at hpk; exact hpk
  have hc2' : note_c2r w.input_value p.asset w.salt = ok c2 := by unfold schunk at hc2; exact hc2
  have ⟨hcan, hnc⟩ := note_commitment_chain_abs pk w.input_value p.asset w.salt s0 s1 pre c2 ch3 d
    hs0 hs1 hc2' hpre hch3 h
  rw [(owner_d_abs w pk hpk').2] at hnc
  exact ⟨hcan, hnc⟩

theorem note_digest_r_nullifier_abs (w : RW) (p : RP) (d : Array U32 8#usize)
    (h : note_digest_r w p 26#usize = ok d) :
    (∀ k < 8, (d[k]!).val < I2.pM25) ∧
    absDigestPA d = R0P.nullifierHash (absDigestPA w.sk) (absDigestPA w.salt) := by
  unfold note_digest_r at h
  obtain ⟨pre, hpre, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨ch26, hch26, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨len26, hlen26, h⟩ := I1.bind_returns _ _ _ h
  have hlen26' : len26 = 8#usize := by unfold sclen at hlen26; exact (Result.ok_injective hlen26).symm
  have hch26' : ch26 = w.salt := by unfold schunk at hch26; exact (Result.ok_injective hch26).symm
  subst hlen26' hch26'
  unfold sponge_pre at hpre
  obtain ⟨s0, hs0, hpre⟩ := I1.bind_returns _ _ _ hpre
  obtain ⟨ch25, hch25, hpre⟩ := I1.bind_returns _ _ _ hpre
  obtain ⟨len25, hlen25, hpre⟩ := I1.bind_returns _ _ _ hpre
  have hlen25' : len25 = 8#usize := by unfold sclen at hlen25; exact (Result.ok_injective hlen25).symm
  have hch25' : ch25 = w.sk := by unfold schunk at hch25; exact (Result.ok_injective hch25).symm
  subst hlen25' hch25'
  have h0 := sponge_init_abs 1095958530#u32 16#u32 s0 hs0
  have ⟨_, h1⟩ := sponge_step_abs s0 w.sk 8#usize pre hpre
  have ⟨hcan, h2⟩ := sponge_digest_r_abs pre w.salt 8#usize d h
  refine ⟨hcan, ?_⟩
  rw [h2, h1, h0]
  unfold R0P.nullifierHash
  have hdom : absM31PA 1095958530#u32 = (0x4153_0002 : M31Exact) := by rfl
  have hlen : absM31PA 16#u32 = (16 : M31Exact) := by rfl
  rw [hdom, hlen]
  have hsk : (fun i : Fin 8 => if i.val < (8#usize).val then absM31PA w.sk[i.val]! else 0) = absDigestPA w.sk := by
    funext i; simp [absDigestPA, i.isLt]
  have hsa : (fun i : Fin 8 => if i.val < (8#usize).val then absM31PA w.salt[i.val]! else 0) = absDigestPA w.salt := by
    funext i; simp [absDigestPA, i.isLt]
  rw [hsk, hsa]

theorem recip_dr_abs (w : RW) (p : RP) (d : Array U32 8#usize)
    (h : recip_dr w p = ok d) :
    (∀ k < 8, (d[k]!).val < I2.pM25) ∧
    absDigestPA d = R0P.noteCommitment (absDigestPA w.recipient_owner)
      (absM31PA w.output_value) (absM31PA p.asset) (absDigestPA w.recipient_salt) := by
  unfold recip_dr note_digest_r at h
  obtain ⟨pre, hpre, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨ch3, hch3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨len3, hlen3, h⟩ := I1.bind_returns _ _ _ h
  have hlen3' : len3 = 2#usize := by unfold sclen at hlen3; exact (Result.ok_injective hlen3).symm
  subst hlen3'
  have hch3' : note_c3r w.recipient_salt = ok ch3 := by unfold schunk at hch3; exact hch3
  unfold sponge_pre at hpre
  obtain ⟨s0, hs0, hpre1⟩ := I1.bind_returns _ _ _ hpre
  obtain ⟨pk, hpk, hpre2⟩ := I1.bind_returns _ _ _ hpre1
  obtain ⟨l1, hl1, hpre3⟩ := I1.bind_returns _ _ _ hpre2
  obtain ⟨s1, hs1, hpre4⟩ := I1.bind_returns _ _ _ hpre3
  obtain ⟨c2, hc2, hpre5⟩ := I1.bind_returns _ _ _ hpre4
  obtain ⟨l2, hl2, hpre6⟩ := I1.bind_returns _ _ _ hpre5
  have hl1' : l1 = 8#usize := by unfold sclen at hl1; exact (Result.ok_injective hl1).symm
  have hl2' : l2 = 8#usize := by unfold sclen at hl2; exact (Result.ok_injective hl2).symm
  have hpk' : pk = w.recipient_owner := by unfold schunk at hpk; exact (Result.ok_injective hpk).symm
  subst hl1' hl2' hpk'
  have hc2' : note_c2r w.output_value p.asset w.recipient_salt = ok c2 := by unfold schunk at hc2; exact hc2
  exact note_commitment_chain_abs w.recipient_owner w.output_value p.asset w.recipient_salt
    s0 s1 pre c2 ch3 d hs0 hs1 hc2' hpre6 hch3' h

theorem change_dr_abs (w : RW) (p : RP) (d : Array U32 8#usize)
    (h : change_dr w p = ok d) :
    (∀ k < 8, (d[k]!).val < I2.pM25) ∧
    absDigestPA d = R0P.noteCommitment (absDigestPA w.change_owner)
      (absM31PA w.change_value) (absM31PA p.asset) (absDigestPA w.change_salt) := by
  unfold change_dr note_digest_r at h
  obtain ⟨pre, hpre, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨ch3, hch3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨len3, hlen3, h⟩ := I1.bind_returns _ _ _ h
  have hlen3' : len3 = 2#usize := by unfold sclen at hlen3; exact (Result.ok_injective hlen3).symm
  subst hlen3'
  have hch3' : note_c3r w.change_salt = ok ch3 := by unfold schunk at hch3; exact hch3
  unfold sponge_pre at hpre
  obtain ⟨s0, hs0, hpre1⟩ := I1.bind_returns _ _ _ hpre
  obtain ⟨pk, hpk, hpre2⟩ := I1.bind_returns _ _ _ hpre1
  obtain ⟨l1, hl1, hpre3⟩ := I1.bind_returns _ _ _ hpre2
  obtain ⟨s1, hs1, hpre4⟩ := I1.bind_returns _ _ _ hpre3
  obtain ⟨c2, hc2, hpre5⟩ := I1.bind_returns _ _ _ hpre4
  obtain ⟨l2, hl2, hpre6⟩ := I1.bind_returns _ _ _ hpre5
  have hl1' : l1 = 8#usize := by unfold sclen at hl1; exact (Result.ok_injective hl1).symm
  have hl2' : l2 = 8#usize := by unfold sclen at hl2; exact (Result.ok_injective hl2).symm
  have hpk' : pk = w.change_owner := by unfold schunk at hpk; exact (Result.ok_injective hpk).symm
  subst hl1' hl2' hpk'
  have hc2' : note_c2r w.change_value p.asset w.change_salt = ok c2 := by unfold schunk at hc2; exact hc2
  exact note_commitment_chain_abs w.change_owner w.change_value p.asset w.change_salt
    s0 s1 pre c2 ch3 d hs0 hs1 hc2' hpre6 hch3' h

/-! ### `node_digest_r`, `out_pair_r`, `tree_cur_r` -/

theorem node_digest_r_abs (L R D : Array U32 8#usize)
    (hR7 : (R[7]!).val < I2.pM25)
    (h : node_digest_r L R = ok D) :
    (∀ k < 8, (D[k]!).val < I2.pM25) ∧
    absDigestPA D = R0P.nodeCompress (absDigestPA L) (absDigestPA R) := by
  have hv := I2.node_digest_r_val29 platformWord_holds L R D hR7 h
  refine ⟨fun k hk => (hv k hk).2, ?_⟩
  funext i
  unfold absDigestPA absM31PA
  rw [(hv i.val i.isLt).1]
  exact parentL29_cast_eq L R i

theorem out_pair_r_transfer_abs (w : RW) (p : RP) (rec chg op : Array U32 8#usize)
    (htr : p.transfer = true)
    (hrec : recip_dr w p = ok rec)
    (hchg : change_dr w p = ok chg)
    (hop : out_pair_r w p = ok op) :
    (∀ k < 8, (op[k]!).val < I2.pM25) ∧
    absDigestPA op = R0P.nodeCompress (absDigestPA rec) (absDigestPA chg) := by
  unfold out_pair_r at hop
  rw [htr, if_pos rfl, hrec, bind_ok, hchg, bind_ok] at hop
  exact node_digest_r_abs rec chg op ((change_dr_abs w p chg hchg).1 7 (by omega)) hop

theorem out_pair_r_withdrawal_abs (w : RW) (p : RP) (chg op : Array U32 8#usize)
    (htr : p.transfer = false)
    (hchg : change_dr w p = ok chg)
    (hop : out_pair_r w p = ok op) :
    (∀ k < 8, (op[k]!).val < I2.pM25) ∧
    absDigestPA op = R0P.nodeCompress (absDigestPA chg) (fun _ => 0) := by
  unfold out_pair_r at hop
  rw [htr, if_neg (by decide), hchg, bind_ok] at hop
  have hz7 : (ZERO8[7]!).val < I2.pM25 := by
    unfold ZERO8; simp [Array.getElem!_Nat_eq, Array.repeat_val, I2.pM25]
  have ⟨hcan, habs⟩ := node_digest_r_abs chg ZERO8 op hz7 hop
  refine ⟨hcan, ?_⟩
  have hz : absDigestPA ZERO8 = fun _ => 0 := by
    funext i
    unfold absDigestPA absM31PA ZERO8
    rcases i with ⟨i, hi⟩
    interval_cases i <;> rfl
  rw [habs, hz]

def pathOfRW (w : RW) : Fin 24 → Bool × R0P.Digest M31Exact :=
  fun i => (w.bits[i.val]! != 0#u32, absDigestPA (w.sibs[i.val]!))

theorem tree_cur_r_abs (w : RW) (p : RP) (leaf : Array U32 8#usize)
    (hleaf : input_leaf_r w p = ok leaf)
    (hleaf7 : (leaf[7]!).val < I2.pM25)
    (hsib7 : ∀ j < 24, ((w.sibs[j]!)[7]!).val < I2.pM25) :
    ∀ (n : Nat) (nu : Usize) (hnu : nu.val = n) (hn : n ≤ 24) (cur : Array U32 8#usize),
      tree_cur_r w p nu = ok cur →
      (∀ k < 8, (cur[k]!).val < I2.pM25) ∧
      absDigestPA cur = R0P.merkleRootAux (absDigestPA leaf) (pathOfRW w) n := by
  intro n
  induction n with
  | zero =>
    intro nu hnu _ cur hcur
    have hnu0 : nu = 0#usize := UScalar.eq_of_val_eq hnu
    subst hnu0
    unfold tree_cur_r at hcur
    rw [if_pos rfl] at hcur
    have heq : cur = leaf := (Result.ok_injective (hleaf.symm.trans hcur)).symm
    subst heq
    have hcan := (note_digest_r_input_abs w p cur hleaf).1
    exact ⟨hcan, rfl⟩
  | succ m ih =>
    intro nu hnu hm cur hcur
    unfold tree_cur_r at hcur
    have hnz : nu ≠ 0#usize := by
      intro heq; have := congrArg UScalar.val heq; rw [hnu] at this; simp at this
    rw [if_neg hnz] at hcur
    simp only [lift, bind_ok] at hcur
    set mu := Usize.wrapping_sub nu 1#usize
    have hmu : mu.val = m := by
      have hsub := usize_sub_of_le nu 1#usize (by change 1 ≤ nu.val; omega)
      have h1 : (1#usize).val = 1 := rfl
      change (Usize.wrapping_sub nu 1#usize).val = m
      rw [hsub, h1]; omega
    obtain ⟨prev, hprev, hcur⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨sib, hsib, hcur⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨b, hb, hcur⟩ := I1.bind_returns _ _ _ hcur
    obtain ⟨⟨l, r⟩, hord, hcur⟩ := I1.bind_returns _ _ _ hcur
    have ⟨hp_can, hp_abs⟩ := ih mu hmu (by omega) prev hprev
    have hsib_eq : sib = w.sibs[m]! := by
      rw [← hmu]; exact I2.index_read w.sibs mu sib hsib
    subst hsib_eq
    have hb_eq : b = (w.bits[m]! != 0#u32) := by
      unfold bit_b at hb
      obtain ⟨bi, hbi, hb⟩ := I1.bind_returns _ _ _ hb
      have hbi' : bi = w.bits[m]! := by rw [← hmu]; exact I2.index_read w.bits mu bi hbi
      subst hbi'
      exact (Result.ok_injective hb).symm
    subst hb_eq
    unfold ordered_r at hord
    have hm24 : m < 24 := by omega
    conv_rhs => unfold R0P.merkleRootAux
    simp only [hm24, ↓reduceDIte, R0P.merkleStep, pathOfRW]
    by_cases hbt : (w.bits[m]! != 0#u32) = true
    · rw [if_pos hbt] at hord
      have hlr := Result.ok_injective hord
      cases hlr
      rw [if_pos hbt]
      have ⟨hc, ha⟩ := node_digest_r_abs (w.sibs[m]!) prev cur (hp_can 7 (by omega)) hcur
      exact ⟨hc, by rw [ha, hp_abs]⟩
    · rw [if_neg hbt] at hord
      have hlr := Result.ok_injective hord
      cases hlr
      rw [if_neg hbt]
      have ⟨hc, ha⟩ := node_digest_r_abs prev (w.sibs[m]!) cur (hsib7 m hm24) hcur
      exact ⟨hc, by rw [ha, hp_abs]⟩

/-! ### `records_loop` and `records` extraction -/

private abbrev SuperSibs3 := Array (Array aspis_core.field.M31 8#usize) 3#usize
private abbrev Bool3 := Array Bool 3#usize
private abbrev M31Dig8 := Array aspis_core.field.M31 8#usize
private abbrev Bits24 := Array U32 24#usize
private abbrev Sibs24 := Array (Array U32 8#usize) 24#usize

private theorem records_loop_facts
    (a : SuperSibs3)
    (a1 : Bool3) (sel : Bool)
    (pvmwv : aspis_statement.pool_v1.payment_relation.PoolV1MembershipWitnessV1)
    (other : M31Dig8)
    (k : U32) (hk24 : k.val ≤ 24)
    (bits bits' : Bits24)
    (sibs sibs' : Sibs24)
    (hinv0 : 0 < k.val → bits[0]! = (if sel then 1#u32 else 0#u32) ∧ sibs[0]! = other)
    (hinv_sib : ∀ j < k.val,
      (j = 0 → sibs[j]! = other) ∧
      (1 ≤ j → j ≤ 20 → sibs[j]! = pvmwv.siblings[j - 1]!) ∧
      (21 ≤ j → j < 24 → sibs[j]! = a[j - 21]!))
    (h : records_loop { start := k, «end» := 24#u32 } a a1 sel pvmwv other bits sibs = ok (bits', sibs')) :
    bits'[0]! = (if sel then 1#u32 else 0#u32) ∧
    sibs'[0]! = other ∧
    ∀ j < 24,
      (j = 0 → sibs'[j]! = other) ∧
      (1 ≤ j → j ≤ 20 → sibs'[j]! = pvmwv.siblings[j - 1]!) ∧
      (21 ≤ j → j < 24 → sibs'[j]! = a[j - 21]!) := by
  unfold records_loop at h
  rw [loop.eq_1] at h
  dsimp only at h
  obtain ⟨cf, hbody, hloop⟩ := I1.bind_returns _ _ _ h
  unfold records_loop.body at hbody
  by_cases hlt : k < 24#u32
  · have hk : k.val < 24 := by simpa using hlt
    have hk_max : k.val < UScalar.max .U32 := by
      have hm : UScalar.max .U32 = 4294967295 := by simp [UScalar.max_def]
      omega
    have hk_inc : (U32.wrapping_add k 1#u32).val = k.val + 1 := by
      rw [U32.wrapping_add_val_eq]
      have hsz : UScalar.size .U32 = 2 ^ 32 := by simp [UScalar.size_def]
      have h1 : (1#u32).val = 1 := rfl
      rw [h1, hsz]; exact Nat.mod_eq_of_lt (by omega)
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepU32
        { start := k, «end» := 24#u32 } =
        ok (some k, { start := U32.wrapping_add k 1#u32, «end» := 24#u32 }) := by
      have hk_max' : k.val < U32.max := by simpa [U32.max] using hk_max
      simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
        core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
        core.cmp.impls.PartialOrdU32.lt, hk, hk_max']
      exact UScalar.eq_of_val_eq (by rw [hk_inc]; rfl)
    rw [hnext, bind_ok] at hbody
    obtain ⟨lvl, hlvl, hbody⟩ := I1.bind_returns _ _ _ hbody
    have hlvl_eq : lvl = UScalar.cast .Usize k := (Result.ok_injective hlvl).symm
    subst hlvl_eq
    have hlvl_val : (UScalar.cast .Usize k).val = k.val := by
      rw [UScalar.cast_val_eq]
      have hmax := PlatformWord.uscalar_usize_max_ge
      have hpos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
      have hsz : UScalar.size .Usize = UScalar.max .Usize + 1 := by
        simp only [UScalar.size_def, UScalar.max_def]; omega
      have hlt_sz : k.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [← UScalar.size_def, hsz]; omega
      exact Nat.mod_eq_of_lt hlt_sz
    obtain ⟨⟨pvmwv1, iter2, bit, sib⟩, hbranch, hbody1⟩ := I1.bind_returns _ _ _ hbody
    obtain ⟨bits1, hbits1, hbody2⟩ := I1.bind_returns _ _ _ hbody1
    obtain ⟨sib_raw, hraw, hbody3⟩ := I1.bind_returns _ _ _ hbody2
    obtain ⟨sibs1, hsibs1, hbody4⟩ := I1.bind_returns _ _ _ hbody3
    have hraw_eq : sib_raw = sib := raw_eq sib sib_raw hraw
    subst sib_raw
    have hcf : cf = .cont (iter2, pvmwv1, bits1, sibs1) := (Result.ok_injective hbody4).symm
    subst hcf; dsimp only at hloop
    have hpv_iter : pvmwv1 = pvmwv ∧ iter2 = { start := U32.wrapping_add k 1#u32, «end» := 24#u32 } ∧
        (k.val = 0 → bit = (if sel then 1#u32 else 0#u32) ∧ sib = other) ∧
        (1 ≤ k.val → k.val ≤ 20 → sib = pvmwv.siblings[k.val - 1]!) ∧
        (21 ≤ k.val → k.val < 24 → sib = a[k.val - 21]!) := by
      by_cases h0 : UScalar.cast .Usize k = 0#usize
      · rw [if_pos h0] at hbranch
        simp only [lift, bind_ok] at hbranch
        have hk0 : k.val = 0 := by have := congrArg UScalar.val h0; rw [hlvl_val] at this; exact this
        have hbr := Result.ok_injective hbranch
        have h1 := Prod.mk.inj hbr
        have h2 := Prod.mk.inj h1.2
        have h3 := Prod.mk.inj h2.2
        refine ⟨h1.1.symm, h2.1.symm, fun _ => ⟨by rw [← h3.1]; cases sel <;> rfl, h3.2.symm⟩,
          fun h1 _ => by omega, fun h21 _ => by omega⟩
      · rw [if_neg h0] at hbranch
        have hk0 : k.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [hlvl_val]; exact e))
        obtain ⟨⟨pvmwv2, i', a2'⟩, hinner, hbranch⟩ := I1.bind_returns _ _ _ hbranch
        have hbr := Result.ok_injective hbranch
        have h1 := Prod.mk.inj hbr
        have h2 := Prod.mk.inj h1.2
        have h3 := Prod.mk.inj h2.2
        by_cases hle20 : UScalar.cast .Usize k ≤ 20#usize
        · rw [if_pos hle20] at hinner
          have hk20 : k.val ≤ 20 := by
            have : (UScalar.cast .Usize k).val ≤ 20 := by simpa using hle20
            omega
          simp only [lift, bind_ok] at hinner
          obtain ⟨a3, ha3, hinner⟩ := I1.bind_returns _ _ _ hinner
          have hin := Result.ok_injective hinner
          have hi1 := Prod.mk.inj hin
          have hi2 := Prod.mk.inj hi1.2
          have hsub : (Usize.wrapping_sub (UScalar.cast .Usize k) 1#usize).val = k.val - 1 := by
            have := usize_sub_of_le (UScalar.cast .Usize k) 1#usize (by rw [hlvl_val]; change 1 ≤ k.val; omega)
            have h1' : (1#usize).val = 1 := rfl
            omega
          have ha3' : a3 = pvmwv.siblings[k.val - 1]! := by
            rw [← hsub]; exact I2.index_read pvmwv.siblings _ a3 ha3
          exact ⟨by rw [← h1.1, ← hi1.1], h2.1.symm, fun e => by omega,
            fun _ _ => by rw [← h3.2, ← hi2.2, ha3'], fun h21 _ => by omega⟩
        · rw [if_neg hle20] at hinner
          have hk21 : 21 ≤ k.val := by
            have : 20 < (UScalar.cast .Usize k).val := by simpa using hle20
            omega
          obtain ⟨i1', _, hinner⟩ := I1.bind_returns _ _ _ hinner
          obtain ⟨b1, _, hinner⟩ := I1.bind_returns _ _ _ hinner
          obtain ⟨i2', _, hinner⟩ := I1.bind_returns _ _ _ hinner
          obtain ⟨i3', hi3', hinner⟩ := I1.bind_returns _ _ _ hinner
          have hi3_eq : i3' = Usize.wrapping_sub (UScalar.cast .Usize k) 21#usize :=
            (Result.ok_injective hi3').symm
          subst hi3_eq
          obtain ⟨a3, ha3, hinner⟩ := I1.bind_returns _ _ _ hinner
          have hin := Result.ok_injective hinner
          have hi1 := Prod.mk.inj hin
          have hi2 := Prod.mk.inj hi1.2
          have hsub : (Usize.wrapping_sub (UScalar.cast .Usize k) 21#usize).val = k.val - 21 := by
            have := usize_sub_of_le (UScalar.cast .Usize k) 21#usize (by rw [hlvl_val]; change 21 ≤ k.val; omega)
            have h21 : (21#usize).val = 21 := rfl
            omega
          have ha3' : a3 = a[k.val - 21]! := by
            rw [← hsub]; exact I2.index_read a _ a3 ha3
          exact ⟨by rw [← h1.1, ← hi1.1], h2.1.symm, fun e => by omega,
            fun _ h20 => by omega, fun _ _ => by rw [← h3.2, ← hi2.2, ha3']⟩
    rcases hpv_iter with ⟨hpv1, hiter2, hcase0, hcase20, hcase21⟩
    subst pvmwv1; rw [hiter2] at hloop
    have ub := I2.upd_val25 _ _ _ _ hbits1
    have us := I2.upd_val25 _ _ _ _ hsibs1
    exact records_loop_facts a a1 sel pvmwv other (U32.wrapping_add k 1#u32) (by rw [hk_inc]; omega)
      bits1 bits' sibs1 sibs'
      (fun _ => by
        by_cases hk0 : k.val = 0
        · rw [ub 0, us 0, hlvl_val, if_pos hk0.symm, if_pos hk0.symm]
          exact hcase0 hk0
        · rw [ub 0, us 0, hlvl_val, if_neg (Ne.symm hk0), if_neg (Ne.symm hk0)]
          exact hinv0 (by omega))
      (fun j hj => by
        rw [us j, hlvl_val]
        by_cases hjk : j = k.val
        · rw [if_pos hjk]; subst hjk
          exact ⟨fun e => (hcase0 e).2, hcase20, hcase21⟩
        · rw [if_neg hjk]; exact hinv_sib j (by rw [hk_inc] at hj; omega))
      hloop
  · have hk24' : k.val = 24 := by
      have hge : 24 ≤ k.val := by simpa using hlt
      omega
    have hnext : core.iter.range.IteratorRange.next core.iter.range.StepU32
        { start := k, «end» := 24#u32 } = ok (none, { start := k, «end» := 24#u32 }) := by
      simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
        core.iter.range.UScalarStep, core.cmp.impls.PartialOrdU32.lt, show ¬ k.val < 24 by omega]
    rw [hnext, bind_ok] at hbody
    change ok (ControlFlow.done (bits, sibs)) = ok cf at hbody
    have hcf : cf = .done (bits, sibs) := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at hloop
    cases Result.ok_injective hloop
    have ⟨hb0, hs0⟩ := hinv0 (by omega)
    exact ⟨hb0, hs0, fun j hj => hinv_sib j (by omega)⟩
termination_by 24 - k.val
decreasing_by simp only [hk_inc]; omega

theorem records_facts
    (input : PoolV1PairForestInputNoteWitnessV1) (out : U32)
    (rec : Option aspis_statement.pool_v1.payment_relation.PoolV1OutputNoteWitnessV1)
    (chg : aspis_statement.pool_v1.payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : PoolV1PairLiveSnapshotV1) (asset : aspis_core.field.M31)
    (w : RW) (p : RP)
    (h : pair_forest_copy_builder.records input out rec chg snapshot asset = ok (w, p)) :
    w.input_value = input.pair.value ∧
    w.output_value = out ∧
    w.change_value = chg.value ∧
    w.sk = input.pair.nullifier_key ∧
    w.salt = input.pair.salt ∧
    w.change_owner = chg.owner_key ∧
    w.change_salt = chg.salt ∧
    (∀ r, rec = some r → w.recipient_owner = r.owner_key ∧ w.recipient_salt = r.salt) ∧
    p.transfer = rec.isSome ∧
    p.asset = asset ∧
    p.next_pair_index = snapshot.next_pair_index ∧
    w.bits[0]! = (if input.pair.selected_second then 1#u32 else 0#u32) ∧
    w.sibs[0]! = (if input.pair.selected_second then input.pair.pair_leaf.first_commitment
      else input.pair.pair_leaf.second_commitment) ∧
    ∀ j < 24,
      (j = 0 → w.sibs[j]! = if input.pair.selected_second then input.pair.pair_leaf.first_commitment
        else input.pair.pair_leaf.second_commitment) ∧
      (1 ≤ j → j ≤ 20 → w.sibs[j]! = input.pair.membership.siblings[j - 1]!) ∧
      (21 ≤ j → j < 24 → w.sibs[j]! = input.super_root_siblings[j - 21]!) := by
  unfold pair_forest_copy_builder.records at h
  obtain ⟨other, hother, h⟩ := I1.bind_returns _ _ _ h
  have hother_eq : other = if input.pair.selected_second then input.pair.pair_leaf.first_commitment
      else input.pair.pair_leaf.second_commitment := by
    cases hsel : input.pair.selected_second
    · rw [hsel, if_neg (by decide)] at hother
      exact (Result.ok_injective hother).symm
    · rw [hsel, if_pos rfl] at hother
      exact (Result.ok_injective hother).symm
  subst hother_eq
  obtain ⟨⟨bits1, sibs1⟩, hloop, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨empty, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a2, ha2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a3, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a4, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o, ho, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a5, ha5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o1, ho1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a6, ha6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a7, ha7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a8, ha8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a9, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a10, _, h⟩ := I1.bind_returns _ _ _ h
  have hp := Result.ok_injective h
  cases hp
  have ⟨hb0, hs0, hsibs⟩ := records_loop_facts input.super_root_siblings input.super_root_directions
    input.pair.selected_second input.pair.membership _ 0#u32 (by decide) _ bits1 _ sibs1
    (fun h0 => by simp at h0) (fun j hj => by simp at hj) hloop
  refine ⟨rfl, rfl, rfl, raw_eq _ _ ha1, raw_eq _ _ ha2, raw_eq _ _ ha7, raw_eq _ _ ha8,
    ?_, rfl, rfl, rfl, hb0, hs0, hsibs⟩
  intro r hrec
  subst hrec
  simp only [core.option.Option.map,
    pair_forest_copy_builder.records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
    pair_forest_copy_builder.records.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once,
    pair_forest_copy_builder.records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328,
    pair_forest_copy_builder.records.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PoolV1OutputNoteWitnessV1ArrayU328.call_once] at ho ho1
  obtain ⟨r1, hr1, ho⟩ := I1.bind_returns _ _ _ ho
  obtain ⟨r2, hr2, ho1⟩ := I1.bind_returns _ _ _ ho1
  have ho' : o = some r1 := (Result.ok_injective ho).symm
  have ho1' : o1 = some r2 := (Result.ok_injective ho1).symm
  subst ho' ho1'
  simp only [lift, core.option.Option.unwrap_or] at ha5 ha6
  have ha5' : a5 = r1 := (Result.ok_injective ha5).symm
  have ha6' : a6 = r2 := (Result.ok_injective ha6).symm
  subst ha5' ha6'
  exact ⟨raw_eq _ _ hr1, raw_eq _ _ hr2⟩

/-! ### `PoolV1PairLeafWitnessV1.validate` & `require_selected_spendable` -/

def absPairLeaf (leaf : PoolV1PairLeafWitnessV1) : AspisPool.V7PairLeafOccupancy.PairLeaf M31Exact :=
  { firstCommitment := absDigestPA leaf.first_commitment
    secondOccupied := absM31PA leaf.second_occupied
    secondCommitment := absDigestPA leaf.second_commitment
    secondOccupancyInverse := absM31PA leaf.second_occupancy_inverse }

private theorem absM31PA_sub (a b z : U32) (ha : a.val < 2147483647) (hb : b.val < 2147483647)
    (h : aspis_core.field.M31.sub a b = ok z) :
    absM31PA z = absM31PA a - absM31PA b := by
  have hz := I2.m31_sub_val27 a b z ha hb h
  unfold absM31PA
  rw [hz, ZMod.natCast_mod]
  have hp : ((2147483647 : Nat) : M31Exact) = 0 := ZMod.natCast_self 2147483647
  have hle : b.val ≤ a.val + 2147483647 := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, hp, add_zero]

private theorem absM31PA_mul (a b z : U32) (ha : a.val < 2147483647) (hb : b.val < 2147483647)
    (h : aspis_core.field.M31.mul a b = ok z) :
    absM31PA z = absM31PA a * absM31PA b := by
  have hz := I2.m31_mul_val27 a b z ha hb h
  unfold absM31PA
  rw [hz, ZMod.natCast_mod, Nat.cast_mul]

private theorem m31_sub_lt (a b z : U32) (ha : a.val < 2147483647) (hb : b.val < 2147483647)
    (h : aspis_core.field.M31.sub a b = ok z) : z.val < 2147483647 := by
  rw [I2.m31_sub_val27 a b z ha hb h]; exact Nat.mod_lt _ (by decide)

theorem pair_leaf_validate_facts (leaf : PoolV1PairLeafWitnessV1)
    (h : PoolV1PairLeafWitnessV1.validate leaf = ok (.Ok ())) :
    (absPairLeaf leaf).Valid := by
  unfold PoolV1PairLeafWitnessV1.validate at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b; · cases Result.ok_injective h
  obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
  cases b1; · cases Result.ok_injective h
  have hc2 : ∀ k < 8, (leaf.second_commitment[k]!).val < 2147483647 :=
    I2.canon_loop27 platformWord_holds leaf.second_commitment 0#usize (by simp) (by simp) true
      (by unfold pair_tree_profile.digest_is_canonical at hb1; exact hb1) rfl
  change (if leaf.second_occupied >= aspis_core.field.P then _ else _) = _ at h
  by_cases hocc_lt : leaf.second_occupied >= aspis_core.field.P
  · rw [if_pos hocc_lt] at h; cases Result.ok_injective h
  rw [if_neg hocc_lt] at h
  have hocc : leaf.second_occupied.val < 2147483647 := by
    have : ¬ (aspis_core.field.P.val ≤ leaf.second_occupied.val) := hocc_lt
    rw [aspis_core.field.P] at this
    change ¬ (2147483647 ≤ leaf.second_occupied.val) at this
    omega
  change (if leaf.second_occupancy_inverse >= aspis_core.field.P then _ else _) = _ at h
  by_cases hinv_lt : leaf.second_occupancy_inverse >= aspis_core.field.P
  · rw [if_pos hinv_lt] at h; cases Result.ok_injective h
  rw [if_neg hinv_lt] at h
  have hinv : leaf.second_occupancy_inverse.val < 2147483647 := by
    have : ¬ (aspis_core.field.P.val ≤ leaf.second_occupancy_inverse.val) := hinv_lt
    rw [aspis_core.field.P] at this
    change ¬ (2147483647 ≤ leaf.second_occupancy_inverse.val) at this
    omega
  have h1lt : aspis_core.field.M31.ONE.val < 2147483647 := by
    rw [aspis_core.field.M31.ONE]; decide
  have h1abs : absM31PA aspis_core.field.M31.ONE = 1 := by
    rw [aspis_core.field.M31.ONE]; rfl
  obtain ⟨omo, homo, h⟩ := I1.bind_returns _ _ _ h
  have homo_lt := m31_sub_lt _ _ omo h1lt hocc homo
  have homo_abs : absM31PA omo = 1 - absM31PA leaf.second_occupied := by
    rw [← h1abs]; exact absM31PA_sub _ _ omo h1lt hocc homo
  obtain ⟨m, hm, h⟩ := I1.bind_returns _ _ _ h
  have hm_lt := m31_sub_lt _ _ m hocc h1lt hm
  have hm_abs : absM31PA m = absM31PA leaf.second_occupied - 1 := by
    rw [← h1abs]; exact absM31PA_sub _ _ m hocc h1lt hm
  obtain ⟨m1, hm1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2, hb2, h⟩ := I1.bind_returns _ _ _ h
  cases b2; swap; · cases Result.ok_injective h
  have h0abs : absM31PA aspis_core.field.M31.ZERO = 0 := by
    rw [aspis_core.field.M31.ZERO]; rfl
  have hm1z := m31_ne_false_eq _ _ hb2
  have hbool : absM31PA leaf.second_occupied * (absM31PA leaf.second_occupied - 1) = 0 := by
    rw [← hm_abs, ← absM31PA_mul _ _ m1 hocc hm_lt hm1, hm1z, h0abs]
  obtain ⟨m2, hm2, h⟩ := I1.bind_returns _ _ _ h
  have hm2_eq : m2 = leaf.second_commitment[7]! := by
    unfold PoolV1PairLeafWitnessV1.second_sentinel at hm2
    simpa [POOL_V1_PAIR_SECOND_SENTINEL_LANE] using I2.index_read leaf.second_commitment _ m2 hm2
  subst hm2_eq
  obtain ⟨m3, hm3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3, hb3, h⟩ := I1.bind_returns _ _ _ h
  cases b3; swap; · cases Result.ok_injective h
  have hm3e := m31_ne_false_eq _ _ hb3
  have hsent : absM31PA (leaf.second_commitment[7]!) * absM31PA leaf.second_occupancy_inverse =
      absM31PA leaf.second_occupied := by
    rw [← absM31PA_mul _ _ m3 (hc2 7 (by omega)) hinv hm3, hm3e]
  obtain ⟨m4, hm4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4, hb4, h⟩ := I1.bind_returns _ _ _ h
  cases b4; swap; · cases Result.ok_injective h
  have hm4z := m31_ne_false_eq _ _ hb4
  have heinv : (1 - absM31PA leaf.second_occupied) * absM31PA leaf.second_occupancy_inverse = 0 := by
    rw [← homo_abs, ← absM31PA_mul _ _ m4 homo_lt hinv hm4, hm4z, h0abs]
  -- Extract all 8 limb checks
  obtain ⟨c0, hc0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨p0, hp0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨e0, he0, h⟩ := I1.bind_returns _ _ _ h; cases e0; swap; · cases Result.ok_injective h
  obtain ⟨c1, hc1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨p1, hp1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨e1, he1, h⟩ := I1.bind_returns _ _ _ h; cases e1; swap; · cases Result.ok_injective h
  obtain ⟨c2, hc2', h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨p2, hp2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨e2, he2, h⟩ := I1.bind_returns _ _ _ h; cases e2; swap; · cases Result.ok_injective h
  obtain ⟨c3, hc3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨p3, hp3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨e3, he3, h⟩ := I1.bind_returns _ _ _ h; cases e3; swap; · cases Result.ok_injective h
  obtain ⟨c4, hc4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨p4, hp4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨e4, he4, h⟩ := I1.bind_returns _ _ _ h; cases e4; swap; · cases Result.ok_injective h
  obtain ⟨c5, hc5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨p5, hp5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨e5, he5, h⟩ := I1.bind_returns _ _ _ h; cases e5; swap; · cases Result.ok_injective h
  obtain ⟨c6, hc6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨p6, hp6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨e6, he6, h⟩ := I1.bind_returns _ _ _ h; cases e6; swap; · cases Result.ok_injective h
  obtain ⟨c7, hc7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨p7, hp7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨e7, he7, h⟩ := I1.bind_returns _ _ _ h; cases e7; swap; · cases Result.ok_injective h
  refine ⟨hbool, hsent, heinv, fun lane => ?_⟩
  unfold absPairLeaf; dsimp only
  rcases lane with ⟨i, hi⟩
  interval_cases i
  · rw [← homo_abs, show absDigestPA leaf.second_commitment ⟨0, _⟩ = absM31PA c0 by
      simpa [absDigestPA] using congrArg absM31PA (I2.index_read _ _ c0 hc0).symm,
      ← absM31PA_mul _ _ p0 homo_lt (by rw [I2.index_read _ _ c0 hc0]; exact hc2 0 (by omega)) hp0,
      m31_ne_false_eq _ _ he0, h0abs]
  · rw [← homo_abs, show absDigestPA leaf.second_commitment ⟨1, _⟩ = absM31PA c1 by
      simpa [absDigestPA] using congrArg absM31PA (I2.index_read _ _ c1 hc1).symm,
      ← absM31PA_mul _ _ p1 homo_lt (by rw [I2.index_read _ _ c1 hc1]; exact hc2 1 (by omega)) hp1,
      m31_ne_false_eq _ _ he1, h0abs]
  · rw [← homo_abs, show absDigestPA leaf.second_commitment ⟨2, _⟩ = absM31PA c2 by
      simpa [absDigestPA] using congrArg absM31PA (I2.index_read _ _ c2 hc2').symm,
      ← absM31PA_mul _ _ p2 homo_lt (by rw [I2.index_read _ _ c2 hc2']; exact hc2 2 (by omega)) hp2,
      m31_ne_false_eq _ _ he2, h0abs]
  · rw [← homo_abs, show absDigestPA leaf.second_commitment ⟨3, _⟩ = absM31PA c3 by
      simpa [absDigestPA] using congrArg absM31PA (I2.index_read _ _ c3 hc3).symm,
      ← absM31PA_mul _ _ p3 homo_lt (by rw [I2.index_read _ _ c3 hc3]; exact hc2 3 (by omega)) hp3,
      m31_ne_false_eq _ _ he3, h0abs]
  · rw [← homo_abs, show absDigestPA leaf.second_commitment ⟨4, _⟩ = absM31PA c4 by
      simpa [absDigestPA] using congrArg absM31PA (I2.index_read _ _ c4 hc4).symm,
      ← absM31PA_mul _ _ p4 homo_lt (by rw [I2.index_read _ _ c4 hc4]; exact hc2 4 (by omega)) hp4,
      m31_ne_false_eq _ _ he4, h0abs]
  · rw [← homo_abs, show absDigestPA leaf.second_commitment ⟨5, _⟩ = absM31PA c5 by
      simpa [absDigestPA] using congrArg absM31PA (I2.index_read _ _ c5 hc5).symm,
      ← absM31PA_mul _ _ p5 homo_lt (by rw [I2.index_read _ _ c5 hc5]; exact hc2 5 (by omega)) hp5,
      m31_ne_false_eq _ _ he5, h0abs]
  · rw [← homo_abs, show absDigestPA leaf.second_commitment ⟨6, _⟩ = absM31PA c6 by
      simpa [absDigestPA] using congrArg absM31PA (I2.index_read _ _ c6 hc6).symm,
      ← absM31PA_mul _ _ p6 homo_lt (by rw [I2.index_read _ _ c6 hc6]; exact hc2 6 (by omega)) hp6,
      m31_ne_false_eq _ _ he6, h0abs]
  · rw [← homo_abs, show absDigestPA leaf.second_commitment ⟨7, _⟩ = absM31PA c7 by
      simpa [absDigestPA] using congrArg absM31PA (I2.index_read _ _ c7 hc7).symm,
      ← absM31PA_mul _ _ p7 homo_lt (by rw [I2.index_read _ _ c7 hc7]; exact hc2 7 (by omega)) hp7,
      m31_ne_false_eq _ _ he7, h0abs]

theorem require_selected_spendable_facts (leaf : PoolV1PairLeafWitnessV1) (sel : Bool)
    (h : PoolV1PairLeafWitnessV1.require_selected_spendable leaf sel = ok (.Ok ())) :
    (absPairLeaf leaf).Valid ∧ (absPairLeaf leaf).SelectedSlotIsSpendable sel := by
  unfold PoolV1PairLeafWitnessV1.require_selected_spendable at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with ⟨⟩ | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; subst hcf
  refine ⟨pair_leaf_validate_facts leaf hr, ?_⟩
  unfold AspisPool.V7PairLeafOccupancy.PairLeaf.SelectedSlotIsSpendable
    AspisPool.V7PairLeafOccupancy.PairLeaf.selectedOccupied absPairLeaf
  cases sel
  · rfl
  · rw [if_pos rfl] at h
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
    cases b; swap; · cases Result.ok_injective h
    rw [m31_ne_false_eq _ _ hb]; simp [absM31PA, aspis_core.field.M31.ONE]

/-! ### `forest_witness_canonical` extraction -/

private theorem forest_digest_canonical_loop_facts (d : Array aspis_core.field.M31 8#usize)
    (i : Usize) (hi : i.val ≤ 8) (valid : Bool)
    (h : forest_digest_canonical_loop d valid i = ok true) :
    valid = true ∧ ∀ k, i.val ≤ k → k < 8 → (d[k]!).val < I2.pM25 := by
  unfold forest_digest_canonical_loop at h
  rw [loop.eq_1] at h; dsimp only at h
  obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
  unfold forest_digest_canonical_loop.body at hbody
  have hlen : (Slice.len (Array.to_slice d)).val = 8 := by
    simp [Slice.len, Array.to_slice, d.property]
  rw [lift, bind_ok] at hbody
  by_cases hlt : i < Slice.len (Array.to_slice d)
  · rw [if_pos hlt] at hbody
    have hi8 : i.val < 8 := by
      have h1 : i.val < (Slice.len (Array.to_slice d)).val := by simpa using hlt
      omega
    have hinc : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      I2.usize_succ30 platformWord_holds i (by omega)
    obtain ⟨v1, hv1, hbody⟩ := I1.bind_returns _ _ _ hbody
    rw [lift, bind_ok] at hbody
    have hcf : cf = .cont (v1, Usize.wrapping_add i 1#usize) := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    have ⟨hv1t, hrest⟩ := forest_digest_canonical_loop_facts d (Usize.wrapping_add i 1#usize)
      (by rw [hinc]; omega) v1 h
    subst hv1t
    cases valid
    · simp at hv1
    · rw [if_pos rfl] at hv1
      obtain ⟨m, hm, hv1⟩ := I1.bind_returns _ _ _ hv1
      have hmt : decide (m < aspis_core.field.P) = true := Result.ok_injective hv1
      have hm_eq : m = d[i.val]! := I2.index_read d i m hm
      subst hm_eq
      have hltp : (d[i.val]!).val < I2.pM25 := by
        have hltm : d[i.val]! < aspis_core.field.P := of_decide_eq_true hmt
        rw [aspis_core.field.P] at hltm
        exact hltm
      refine ⟨rfl, fun k hk1 hk2 => ?_⟩
      by_cases hki : k = i.val
      · subst hki; exact hltp
      · exact hrest k (by rw [hinc]; omega) hk2
  · rw [if_neg hlt] at hbody
    have hi8 : i.val = 8 := by
      have h1 : (Slice.len (Array.to_slice d)).val ≤ i.val := by simpa using hlt
      omega
    have hcf : cf = .done valid := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    exact ⟨Result.ok_injective h, fun k hk1 hk2 => by omega⟩
termination_by 8 - i.val
decreasing_by simp only [hinc]; omega

private theorem forest_digest_canonical_true (d : Array aspis_core.field.M31 8#usize)
    (h : forest_digest_canonical d = ok true) :
    ∀ k < 8, (d[k]!).val < I2.pM25 :=
  fun k hk => (forest_digest_canonical_loop_facts d 0#usize (by decide) true h).2 k (Nat.zero_le _) hk

private theorem forest_loop0_facts (m : aspis_statement.pool_v1.payment_relation.PoolV1MembershipWitnessV1)
    (i : Usize) (hi : i.val ≤ 20) (valid : Bool)
    (h : forest_witness_canonical_loop0 m valid i = ok true) :
    valid = true ∧ ∀ j, i.val ≤ j → j < 20 → ∀ k < 8, ((m.siblings[j]!)[k]!).val < I2.pM25 := by
  unfold forest_witness_canonical_loop0 at h
  rw [loop.eq_1] at h; dsimp only at h
  obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
  unfold forest_witness_canonical_loop0.body at hbody
  have hlen : (Slice.len (Array.to_slice m.siblings)).val = 20 := by
    simp [Slice.len, Array.to_slice, m.siblings.property]
  rw [lift, bind_ok] at hbody
  by_cases hlt : i < Slice.len (Array.to_slice m.siblings)
  · rw [if_pos hlt] at hbody
    have hi20 : i.val < 20 := by
      have h1 : i.val < (Slice.len (Array.to_slice m.siblings)).val := by simpa using hlt
      omega
    have hinc : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      I2.usize_succ30 platformWord_holds i (by omega)
    obtain ⟨v1, hv1, hbody⟩ := I1.bind_returns _ _ _ hbody
    rw [lift, bind_ok] at hbody
    have hcf : cf = .cont (v1, Usize.wrapping_add i 1#usize) := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    have ⟨hv1t, hrest⟩ := forest_loop0_facts m (Usize.wrapping_add i 1#usize) (by rw [hinc]; omega) v1 h
    subst hv1t
    cases valid
    · simp at hv1
    · rw [if_pos rfl] at hv1
      obtain ⟨d, hd, hv1⟩ := I1.bind_returns _ _ _ hv1
      have hd' : d = m.siblings[i.val]! := I2.index_read m.siblings i d hd
      subst hd'
      have hcan := forest_digest_canonical_true _ hv1
      refine ⟨rfl, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i.val
      · subst hji; exact hcan
      · exact hrest j (by rw [hinc]; omega) hj2
  · rw [if_neg hlt] at hbody
    have hi20 : i.val = 20 := by
      have h1 : (Slice.len (Array.to_slice m.siblings)).val ≤ i.val := by simpa using hlt
      omega
    have hcf : cf = .done valid := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    exact ⟨Result.ok_injective h, fun j hj1 hj2 => by omega⟩
termination_by 20 - i.val
decreasing_by simp only [hinc]; omega

private theorem forest_loop1_facts (a : Array (Array aspis_core.field.M31 8#usize) 3#usize)
    (i : Usize) (hi : i.val ≤ 3) (valid : Bool)
    (h : forest_witness_canonical_loop1 a valid i = ok true) :
    valid = true ∧ ∀ j, i.val ≤ j → j < 3 → ∀ k < 8, ((a[j]!)[k]!).val < I2.pM25 := by
  unfold forest_witness_canonical_loop1 at h
  rw [loop.eq_1] at h; dsimp only at h
  obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
  unfold forest_witness_canonical_loop1.body at hbody
  have hlen : (Slice.len (Array.to_slice a)).val = 3 := by
    simp [Slice.len, Array.to_slice, a.property]
  rw [lift, bind_ok] at hbody
  by_cases hlt : i < Slice.len (Array.to_slice a)
  · rw [if_pos hlt] at hbody
    have hi3 : i.val < 3 := by
      have h1 : i.val < (Slice.len (Array.to_slice a)).val := by simpa using hlt
      omega
    have hinc : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      I2.usize_succ30 platformWord_holds i (by omega)
    obtain ⟨v1, hv1, hbody⟩ := I1.bind_returns _ _ _ hbody
    rw [lift, bind_ok] at hbody
    have hcf : cf = .cont (v1, Usize.wrapping_add i 1#usize) := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    have ⟨hv1t, hrest⟩ := forest_loop1_facts a (Usize.wrapping_add i 1#usize) (by rw [hinc]; omega) v1 h
    subst hv1t
    cases valid
    · simp at hv1
    · rw [if_pos rfl] at hv1
      obtain ⟨d, hd, hv1⟩ := I1.bind_returns _ _ _ hv1
      have hd' : d = a[i.val]! := I2.index_read a i d hd
      subst hd'
      have hcan := forest_digest_canonical_true _ hv1
      refine ⟨rfl, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i.val
      · subst hji; exact hcan
      · exact hrest j (by rw [hinc]; omega) hj2
  · rw [if_neg hlt] at hbody
    have hi3 : i.val = 3 := by
      have h1 : (Slice.len (Array.to_slice a)).val ≤ i.val := by simpa using hlt
      omega
    have hcf : cf = .done valid := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    exact ⟨Result.ok_injective h, fun j hj1 hj2 => by omega⟩
termination_by 3 - i.val
decreasing_by simp only [hinc]; omega

private theorem forest_loop2_facts (snapshot : PoolV1PairLiveSnapshotV1)
    (i : Usize) (hi : i.val ≤ 20) (valid : Bool)
    (h : forest_witness_canonical_loop2 snapshot valid i = ok true) :
    valid = true ∧ ∀ j, i.val ≤ j → j < 20 → ∀ k < 8, ((snapshot.frontier[j]!)[k]!).val < I2.pM25 := by
  unfold forest_witness_canonical_loop2 at h
  rw [loop.eq_1] at h; dsimp only at h
  obtain ⟨cf, hbody, h⟩ := I1.bind_returns _ _ _ h
  unfold forest_witness_canonical_loop2.body at hbody
  have hlen : (Slice.len (Array.to_slice snapshot.frontier)).val = 20 := by
    simp [Slice.len, Array.to_slice, snapshot.frontier.property]
  rw [lift, bind_ok] at hbody
  by_cases hlt : i < Slice.len (Array.to_slice snapshot.frontier)
  · rw [if_pos hlt] at hbody
    have hi20 : i.val < 20 := by
      have h1 : i.val < (Slice.len (Array.to_slice snapshot.frontier)).val := by simpa using hlt
      omega
    have hinc : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      I2.usize_succ30 platformWord_holds i (by omega)
    obtain ⟨v1, hv1, hbody⟩ := I1.bind_returns _ _ _ hbody
    rw [lift, bind_ok] at hbody
    have hcf : cf = .cont (v1, Usize.wrapping_add i 1#usize) := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    have ⟨hv1t, hrest⟩ := forest_loop2_facts snapshot (Usize.wrapping_add i 1#usize) (by rw [hinc]; omega) v1 h
    subst hv1t
    cases valid
    · simp at hv1
    · rw [if_pos rfl] at hv1
      obtain ⟨d, hd, hv1⟩ := I1.bind_returns _ _ _ hv1
      have hd' : d = snapshot.frontier[i.val]! := I2.index_read snapshot.frontier i d hd
      subst hd'
      have hcan := forest_digest_canonical_true _ hv1
      refine ⟨rfl, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i.val
      · subst hji; exact hcan
      · exact hrest j (by rw [hinc]; omega) hj2
  · rw [if_neg hlt] at hbody
    have hi20 : i.val = 20 := by
      have h1 : (Slice.len (Array.to_slice snapshot.frontier)).val ≤ i.val := by simpa using hlt
      omega
    have hcf : cf = .done valid := (Result.ok_injective hbody).symm
    subst hcf; dsimp only at h
    exact ⟨Result.ok_injective h, fun j hj1 hj2 => by omega⟩
termination_by 20 - i.val
decreasing_by simp only [hinc]; omega

theorem forest_witness_canonical_facts
    (input : PoolV1PairForestInputNoteWitnessV1)
    (rec : Option aspis_statement.pool_v1.payment_relation.PoolV1OutputNoteWitnessV1)
    (chg : aspis_statement.pool_v1.payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : PoolV1PairLiveSnapshotV1) (asset : aspis_core.field.M31)
    (h : forest_witness_canonical input rec chg snapshot asset = ok (.Ok ())) :
    (∀ k < 8, (input.pair.pair_leaf.first_commitment[k]!).val < I2.pM25) ∧
    (∀ k < 8, (input.pair.pair_leaf.second_commitment[k]!).val < I2.pM25) ∧
    (∀ j < 20, ∀ k < 8, ((input.pair.membership.siblings[j]!)[k]!).val < I2.pM25) ∧
    (∀ j < 3, ∀ k < 8, ((input.super_root_siblings[j]!)[k]!).val < I2.pM25) ∧
    (∀ i : Fin 20, ∀ x ∈ (snapshot.frontier[i.val]!).val, CanonM31 x) := by
  unfold forest_witness_canonical at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨snap1, v0⟩, hv0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v1, hv1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v2, hv2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v3, hv3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨v4, hv4, h⟩ := I1.bind_returns _ _ _ h
  cases v4; · cases Result.ok_injective h
  have hsnap1 : snap1 = snapshot := by
    cases b
    · exact (Prod.mk.inj (Result.ok_injective hv0)).1.symm
    · rw [if_pos rfl] at hv0
      obtain ⟨b1, _, hv0⟩ := I1.bind_returns _ _ _ hv0
      cases b1; · exact (Prod.mk.inj (Result.ok_injective hv0)).1.symm
      obtain ⟨b2, _, hv0⟩ := I1.bind_returns _ _ _ hv0
      cases b2; · exact (Prod.mk.inj (Result.ok_injective hv0)).1.symm
      obtain ⟨b3, _, hv0⟩ := I1.bind_returns _ _ _ hv0
      cases b3; · exact (Prod.mk.inj (Result.ok_injective hv0)).1.symm
      change (if input.pair.pair_leaf.second_occupied < aspis_core.field.P then _ else _) = _ at hv0
      split at hv0; swap; · exact (Prod.mk.inj (Result.ok_injective hv0)).1.symm
      change (if input.pair.pair_leaf.second_occupancy_inverse < aspis_core.field.P then _ else _) = _ at hv0
      split at hv0; swap; · exact (Prod.mk.inj (Result.ok_injective hv0)).1.symm
      obtain ⟨b4, _, hv0⟩ := I1.bind_returns _ _ _ hv0
      cases b4; · exact (Prod.mk.inj (Result.ok_injective hv0)).1.symm
      obtain ⟨b5, _, hv0⟩ := I1.bind_returns _ _ _ hv0
      cases b5; · exact (Prod.mk.inj (Result.ok_injective hv0)).1.symm
      obtain ⟨b6, _, hv0⟩ := I1.bind_returns _ _ _ hv0
      obtain ⟨b7, _, hv0⟩ := I1.bind_returns _ _ _ hv0
      exact (Prod.mk.inj (Result.ok_injective hv0)).1.symm
  subst snap1
  have ⟨hv3t, hfr⟩ := forest_loop2_facts snapshot 0#usize (by decide) v3 hv4
  subst hv3t
  have ⟨hv2t, hsr⟩ := forest_loop1_facts input.super_root_siblings 0#usize (by decide) v2 hv3
  subst hv2t
  have ⟨hv1t, hmb⟩ := forest_loop0_facts input.pair.membership 0#usize (by decide) v1 hv2
  subst hv1t
  have hv0t : v0 = true := by
    cases rec with
    | none => exact Result.ok_injective hv1
    | some note =>
      cases v0
      · simp at hv1
      · rfl
  subst hv0t
  cases b
  · cases (Prod.mk.inj (Result.ok_injective hv0)).2
  rw [if_pos rfl] at hv0
  obtain ⟨b1, _, hv0⟩ := I1.bind_returns _ _ _ hv0
  cases b1; · cases (Prod.mk.inj (Result.ok_injective hv0)).2
  obtain ⟨b2, hb2, hv0⟩ := I1.bind_returns _ _ _ hv0
  cases b2; · cases (Prod.mk.inj (Result.ok_injective hv0)).2
  obtain ⟨b3, hb3, hv0⟩ := I1.bind_returns _ _ _ hv0
  cases b3; · cases (Prod.mk.inj (Result.ok_injective hv0)).2
  refine ⟨forest_digest_canonical_true _ hb2, forest_digest_canonical_true _ hb3,
    fun j hj => hmb j (Nat.zero_le _) hj, fun j hj => hsr j (Nat.zero_le _) hj, ?_⟩
  intro i x hx
  let d := snapshot.frontier[i.val]!
  have hx' : x ∈ d.val := hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx'
  have h8 : d.val.length = 8 := by simpa using d.property
  have hdk := hfr i.val (Nat.zero_le _) i.isLt k (by omega)
  have hdk' : (d[k]!).val < 2147483647 := hdk
  simpa [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, CanonM31, AspisV8R15.ExactTowerBase.P] using hdk'

#print axioms note_digest_r_input_abs
#print axioms tree_cur_r_abs
#print axioms records_facts
#print axioms require_selected_spendable_facts
#print axioms forest_witness_canonical_facts

end AspisRefine.G37
