import R2LInhab3CertCheck
import R2LInhab2Final

/-! cl-inhab3: `TransferChangeSentinelNonzero` from the round-by-round certificate.

The writer-side change commitment `change_dr w p = note_digest_r w p 32` runs THREE sponge
permutations (the note has 18 words: owner 8, then value, asset, salt[0..5], then salt[6..7]).
Each permutation is linked to the pure lane model by the existing `perm_rounds_model29`,
`permModel_eq_iter29`, `lane_perm29`, and its value is read off the certificate
`R2LInhab3CertCheck.perm{0,1,2}` (one kernel decision per round).  Limb 7 of the digest of the
exhibited change note (owner 0^8, value 1, asset 0, salt 0^8) is `cLimb7 = 107078615 ≠ 0`. -/

noncomputable section
namespace PTOP.R2L.Inhab3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace pair_forest_copy_builder
open PTOP.R2L.Inhab PTOP.R2L.Inhab2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.deprecated false

theorem zeroDigest_get (j : Nat) (hj : j < 8) : (zeroDigest[j]!).val = 0 := by
  unfold zeroDigest
  rw [array_repeat_get 8#usize aspis_core.field.M31.ZERO j hj]
  unfold aspis_core.field.M31.ZERO; rfl

/-- Absorbing a chunk whose lanes are all zero, at any length, gives the zero block. -/
theorem sponge_absorb_zero (platform : I1.PlatformWord64) (chunk : Array U32 8#usize)
    (len : Usize) (hz : ∀ j < 8, (chunk[j]!).val = 0) :
    ∃ ab : Array U32 16#usize, aspis_r0_block_writer_copies.sponge_absorb chunk len = ok ab ∧
      ∀ j < 16, (ab[j]!).val = 0 := by
  have h8 : (8#usize).val = 8 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_block_writer_copies.sponge_absorb aspis_r0_block_writer_copies.sponge_absorb_loop
  exact I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_block_writer_copies.sponge_absorb_loop.body chunk len st.1 st.2)
    (fun st => 8 - st.2.val)
    (fun st => st.2.val ≤ 8 ∧ ∀ j < 16, (st.1[j]!).val = 0)
    (fun ab => ∀ j < 16, (ab[j]!).val = 0)
    (Array.repeat 16#usize 0#u32, 0#usize)
    ⟨by change 0 ≤ 8; omega, fun j hj => by rw [array_repeat_get 16#usize 0#u32 j hj]; rfl⟩ (by
      rintro ⟨ab, lane⟩ ⟨hle, hz16⟩
      dsimp only at hle hz16
      unfold aspis_r0_block_writer_copies.sponge_absorb_loop.body
      by_cases hlt : lane.val < 8
      · have hl8 : lane < 8#usize := (UScalar.lt_equiv _ _).mpr (by rw [h8]; exact hlt)
        have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
          usize_add_one2 platform lane (by omega)
        rw [if_pos hl8]
        by_cases hlen : lane < len
        · have hidx := I2.idx_ok29 chunk lane (by rw [h8]; exact hlt)
          obtain ⟨ab1, hupd⟩ := I2.upd_ex29 ab lane (chunk[lane.val]!) (by rw [h16]; omega)
          refine ⟨.cont (ab1, Std.Usize.wrapping_add lane 1#usize), ?_,
            ⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
          · rw [if_pos hlen, hidx, bind_ok, hupd, bind_ok]
            simp only [lift, bind_ok]
          · intro j hj
            dsimp only
            rw [array_upd_get_eq ab ab1 lane _ (by rw [h16]; omega) hupd j hj]
            by_cases hjl : j = lane.val
            · rw [if_pos hjl]; exact hz lane.val hlt
            · rw [if_neg hjl]; exact hz16 j hj
        · refine ⟨.cont (ab, Std.Usize.wrapping_add lane 1#usize), ?_,
            ⟨by dsimp only; omega, hz16⟩, by dsimp only; omega⟩
          rw [if_neg hlen, bind_ok]
          simp only [lift, bind_ok]
      · have hnl8 : ¬ lane < 8#usize := fun h =>
          hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h8] at this; exact this)
        exact ⟨.done ab, by rw [if_neg hnl8], hz16⟩)

theorem note_c2r_val (value asset : U32) (salt : Array U32 8#usize)
    (hv : value = 1#u32) (ha : asset = 0#u32) (hs : ∀ j < 8, (salt[j]!).val = 0) :
    ∃ c, note_c2r value asset salt = ok c ∧ ∀ j < 8, (c[j]!).val = if j = 0 then 1 else 0 := by
  have h8 : (8#usize).val = 8 := rfl
  unfold note_c2r
  have hspec := core.array.from_fn.spec_getElem! 8#usize
    note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (inv := fun _ st => st = (value, asset, salt))
    (post := fun j v => v.val = if j = 0 then 1 else 0)
    (value, asset, salt) rfl (by
      intro i st hi hst
      subst st
      rw [h8] at hi
      dsimp only [note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
        note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut]
      change WP.spec (if i = 0#usize then ok (value, (value, asset, salt))
        else if i = 1#usize then ok (asset, (value, asset, salt))
        else do
          let i2 ← lift (Std.Usize.wrapping_sub i 2#usize)
          let i3 ← Array.index_usize salt i2
          ok (i3, (value, asset, salt))) _
      by_cases h0 : i = 0#usize
      · rw [if_pos h0, WP.spec_ok]
        have hi0 : i.val = 0 := by rw [h0]; rfl
        exact ⟨by rw [if_pos hi0, hv]; rfl, rfl⟩
      · rw [if_neg h0]
        have hne0 : i.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
        by_cases h1 : i = 1#usize
        · rw [if_pos h1, WP.spec_ok]
          exact ⟨by rw [if_neg hne0, ha]; rfl, rfl⟩
        · rw [if_neg h1]
          have hi_ge2 : 2 ≤ i.val := by
            have hne1 : i.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
            omega
          have hsub2 : (Std.Usize.wrapping_sub i 2#usize).val = i.val - 2 :=
            usize_sub_lit2 i 2#usize 2 rfl hi_ge2
          have hidx := I2.idx_ok29 salt (Std.Usize.wrapping_sub i 2#usize) (by rw [h8, hsub2]; omega)
          simp only [lift, bind_ok]
          rw [hidx, bind_ok, WP.spec_ok]
          refine ⟨?_, rfl⟩
          rw [if_neg hne0]
          exact hs _ (by rw [hsub2]; omega))
  obtain ⟨c, hc, hget⟩ := I2.spec_to_ok29 hspec
  exact ⟨c, hc, fun j hj => hget j (by rw [h8]; exact hj)⟩

theorem note_c3r_zero (salt : Array U32 8#usize) (hs : ∀ j < 8, (salt[j]!).val = 0) :
    ∃ c, note_c3r salt = ok c ∧ ∀ j < 8, (c[j]!).val = 0 := by
  have h8 : (8#usize).val = 8 := rfl
  unfold note_c3r
  have hspec := core.array.from_fn.spec_getElem! 8#usize
    note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    (inv := fun _ st => st = salt)
    (post := fun _ v => v.val = 0)
    salt rfl (by
      intro i st hi hst
      subst st
      rw [h8] at hi
      dsimp only [note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32,
        note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut]
      by_cases h0 : i = 0#usize
      · rw [if_pos h0, I2.idx_ok29 salt 6#usize (by decide), bind_ok, WP.spec_ok]
        exact ⟨hs 6 (by omega), rfl⟩
      · rw [if_neg h0]
        by_cases h1 : i = 1#usize
        · rw [if_pos h1, I2.idx_ok29 salt 7#usize (by decide), bind_ok, WP.spec_ok]
          exact ⟨hs 7 (by omega), rfl⟩
        · rw [if_neg h1, WP.spec_ok]
          exact ⟨rfl, rfl⟩)
  obtain ⟨c, hc, hget⟩ := I2.spec_to_ok29 hspec
  exact ⟨c, hc, fun j hj => hget j (by rw [h8]; exact hj)⟩

/-- Limb 7 of the writer-side commitment of the change note (owner 0^8, value 1, asset 0,
salt 0^8) is the certified constant `cLimb7`. -/
theorem change_dr_limb7 (platform : I1.PlatformWord64) (w : RW) (p : RP)
    (hown : w.change_owner = zeroDigest) (hval : w.change_value = 1#u32)
    (hasset : p.asset = 0#u32) (hsalt : w.change_salt = zeroDigest) :
    ∃ d : Array U32 8#usize, change_dr w p = ok d ∧ (d[7]!).val = cLimb7 := by
  -- permutation 0: init (domain, 18) absorbing the owner (zero)
  obtain ⟨s0, hs0, hs0_val⟩ := sponge_init_vals 1095958531#u32 18#u32
  obtain ⟨ab0, hab0, hab0_val⟩ := sponge_absorb_zero platform w.change_owner 8#usize
    (fun j hj => by rw [hown]; exact zeroDigest_get j hj)
  obtain ⟨r0, hr0, _⟩ := perm_rounds_ok platform s0 ab0
  have hpm0 := I2.perm_rounds_model29 platform s0 ab0 r0 hr0 10 (by omega)
  have hs1_val : ∀ j < 16, ((r0[10]!)[j]!).val = I2.lane29 cR0_22 j := by
    intro j hj
    rw [hpm0 j hj, ← I2.permModel_eq_iter29 _ j hj, ← perm0, I2.lane_perm29 _ j hj]
    apply I2.permModel_modcongr29 _ _ _ j hj
    intro k hk
    rw [← in0_ok k hk]
    unfold I2.absIn25 I2.st25
    rw [hs0_val k hk, hab0_val k hk]
    interval_cases k <;> decide
  -- permutation 1: absorb (value, asset, salt[0..5]) = (1, 0, 0, ...)
  obtain ⟨c2, hc2, hc2_val⟩ := note_c2r_val w.change_value p.asset w.change_salt hval hasset
    (fun j hj => by rw [hsalt]; exact zeroDigest_get j hj)
  obtain ⟨ab1, hab1, hab1_val⟩ := sponge_absorb8_vals platform c2
  obtain ⟨r1, hr1, _⟩ := perm_rounds_ok platform (r0[10]!) ab1
  have hpm1 := I2.perm_rounds_model29 platform (r0[10]!) ab1 r1 hr1 10 (by omega)
  have hs2_val : ∀ j < 16, ((r1[10]!)[j]!).val = I2.lane29 cR1_22 j := by
    intro j hj
    rw [hpm1 j hj, ← I2.permModel_eq_iter29 _ j hj, ← perm1, I2.lane_perm29 _ j hj]
    apply I2.permModel_modcongr29 _ _ _ j hj
    intro k hk
    rw [← in1_ok k hk]
    unfold I2.absIn25 I2.st25
    rw [hs1_val k hk, hab1_val k hk]
    by_cases hk8 : k < 8
    · simp only [if_pos hk8]
      rw [hc2_val k hk8]
    · simp only [if_neg hk8]
  -- permutation 2: absorb (salt[6], salt[7]) = (0, 0) at length 2
  obtain ⟨c3, hc3, hc3_val⟩ := note_c3r_zero w.change_salt
    (fun j hj => by rw [hsalt]; exact zeroDigest_get j hj)
  obtain ⟨ab2, hab2, hab2_val⟩ := sponge_absorb_zero platform c3 2#usize hc3_val
  obtain ⟨r2, hr2, _⟩ := perm_rounds_ok platform (r1[10]!) ab2
  have hpm2 := I2.perm_rounds_model29 platform (r1[10]!) ab2 r2 hr2 10 (by omega)
  have hfin : ((r2[10]!)[7]!).val = cLimb7 := by
    rw [hpm2 7 (by omega), ← I2.permModel_eq_iter29 _ 7 (by omega), ← limb7_ok, ← perm2,
      I2.lane_perm29 _ 7 (by omega)]
    apply I2.permModel_modcongr29 _ _ _ 7 (by omega)
    intro k hk
    rw [← in2_ok k hk]
    unfold I2.absIn25 I2.st25
    rw [hs2_val k hk, hab2_val k hk]
  obtain ⟨d, hd, hd_get⟩ := digest8_ok (r2[10]!)
  have hi0 : Array.index_usize r0 10#usize = ok (r0[10]!) := I2.idx_ok29 r0 10#usize (by decide)
  have hi1 : Array.index_usize r1 10#usize = ok (r1[10]!) := I2.idx_ok29 r1 10#usize (by decide)
  have hi2 : Array.index_usize r2 10#usize = ok (r2[10]!) := I2.idx_ok29 r2 10#usize (by decide)
  have hpre32 : sponge_pre w p 32#usize = ok (r1[10]!) := by
    have h32v : (32#usize).val = 32 := rfl
    unfold sponge_pre init_note schunk sclen sponge_step perm
    rw [h32v]
    simp only [hs0, bind_ok,
      show ¬ (30#usize = 0#usize) by decide, show ¬ (30#usize = 25#usize) by decide,
      show ¬ (30#usize = 1#usize) by decide, show ¬ (30#usize = 2#usize) by decide,
      show ¬ (30#usize = 3#usize) by decide, show ¬ (30#usize = 26#usize) by decide,
      show ¬ (30#usize = 27#usize) by decide, show ¬ (30#usize = 28#usize) by decide,
      show ¬ (30#usize = 29#usize) by decide, show ¬ (30#usize = 32#usize) by decide,
      show ¬ (31#usize = 0#usize) by decide, show ¬ (31#usize = 25#usize) by decide,
      show ¬ (31#usize = 1#usize) by decide, show ¬ (31#usize = 2#usize) by decide,
      show ¬ (31#usize = 3#usize) by decide, show ¬ (31#usize = 26#usize) by decide,
      show ¬ (31#usize = 27#usize) by decide, show ¬ (31#usize = 28#usize) by decide,
      show ¬ (31#usize = 29#usize) by decide, show ¬ (31#usize = 30#usize) by decide,
      show ¬ (31#usize = 32#usize) by decide,
      ↓reduceIte, bind_ok]
    rw [hab0, bind_ok, hr0, bind_ok, hi0, bind_ok, hc2, bind_ok, hab1, bind_ok, hr1, bind_ok, hi1]
  have hnd : change_dr w p = ok d := by
    unfold change_dr note_digest_r
    rw [hpre32, bind_ok]
    unfold schunk sclen sponge_digest_r block_digest_r perm
    simp only [
      show ¬ (32#usize = 0#usize) by decide, show ¬ (32#usize = 25#usize) by decide,
      show ¬ (32#usize = 1#usize) by decide, show ¬ (32#usize = 2#usize) by decide,
      show ¬ (32#usize = 3#usize) by decide, show ¬ (32#usize = 26#usize) by decide,
      show ¬ (32#usize = 27#usize) by decide, show ¬ (32#usize = 28#usize) by decide,
      show ¬ (32#usize = 29#usize) by decide, show ¬ (32#usize = 30#usize) by decide,
      show ¬ (32#usize = 31#usize) by decide, show (32#usize = 32#usize) from rfl,
      ↓reduceIte, bind_ok]
    rw [hc3, bind_ok, hab2, bind_ok, hr2, bind_ok, hi2, bind_ok]
    exact hd
  refine ⟨d, hnd, ?_⟩
  rw [hd_get 7 (by omega)]
  exact hfin

/-- The residual of `transfer_compile_return32_inhabited`, now proved (needs only the
platform row, which is a field of the bundle). -/
theorem transfer_change_sentinel_nonzero (platform : I1.PlatformWord64) :
    TransferChangeSentinelNonzero := by
  intro d hd
  obtain ⟨d0, hd0, hv⟩ := change_dr_limb7 platform (protoRW 2#u32 1#u32) (protoRP true)
    rfl rfl rfl rfl
  have hdd : d = d0 := Result.ok_injective (hd.symm.trans hd0)
  subst hdd
  intro heq
  have h0 : (d[7]!).val = 0 := by rw [heq]; unfold aspis_core.field.M31.ZERO; rfl
  rw [hv] at h0
  exact limb7_ne h0

#print axioms change_dr_limb7
#print axioms transfer_change_sentinel_nonzero
end PTOP.R2L.Inhab3
end
