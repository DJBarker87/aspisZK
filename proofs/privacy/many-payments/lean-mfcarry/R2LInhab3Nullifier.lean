import R2LInhab2Nullifier
import R2LInhab3Rows

/-! cl-inhab3: `format.pool_v1_nullifier` is total and agrees with the writer-side nullifier,
re-proved from the replacement row `StdChunks16` (copied from R2LInhab2Nullifier.lean, whose
proof used the refuted `StdSliceChunks`; only the chunk-iterator steps changed). -/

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

/-- Statement-side `format.pool_v1_nullifier` is total on canonical digests and computes `nulS2`. -/
theorem pool_v1_nullifier_spec3 (platform : I1.PlatformWord64) (chunks16 : StdChunks16)
    (nk salt : Digest) (hnk : DigCanon nk) (hsalt : DigCanon salt) :
    ∃ nf : Digest, format.pool_v1_nullifier nk salt = ok nf ∧
      ∀ j < 8, (nf[j]!).val = nulS2 nk salt j ∧ (nf[j]!).val < I2.pM25 := by
  unfold format.pool_v1_nullifier aspis_statement.spend.derive_nullifier
  have hv0_len : (alloc.vec.Vec.with_capacity aspis_core.field.M31 16#usize).val.length = 0 := rfl
  obtain ⟨v1, hv1, hv1_val⟩ := append_digest_ok platform
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 16#usize) nk (by omega)
  have hv1_len : v1.val.length = 8 := by
    rw [hv1_val, List.length_append, hv0_len, nk.property]; rfl
  obtain ⟨v2, hv2, hv2_val⟩ := append_digest_ok platform v1 salt (by omega)
  have hv2_val' : v2.val = nk.val ++ salt.val := by
    rw [hv2_val, hv1_val]
    have hv0_nil : (alloc.vec.Vec.with_capacity aspis_core.field.M31 16#usize).val = [] := rfl
    rw [hv0_nil, List.nil_append]
  have hv2_len : v2.val.length = 16 := by
    rw [hv2_val', List.length_append, nk.property, salt.property]; rfl
  dsimp only
  rw [hv1, bind_ok, hv2, bind_ok]
  let sl : Slice aspis_core.field.M31 := alloc.vec.Vec.deref v2
  have hsl_val : sl.val = nk.val ++ salt.val := by
    simpa [sl, alloc.vec.Vec.deref] using hv2_val'
  have hsl_len : sl.val.length = 16 := by
    rw [hsl_val, List.length_append, nk.property, salt.property]; rfl
  unfold aspis_statement.poseidon2.hash_fields
  have hrate : aspis_statement.poseidon2.RATE = 8#usize := by unfold aspis_statement.poseidon2.RATE; rfl
  have hdom : aspis_statement.spend.DOMAIN_NULLIFIER = 1095958530#u32 := by
    unfold aspis_statement.spend.DOMAIN_NULLIFIER; rfl
  rw [hrate, hdom]
  obtain ⟨st1, hst1⟩ := I2.upd_ex29 (Array.repeat 16#usize aspis_core.field.M31.ZERO) 8#usize
    1095958530#u32 (by decide)
  have hadd81 : Std.Usize.wrapping_add 8#usize 1#usize = 9#usize := by
    apply UScalar.eq_of_val_eq
    rw [usize_add_one2 platform 8#usize (by decide)]; rfl
  have hcast16 : (UScalar.cast .U32 (Slice.len sl) : U32) = 16#u32 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq, Slice.len_val, hsl_len, U32.size, UScalarTy.U32_numBits_eq]
    decide
  have himut : ∃ p : aspis_core.field.M31 × (aspis_core.field.M31 → Array aspis_core.field.M31 16#usize),
      Array.index_mut_usize st1 9#usize = ok p ∧
      ∀ v, ∀ j < 16, (p.2 v)[j]! = if j = 9 then v else st1[j]! := by
    have hspec := Array.index_mut_usize_spec st1 9#usize (by simp [st1.property])
    obtain ⟨p, hp, _, hback⟩ := I2.spec_to_ok29 hspec
    refine ⟨p, hp, fun v j hj => ?_⟩
    rw [hback]
    simp [Array.getElem!_Nat_eq, Array.set_val_eq, List.getElem!_eq_getElem?_getD]
    by_cases hj9 : j = 9
    · subst hj9
      rw [List.getElem?_set_self (by rw [st1.property]; decide)]; simp
    · rw [List.getElem?_set_ne (by omega)]; simp [hj9]
  obtain ⟨⟨m_old, back⟩, himut_eq, hback_get⟩ := himut
  have hnot_empty : core.slice.Slice.is_empty sl = ok false := by
    unfold core.slice.Slice.is_empty
    have : sl.length = 16 := hsl_len
    simp [this]
  let st_init : Array aspis_core.field.M31 16#usize := back 16#u32
  have hst_init_val : ∀ j < 16, (st_init[j]!).val = nulS0 j ∧ (st_init[j]!).val < I2.pM25 := by
    intro j hj
    dsimp only [st_init]
    rw [hback_get 16#u32 j hj]
    by_cases hj9 : j = 9
    · subst hj9; simp [nulS0]; decide
    · rw [if_neg hj9, array_upd_get_eq _ st1 8#usize 1095958530#u32 (by decide) hst1 j hj]
      by_cases hj8 : j = 8
      · subst hj8; simp [nulS0]; decide
      · rw [if_neg (by change j ≠ 8; exact hj8), array_repeat_get 16#usize _ j hj]
        have hz : aspis_core.field.M31.ZERO = 0#u32 := by unfold aspis_core.field.M31.ZERO; rfl
        rw [hz]; simp [nulS0, hj8, hj9]
  obtain ⟨it0, c0, it1, c1, it2, it3, hchunks, hnext0, hc0_val, hnext1, hc1_val, hnext2⟩ :=
    chunks16 sl hsl_len
  -- Chunk 0: nk
  have hc0_eq : c0.val = nk.val := by
    rw [hc0_val, hsl_val]
    exact List.take_left' (by rw [nk.property]; rfl)
  have hc0_len : c0.val.length = 8 := by rw [hc0_eq, nk.property]; rfl
  have hc0_can : ∀ j < 8, (c0.val[j]!).val < I2.pM25 := by
    intro j hj; rw [hc0_eq, ← Array.getElem!_Nat_eq]; exact hnk j hj
  obtain ⟨st_abs0, habs0, habs0_lo, habs0_hi⟩ :=
    hash_fields_absorb_chunk_ok platform c0 st_init hc0_len hc0_can (fun j hj => (hst_init_val j hj).2)
  obtain ⟨st_p1, hp1, hp1_val⟩ := I2.permute_ok29 platform st_abs0
  have hst_p1_eq : ∀ j < 16, (st_p1[j]!).val = nulS1 nk j ∧ (st_p1[j]!).val < I2.pM25 := by
    intro j hj
    refine ⟨?_, (hp1_val j hj).2⟩
    rw [(hp1_val j hj).1]
    unfold nulS1
    apply I2.permModel_modcongr29 _ _ _ j hj
    intro k hk
    unfold I2.st25
    by_cases hk8 : k < 8
    · rw [if_pos hk8, (habs0_lo k hk8).1, (hst_init_val k hk).1, hc0_eq]
      have hz0 : nulS0 k = 0 := by unfold nulS0; split <;> [omega; split <;> [omega; rfl]]
      rw [hz0, Nat.zero_add, Nat.mod_mod, ← Array.getElem!_Nat_eq]
    · rw [if_neg hk8, habs0_hi k (by omega) hk, (hst_init_val k hk).1]
  -- Chunk 1: salt
  have hc1_eq : c1.val = salt.val := by
    rw [hc1_val, hsl_val]
    exact List.drop_left' (by rw [nk.property]; rfl)
  have hc1_len : c1.val.length = 8 := by rw [hc1_eq, salt.property]; rfl
  have hc1_can : ∀ j < 8, (c1.val[j]!).val < I2.pM25 := by
    intro j hj; rw [hc1_eq, ← Array.getElem!_Nat_eq]; exact hsalt j hj
  obtain ⟨st_abs1, habs1, habs1_lo, habs1_hi⟩ :=
    hash_fields_absorb_chunk_ok platform c1 st_p1 hc1_len hc1_can (fun j hj => (hst_p1_eq j hj).2)
  obtain ⟨st_p2, hp2, hp2_val⟩ := I2.permute_ok29 platform st_abs1
  have hst_p2_eq : ∀ j < 16, (st_p2[j]!).val = nulS2 nk salt j ∧ (st_p2[j]!).val < I2.pM25 := by
    intro j hj
    refine ⟨?_, (hp2_val j hj).2⟩
    rw [(hp2_val j hj).1]
    unfold nulS2
    apply I2.permModel_modcongr29 _ _ _ j hj
    intro k hk
    unfold I2.st25
    by_cases hk8 : k < 8
    · rw [if_pos hk8, (habs1_lo k hk8).1, (hst_p1_eq k hk).1, hc1_eq, Nat.mod_mod, ← Array.getElem!_Nat_eq]
    · rw [if_neg hk8, habs1_hi k (by omega) hk, (hst_p1_eq k hk).1]
  -- Assemble loop execution
  have hbody0 : aspis_statement.poseidon2.hash_fields_loop0.body it0 st_init = ok (.cont (it1, st_p1)) := by
    unfold aspis_statement.poseidon2.hash_fields_loop0.body
    simp [hnext0, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, habs0, hp1]
  have hbody1 : aspis_statement.poseidon2.hash_fields_loop0.body it1 st_p1 = ok (.cont (it2, st_p2)) := by
    unfold aspis_statement.poseidon2.hash_fields_loop0.body
    simp [hnext1, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, habs1, hp2]
  have hbody2 : aspis_statement.poseidon2.hash_fields_loop0.body it2 st_p2 = ok (.done st_p2) := by
    unfold aspis_statement.poseidon2.hash_fields_loop0.body
    rw [hnext2, bind_ok]; rfl
  have hloop : aspis_statement.poseidon2.hash_fields_loop0 it0 st_init = ok st_p2 := by
    unfold aspis_statement.poseidon2.hash_fields_loop0
    rw [loop_cont_pair aspis_statement.poseidon2.hash_fields_loop0.body _ _ _ _ hbody0]
    rw [loop_cont_pair aspis_statement.poseidon2.hash_fields_loop0.body _ _ _ _ hbody1]
    exact loop_done_pair aspis_statement.poseidon2.hash_fields_loop0.body _ _ _ hbody2
  -- Extract 8-word digest
  let nf : Digest := Array.make 8#usize [
    st_p2[0]!, st_p2[1]!, st_p2[2]!, st_p2[3]!, st_p2[4]!, st_p2[5]!, st_p2[6]!, st_p2[7]!]
  refine ⟨nf, ?_, ?_⟩
  · have hi0 := I2.idx_ok29 st_p2 0#usize (by decide)
    have hi1 := I2.idx_ok29 st_p2 1#usize (by decide)
    have hi2 := I2.idx_ok29 st_p2 2#usize (by decide)
    have hi3 := I2.idx_ok29 st_p2 3#usize (by decide)
    have hi4 := I2.idx_ok29 st_p2 4#usize (by decide)
    have hi5 := I2.idx_ok29 st_p2 5#usize (by decide)
    have hi6 := I2.idx_ok29 st_p2 6#usize (by decide)
    have hi7 := I2.idx_ok29 st_p2 7#usize (by decide)
    have hne_nil : (alloc.vec.Vec.deref v2).val ≠ [] := by
      intro h; have := congrArg List.length h
      change sl.val.length = 0 at this; omega
    simp [hst1, lift, hadd81, himut_eq, hne_nil, sl, hcast16, hchunks, st_init, hloop,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, nf]
  · intro j hj
    have hnf_j : nf[j]! = st_p2[j]! := by
      dsimp only [nf]
      interval_cases j <;> rfl
    rw [hnf_j]
    exact hst_p2_eq j (by omega)

/-- `CopyRecords.nullifier` and `format.pool_v1_nullifier` are both total on canonical inputs
and return the exact same digest. -/
theorem copy_records_nullifier_eq_fn3 (platform : I1.PlatformWord64)
    (arrayMap : StdArrayMapPure) (chunks16 : StdChunks16)
    (input : PoolV1PairForestInputNoteWitnessV1)
    (out_value : U32) (recipient : Option payment_relation.PoolV1OutputNoteWitnessV1)
    (change : payment_relation.PoolV1OutputNoteWitnessV1)
    (snapshot : Snapshot) (asset : aspis_core.field.M31)
    (records : CopyRecords) (empty : Array Digest 21#usize)
    (hspec : CopyRecordsSpec input out_value recipient change snapshot asset records empty)
    (hnk : DigCanon input.pair.nullifier_key) (hsalt : DigCanon input.pair.salt) :
    ∃ nf : Digest,
      CopyRecords.nullifier records = ok nf ∧
      format.pool_v1_nullifier input.pair.nullifier_key input.pair.salt = ok nf ∧
      DigCanon nf := by
  obtain ⟨d, hd, hd_val⟩ := note_digest26_spec platform records.w records.p
  rw [hspec.sk_eq, hspec.salt_eq] at hd_val
  obtain ⟨nf, hnf_fn, hnf_val⟩ := pool_v1_nullifier_spec3 platform chunks16
    input.pair.nullifier_key input.pair.salt hnk hsalt
  have hd_eq_nf : d = nf := by
    apply I2.array8_eq_of_vals29
    intro j hj
    rw [(hd_val j hj).1, (hnf_val j hj).1]
  subst hd_eq_nf
  refine ⟨d, ?_, hnf_fn, fun j hj => (hd_val j hj).2⟩
  unfold CopyRecords.nullifier
  rw [hd, bind_ok]
  exact digest_eq_ok_self arrayMap d

#print axioms pool_v1_nullifier_spec3
#print axioms copy_records_nullifier_eq_fn3
end PTOP.R2L.Inhab3
end
