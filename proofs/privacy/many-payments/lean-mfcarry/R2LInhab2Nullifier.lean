import R2LInhab2Records

noncomputable section
namespace PTOP.R2L.Inhab2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace pair_forest_copy_builder
open PTOP.R2L.Inhab
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ### Pure 2-step nullifier sponge model -/

def nulS0 (j : Nat) : Nat :=
  if j = 8 then 1095958530 else if j = 9 then 16 else 0

def nulS1 (nk : Digest) : Nat → Nat :=
  I2.permModel29 (fun j => if j < 8 then (nk[j]!).val else nulS0 j)

def nulS2 (nk salt : Digest) : Nat → Nat :=
  I2.permModel29 (fun j => if j < 8 then nulS1 nk j + (salt[j]!).val else nulS1 nk j)

/-! ### Statement-side `M31.add`, `append_digest`, and `hash_fields` -/

theorem m31_add_val (a b : aspis_core.field.M31)
    (ha : a.val < I2.pM25) (hb : b.val < I2.pM25) :
    ∃ c : aspis_core.field.M31, aspis_core.field.M31.add a b = ok c ∧
      c.val = (a.val + b.val) % I2.pM25 ∧ c.val < I2.pM25 := by
  unfold aspis_core.field.M31.add
  have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
  have hpval : I2.pM25 = 2147483647 := rfl
  have hpv : (2147483647#u32).val = 2147483647 := rfl
  have ha' : a.val < 2147483647 := ha
  have hb' : b.val < 2147483647 := hb
  have hadd : (Std.U32.wrapping_add a b).val = a.val + b.val := by
    change (a.val + b.val) % (2 ^ 32) = a.val + b.val
    exact Nat.mod_eq_of_lt (by omega)
  simp only [lift, bind_ok]
  by_cases hge : Std.U32.wrapping_add a b ≥ aspis_core.field.P
  · have hge_nat : 2147483647 ≤ a.val + b.val := by
      have := (UScalar.le_equiv _ _).mp hge
      rw [hp, hpv, hadd] at this; exact this
    have hsub : (Std.U32.wrapping_sub (Std.U32.wrapping_add a b) aspis_core.field.P).val =
        a.val + b.val - 2147483647 := by
      rw [hp]
      let s : U32 := Std.U32.wrapping_add a b
      let pv : U32 := 2147483647#u32
      have hle_bv : pv.bv ≤ s.bv := by
        rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat]
        change (2147483647#u32).val ≤ (Std.U32.wrapping_add a b).val
        rw [hadd, hpv]; exact hge_nat
      change (s.bv - pv.bv).toNat = a.val + b.val - 2147483647
      rw [BitVec.toNat_sub_of_le hle_bv, UScalar.bv_toNat, UScalar.bv_toNat]
      change (Std.U32.wrapping_add a b).val - (2147483647#u32).val = a.val + b.val - 2147483647
      rw [hadd, hpv]
    refine ⟨Std.U32.wrapping_sub (Std.U32.wrapping_add a b) aspis_core.field.P,
      by simp only [hge, ↓reduceIte, lift, bind_ok], ?_, ?_⟩
    · rw [hsub, hpval]; omega
    · rw [hsub, hpval]; omega
  · have hlt_nat : a.val + b.val < 2147483647 := by
      have : ¬ (aspis_core.field.P.val ≤ (Std.U32.wrapping_add a b).val) :=
        fun h => hge ((UScalar.le_equiv _ _).mpr h)
      rw [hp, hpv, hadd] at this; omega
    refine ⟨Std.U32.wrapping_add a b, by simp only [hge, ↓reduceIte], ?_, ?_⟩
    · rw [hadd, hpval, Nat.mod_eq_of_lt hlt_nat]
    · rw [hadd, hpval]; exact hlt_nat

theorem append_digest_ok (platform : I1.PlatformWord64)
    (v : alloc.vec.Vec aspis_core.field.M31) (d : Digest) (hlen : v.val.length ≤ 16) :
    ∃ v' : alloc.vec.Vec aspis_core.field.M31,
      aspis_statement.spend.append_digest v d = ok v' ∧ v'.val = v.val ++ d.val := by
  unfold aspis_statement.spend.append_digest
  simp only [lift, bind_ok]
  unfold alloc.vec.Vec.extend_from_slice
  have hmax : v.length + (Array.to_slice d).length ≤ Usize.max := by
    have h1 : v.length = v.val.length := rfl
    have h2 : (Array.to_slice d).length = 8 := by simp [Slice.length, Array.val_to_slice, d.property]
    have h3 : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalar.max, Usize.numBits, platform]
    omega
  rw [dif_pos hmax]
  have hcl := List.clone_spec (clone := aspis_core.field.M31.Insts.CoreCloneClone.clone)
    (l := (Array.to_slice d).val) (fun _ _ => rfl)
  obtain ⟨s', hs', hs'_val, _⟩ := I2.spec_to_ok29 hcl
  refine ⟨alloc.vec.Vec.from (v.val ++ s'.val) (by
    have hs := s'.property; simpa [hs] using hmax), ?_, ?_⟩
  · change (do
      let s' ← List.clone aspis_core.field.M31.Insts.CoreCloneClone.clone (Array.to_slice d).val
      ok (alloc.vec.Vec.from (v.val ++ s'.val) _)) = _
    rw [hs', bind_tc_eq, bind_ok]
  · rw [show (alloc.vec.Vec.from (v.val ++ s'.val) _).val = v.val ++ s'.val from by
      simp [alloc.vec.Vec.from, Slice.from, alloc.vec.Vec.val, Slice.val,
        Data.ListN.ListN.from_to_inverse]]
    rw [hs'_val, Array.val_to_slice]

theorem hash_fields_absorb_chunk_ok (platform : I1.PlatformWord64)
    (chunk : Slice aspis_core.field.M31) (state : Array aspis_core.field.M31 16#usize)
    (hclen : chunk.val.length = 8)
    (hch : ∀ j < 8, (chunk.val[j]!).val < I2.pM25)
    (hst : ∀ j < 16, (state[j]!).val < I2.pM25) :
    ∃ st1 : Array aspis_core.field.M31 16#usize,
      aspis_statement.poseidon2.hash_fields_loop0_loop0
        { iter := { slice := chunk, i := 0 }, count := 0#usize } state = ok st1 ∧
      (∀ j < 8, (st1[j]!).val = ((state[j]!).val + (chunk.val[j]!).val) % I2.pM25 ∧ (st1[j]!).val < I2.pM25) ∧
      (∀ j, 8 ≤ j → j < 16 → st1[j]! = state[j]!) := by
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_statement.poseidon2.hash_fields_loop0_loop0
  exact I2.loop_ok_inv30
    (fun st : (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter aspis_core.field.M31)) ×
        (Array aspis_core.field.M31 16#usize) =>
      aspis_statement.poseidon2.hash_fields_loop0_loop0.body st.1 st.2)
    (fun st => 8 - st.1.iter.i)
    (fun st => st.1.iter.slice = chunk ∧ st.1.iter.i ≤ 8 ∧ st.1.count.val = st.1.iter.i ∧
      (∀ j < st.1.iter.i, (st.2[j]!).val = ((state[j]!).val + (chunk.val[j]!).val) % I2.pM25 ∧
        (st.2[j]!).val < I2.pM25) ∧
      (∀ j, st.1.iter.i ≤ j → j < 16 → st.2[j]! = state[j]!))
    (fun st1 =>
      (∀ j < 8, (st1[j]!).val = ((state[j]!).val + (chunk.val[j]!).val) % I2.pM25 ∧ (st1[j]!).val < I2.pM25) ∧
      (∀ j, 8 ≤ j → j < 16 → st1[j]! = state[j]!))
    ({ iter := { slice := chunk, i := 0 }, count := 0#usize }, state)
    ⟨rfl, by dsimp only; omega, rfl, fun j hj => by dsimp only at hj; omega, fun j _ _ => rfl⟩ (by
      rintro ⟨⟨⟨sl, idx⟩, cnt⟩, s⟩ ⟨hsl, hle, hcnt, hlo, hhi⟩
      dsimp only at hsl hle hcnt hlo hhi
      subst sl
      unfold aspis_statement.poseidon2.hash_fields_loop0_loop0.body
      by_cases hlt : idx < 8
      · have hlen_it : idx < chunk.val.length := by omega
        have hadd_spec := UScalar.add_spec (x := cnt) (y := 1#usize) (by
          have hmax : UScalar.max UScalarTy.Usize = 2 ^ 64 - 1 := by
            simp [UScalar.max, UScalarTy.numBits, platform]
          have h1v : (1#usize).val = 1 := rfl
          omega)
        obtain ⟨cnt1, hcnt1, hcnt1_val⟩ := I2.spec_to_ok29 hadd_spec
        have hcnt1_eq : cnt1.val = idx + 1 := by
          have h1v : (1#usize).val = 1 := rfl
          omega
        let elem : aspis_core.field.M31 := chunk[idx]'(by change idx < chunk.val.length; omega)
        have helem_eq : elem = chunk.val[idx]! := by
          dsimp only [elem]
          simp [Slice.getElem_Nat_eq, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hlen_it]; rfl
        have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter aspis_core.field.M31)
            { iter := { slice := chunk, i := idx }, count := cnt } =
            ok (some (cnt, elem), { iter := { slice := chunk, i := idx + 1 }, count := cnt1 }) := by
          unfold core.iter.adapters.enumerate.IteratorEnumerate.next
          simp [core.iter.traits.iterator.IteratorSliceIter,
            core.slice.iter.IteratorSliceIter.next, hlen_it, hcnt1, elem]
        have hidx := I2.idx_ok29 s cnt (by rw [h16, hcnt]; omega)
        have hsi_eq : s[cnt.val]! = state[idx]! := by
          rw [hcnt]; exact hhi idx (le_refl _) (by omega)
        obtain ⟨m1, hm1, hm1_val, hm1_lt⟩ := m31_add_val (s[cnt.val]!) elem
          (by rw [hsi_eq]; exact hst idx (by omega))
          (by rw [helem_eq]; exact hch idx hlt)
        obtain ⟨s1, hs1⟩ := I2.upd_ex29 s cnt m1 (by rw [h16, hcnt]; omega)
        refine ⟨.cont ({ iter := { slice := chunk, i := idx + 1 }, count := cnt1 }, s1), ?_,
          ⟨rfl, by dsimp only; omega, by dsimp only; exact hcnt1_eq, ?_, ?_⟩, by dsimp only; omega⟩
        · have hm1' := hm1
          simp only [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD] at hm1'
          simp [hnext, hidx, hm1', hs1]
        · intro j hj
          dsimp only at hj
          rw [array_upd_get_eq s s1 cnt m1 (by rw [h16, hcnt]; omega) hs1 j (by omega)]
          by_cases hji : j = idx
          · subst hji
            rw [if_pos hcnt.symm]
            rw [hsi_eq, helem_eq] at hm1_val
            exact ⟨hm1_val, hm1_lt⟩
          · rw [if_neg (by omega)]
            exact hlo j (by omega)
        · intro j hj1 hj2
          dsimp only at hj1
          rw [array_upd_get_eq s s1 cnt m1 (by rw [h16, hcnt]; omega) hs1 j hj2]
          rw [if_neg (by omega)]
          exact hhi j (by omega) hj2
      · have hi8 : idx = 8 := by omega
        have hnlen : ¬ idx < chunk.val.length := by omega
        have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter aspis_core.field.M31)
            { iter := { slice := chunk, i := idx }, count := cnt } =
            ok (none, { iter := { slice := chunk, i := idx }, count := cnt }) := by
          unfold core.iter.adapters.enumerate.IteratorEnumerate.next
          simp [core.iter.traits.iterator.IteratorSliceIter,
            core.slice.iter.IteratorSliceIter.next, hnlen]
        rw [hi8] at hlo hhi
        exact ⟨.done s, by simp [hnext], ⟨hlo, hhi⟩⟩)

/-- Statement-side `format.pool_v1_nullifier` is total on canonical digests and computes `nulS2`. -/
theorem pool_v1_nullifier_spec (platform : I1.PlatformWord64) (sliceChunks : StdSliceChunks)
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
  obtain ⟨rem, it0, hchunks, hrem0, hnext_chunk⟩ := sliceChunks sl 8#usize (by decide)
  -- Chunk 0: nk
  have hrem0_ne : rem it0 ≠ [] := by
    intro hnil; rw [hrem0, hsl_val] at hnil
    have := congrArg List.length hnil; simp [nk.property] at this
  obtain ⟨c0, it1, hnext0, hc0_val, hrem1⟩ := (hnext_chunk it0).2 hrem0_ne
  have hc0_eq : c0.val = nk.val := by
    rw [hc0_val, hrem0, hsl_val]
    have h8v : (8#usize).val = 8 := rfl
    rw [h8v, List.take_left' (by rw [nk.property]; rfl)]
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
  have hrem1_eq : rem it1 = salt.val := by
    rw [hrem1, hrem0, hsl_val]
    have h8v : (8#usize).val = 8 := rfl
    rw [h8v, List.drop_left' (by rw [nk.property]; rfl)]
  have hrem1_ne : rem it1 ≠ [] := by
    intro hnil; rw [hrem1_eq] at hnil
    have := congrArg List.length hnil; simp [salt.property] at this
  obtain ⟨c1, it2, hnext1, hc1_val, hrem2⟩ := (hnext_chunk it1).2 hrem1_ne
  have hc1_eq : c1.val = salt.val := by
    rw [hc1_val, hrem1_eq]
    have h8v : (8#usize).val = 8 := rfl
    rw [h8v, List.take_of_length_le (by rw [salt.property]; decide)]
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
  -- Chunk 2: empty
  have hrem2_nil : rem it2 = [] := by
    rw [hrem2, hrem1_eq]
    have h8v : (8#usize).val = 8 := rfl
    rw [h8v, List.drop_eq_nil_iff.mpr (by rw [salt.property]; decide)]
  obtain ⟨it3, hnext2⟩ := (hnext_chunk it2).1 hrem2_nil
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

/-! ### Writer-side `note_digest_r w p 26#usize` computes the exact same `nulS2` -/

theorem sponge_init_vals (domain len : U32) :
    ∃ pre : Array U32 16#usize,
      aspis_r0_block_writer_copies.sponge_init domain len = ok pre ∧
      ∀ j < 16, pre[j]! = if j = 8 then domain else if j = 9 then len else 0#u32 := by
  unfold aspis_r0_block_writer_copies.sponge_init
  obtain ⟨st1, hst1⟩ := I2.upd_ex29 (Array.repeat 16#usize 0#u32) 8#usize domain (by decide)
  obtain ⟨st2, hst2⟩ := I2.upd_ex29 st1 9#usize len (by decide)
  refine ⟨st2, by dsimp only; rw [hst1, bind_ok, hst2], ?_⟩
  intro j hj
  rw [array_upd_get_eq st1 st2 9#usize len (by decide) hst2 j hj]
  by_cases hj9 : j = 9
  · subst hj9; simp
  · rw [if_neg (by change j ≠ 9; exact hj9)]
    rw [array_upd_get_eq _ st1 8#usize domain (by decide) hst1 j hj]
    by_cases hj8 : j = 8
    · subst hj8; simp
    · rw [if_neg (by change j ≠ 8; exact hj8), array_repeat_get 16#usize 0#u32 j hj]
      simp [hj8, hj9]

theorem sponge_absorb8_vals (platform : I1.PlatformWord64) (chunk : Array U32 8#usize) :
    ∃ ab : Array U32 16#usize,
      aspis_r0_block_writer_copies.sponge_absorb chunk 8#usize = ok ab ∧
      ∀ j < 16, ab[j]! = if j < 8 then chunk[j]! else 0#u32 := by
  have h8 : (8#usize).val = 8 := rfl
  have h16 : (16#usize).val = 16 := rfl
  unfold aspis_r0_block_writer_copies.sponge_absorb aspis_r0_block_writer_copies.sponge_absorb_loop
  exact I2.loop_ok_inv30
    (fun st : (Array U32 16#usize) × Usize =>
      aspis_r0_block_writer_copies.sponge_absorb_loop.body chunk 8#usize st.1 st.2)
    (fun st => 8 - st.2.val)
    (fun st => st.2.val ≤ 8 ∧
      (∀ j < st.2.val, st.1[j]! = chunk[j]!) ∧
      (∀ j, st.2.val ≤ j → j < 16 → st.1[j]! = 0#u32))
    (fun ab => ∀ j < 16, ab[j]! = if j < 8 then chunk[j]! else 0#u32)
    (Array.repeat 16#usize 0#u32, 0#usize)
    ⟨by change 0 ≤ 8; omega, fun j hj => by change j < 0 at hj; omega,
     fun j _ hj => array_repeat_get 16#usize 0#u32 j hj⟩ (by
      rintro ⟨ab, lane⟩ ⟨hle, hlo, hhi⟩
      dsimp only at hle hlo hhi
      unfold aspis_r0_block_writer_copies.sponge_absorb_loop.body
      by_cases hlt : lane.val < 8
      · have hl8 : lane < 8#usize := (UScalar.lt_equiv _ _).mpr (by rw [h8]; exact hlt)
        have hidx := I2.idx_ok29 chunk lane (by rw [h8]; exact hlt)
        obtain ⟨ab1, hupd⟩ := I2.upd_ex29 ab lane (chunk[lane.val]!) (by rw [h16]; omega)
        have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
          usize_add_one2 platform lane (by omega)
        refine ⟨.cont (ab1, Std.Usize.wrapping_add lane 1#usize), ?_,
          ⟨by dsimp only; omega, ?_, ?_⟩, by dsimp only; omega⟩
        · rw [if_pos hl8, if_pos hl8, hidx, bind_ok, hupd, bind_ok]
          simp only [lift, bind_ok]
        · intro j hj
          dsimp only at hj; rw [hl1] at hj
          rw [array_upd_get_eq ab ab1 lane _ (by rw [h16]; omega) hupd j (by omega)]
          by_cases hjl : j = lane.val
          · subst hjl; rw [if_pos rfl]
          · rw [if_neg hjl]; exact hlo j (by omega)
        · intro j hj1 hj2
          dsimp only at hj1; rw [hl1] at hj1
          rw [array_upd_get_eq ab ab1 lane _ (by rw [h16]; omega) hupd j hj2]
          rw [if_neg (by omega)]
          exact hhi j (by omega) hj2
      · have hnl8 : ¬ lane < 8#usize := fun h => hlt (by have := (UScalar.lt_equiv _ _).mp h; rw [h8] at this; exact this)
        have hl8_eq : lane.val = 8 := by omega
        refine ⟨.done ab, by rw [if_neg hnl8], fun j hj => ?_⟩
        by_cases hj8 : j < 8
        · rw [if_pos hj8]; exact hlo j (by omega)
        · rw [if_neg hj8]; exact hhi j (by omega) hj)

theorem note_digest26_spec (platform : I1.PlatformWord64)
    (w : RW) (p : RP) :
    ∃ d : Digest, note_digest_r w p 26#usize = ok d ∧
      ∀ j < 8, (d[j]!).val = nulS2 w.sk w.salt j ∧ (d[j]!).val < I2.pM25 := by
  obtain ⟨s0, hs0, hs0_val⟩ := sponge_init_vals 1095958530#u32 16#u32
  obtain ⟨ab0, hab0, hab0_val⟩ := sponge_absorb8_vals platform w.sk
  obtain ⟨r0, hr0, hr0_can⟩ := perm_rounds_ok platform s0 ab0
  have hpm0 := I2.perm_rounds_model29 platform s0 ab0 r0 hr0 10 (by omega)
  let s1 : Array U32 16#usize := r0[10]!
  have hs1_val : ∀ j < 16, (s1[j]!).val = nulS1 w.sk j := by
    intro j hj
    dsimp only [s1]
    rw [hpm0 j hj, ← I2.permModel_eq_iter29 _ j hj]
    unfold nulS1
    apply I2.permModel_modcongr29 _ _ _ j hj
    intro k hk
    unfold I2.absIn25 I2.st25
    rw [hs0_val k hk, hab0_val k hk]
    by_cases hk8 : k < 8
    · rw [if_pos hk8, if_pos hk8, if_pos hk8]
      have hne8 : k ≠ 8 := by omega
      have hne9 : k ≠ 9 := by omega
      rw [if_neg hne8, if_neg hne9, Nat.mod_mod]
      change (0 + (w.sk[k]!).val) % I2.pM25 = (w.sk[k]!).val % I2.pM25
      rw [Nat.zero_add]
    · rw [if_neg hk8, if_neg hk8]
      unfold nulS0
      by_cases hk8e : k = 8
      · subst hk8e; simp
      · by_cases hk9e : k = 9
        · subst hk9e; simp
        · simp [hk8e, hk9e]
  have hpre26 : sponge_pre w p 26#usize = ok s1 := by
    unfold sponge_pre init_nul schunk sclen sponge_step perm
    rw [hs0, bind_ok]
    simp only [show ¬ (25#usize = 0#usize) by decide,
               show ¬ (25#usize = 3#usize) by decide,
               show ¬ (25#usize = 29#usize) by decide,
               show ¬ (25#usize = 32#usize) by decide, ↓reduceIte, bind_ok]
    rw [hab0, bind_ok, hr0, bind_ok, I2.idx_ok29 r0 10#usize (by decide)]
    rfl
  obtain ⟨ab1, hab1, hab1_val⟩ := sponge_absorb8_vals platform w.salt
  obtain ⟨r1, hr1, hr1_can⟩ := perm_rounds_ok platform s1 ab1
  have hpm1 := I2.perm_rounds_model29 platform s1 ab1 r1 hr1 10 (by omega)
  obtain ⟨d, hd, hd_get⟩ := digest8_ok (r1[10]!)
  have hnd : note_digest_r w p 26#usize = ok d := by
    unfold note_digest_r schunk sclen sponge_digest_r block_digest_r perm
    rw [hpre26, bind_ok]
    simp only [show ¬ (26#usize = 0#usize) by decide,
               show ¬ (26#usize = 25#usize) by decide,
               show ¬ (26#usize = 1#usize) by decide,
               show ¬ (26#usize = 2#usize) by decide,
               show ¬ (26#usize = 3#usize) by decide,
               show ¬ (26#usize = 29#usize) by decide,
               show ¬ (26#usize = 32#usize) by decide, ↓reduceIte, bind_ok]
    rw [hab1, bind_ok, hr1, bind_ok, I2.idx_ok29 r1 10#usize (by decide), bind_ok]
    exact hd
  refine ⟨d, hnd, fun j hj => ?_⟩
  rw [hd_get j hj]
  refine ⟨?_, hr1_can 10 (by omega) j (by omega)⟩
  rw [hpm1 j (by omega), ← I2.permModel_eq_iter29 _ j (by omega)]
  unfold nulS2
  apply I2.permModel_modcongr29 _ _ _ j (by omega)
  intro k hk
  unfold I2.absIn25 I2.st25
  rw [hs1_val k hk, hab1_val k hk]
  by_cases hk8 : k < 8
  · rw [if_pos hk8, if_pos hk8, if_pos hk8, Nat.mod_mod]
  · rw [if_neg hk8, if_neg hk8]

/-- `CopyRecords.nullifier` and `format.pool_v1_nullifier` are both total on canonical inputs
and return the exact same digest. -/
theorem copy_records_nullifier_eq_fn (platform : I1.PlatformWord64)
    (arrayMap : StdArrayMapPure) (sliceChunks : StdSliceChunks)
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
  obtain ⟨nf, hnf_fn, hnf_val⟩ := pool_v1_nullifier_spec platform sliceChunks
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

#print axioms pool_v1_nullifier_spec
#print axioms copy_records_nullifier_eq_fn
end PTOP.R2L.Inhab2
end
