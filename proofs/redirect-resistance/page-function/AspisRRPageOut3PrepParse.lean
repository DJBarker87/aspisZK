import AspisRRPageOut3PrepProg

/-!
# AspisRRPageOut3PrepParse — `preparePackedParse` → `ViewMatchesPub` Bridge

Proves that whenever `rawSlice.val.map Asm.sourceByte = compactProofBytesOfPublication pub'`
and `CompactPrepRecordsOK pub'.records`, any `v : verifier.View` returned by
`preparePackedParse rawSlice = ok (.Ok v)` satisfies
`ViewMatchesPub x pub' (WrapDCore.publicOfPayment c.payment c.compiled) v`,
modulo the single proposed Class-B Rust stdlib row `StdChunksExact16EnumerateU8Row`
(`core::slice::<impl [u8]>::chunks_exact(16)` + `core::iter::Iterator::enumerate`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3PrepParse

open Classical
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Prelude PVSim.Causal
open PTOP PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Facts
open PTOP.R2L.Fix32Core PTOP.R2L.WrapDCore
open AspisRRPageOut3PrepProg

/-! ## 1. `CompactPrepRecordsOK` & Public Bytes Equality -/

/-- Record-length and high-half-zero invariants on `pub'.records` sufficient for
`preparePackedParse` on `compactProofBytesOfPublication pub'` to recover every field
required by `ViewMatchesPub`. -/
structure CompactPrepRecordsOK (records : List PublishedRecord8) : Prop where
  semHighZero : SemanticRowsHighZero records
  row27_len : (recordPayload records 27).length = 928
  row27_highZero : ∀ i : Nat, i < 29 → ∀ k : Nat, 16 ≤ k → k < 32 →
    (recordPayload records 27)[32 * i + k]! = ⟨0, by omega⟩
  row28_len : (recordPayload records 28).length = 32
  row29_len : (recordPayload records 29).length = 224
  row30_len : (recordPayload records 30).length = 256
  row31_len : (recordPayload records 31).length = 2048

theorem pubBytes_eq_of_compiledPayment
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (bvec : alloc.vec.Vec U8)
    (h : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (WrapDCore.publicOfPayment payment compiled) = ok (.Ok bvec)) :
    bvec.val.map Asm.sourceByte =
      (PTOP.R2L.Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes := by
  have hpub : WrapDCore.publicOfPayment payment compiled = I3.publicOf32 payment compiled := by
    cases payment <;> rfl
  rw [hpub] at h
  have hsb := PTOP.R2L.Compile.source_public_bytes (I3.publicOf32 payment compiled) bvec h
  rw [hsb]
  apply List.map_congr_left
  intro u _
  apply Fin.ext
  simp [Asm.sourceByte, PTOP.R2L.Compile.modelByte]

/-! ## 2. Exact Byte-Slice Layout of `compactProofBytesOfPublication` -/

private theorem compactValuesBytes_length_eq (bs : Bytes) (n : Nat) (hlen : bs.length = 32 * n) :
    (compactValuesBytes bs).length = 16 * n := by
  unfold compactValuesBytes
  rw [show bs.length / 32 = n by omega, List.length_flatMap]
  have hmap : (List.range n).map (fun i => ((bs.drop (32 * i)).take 16).length) =
      List.replicate n 16 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
        List.length_take, List.length_drop, hlen]
      have hi : i < n := by simpa using hi1
      omega
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

private theorem slice_append_mid {α : Type} (a b c : List α) (lo hi : Nat)
    (hlo : a.length = lo) (hhi : lo + b.length = hi) :
    ((a ++ b ++ c).drop lo).take (hi - lo) = b := by
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append, show lo - a.length = 0 by omega, List.drop_zero,
    List.take_append_of_le_length (by omega),
    show hi - lo = b.length by omega, List.take_length]

theorem compactProofBytes_slices (pub' : PVSim.Causal.Publication)
    (hrec : CompactPrepRecordsOK pub'.records) :
    let bs := compactProofBytesOfPublication pub'
    (bs.drop 16).take (7031 - 16) = compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records ∧
    (bs.drop 7031).take (7495 - 7031) = compactValuesBytes (recordPayload pub'.records 27) ∧
    (bs.drop 7495).take (7527 - 7495) = recordPayload pub'.records 28 ∧
    (bs.drop 7527).take (7751 - 7527) = recordPayload pub'.records 29 ∧
    (bs.drop 7751).take (7783 - 7751) = (recordPayload pub'.records 30).take 32 ∧
    (bs.drop 7783).take (8007 - 7783) = (recordPayload pub'.records 30).drop 32 ∧
    (bs.drop 8007).take (10055 - 8007) = recordPayload pub'.records 31 := by
  dsimp only
  have hmagic : compactMagicBytes.length = 8 := rfl
  have hvar : compactVariantBytes.length = 8 := rfl
  have hsem : (compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records).length = 7015 :=
    compactSemanticBytes_length pub'.roots.1 pub'.roots.2.1 pub'.records hrec.semHighZero
  have hy1 : (compactValuesBytes (recordPayload pub'.records 27)).length = 464 :=
    compactValuesBytes_length_eq (recordPayload pub'.records 27) 29 hrec.row27_len
  have h28 : (recordPayload pub'.records 28).length = 32 := hrec.row28_len
  have h29 : (recordPayload pub'.records 29).length = 224 := hrec.row29_len
  have h30 : (recordPayload pub'.records 30).length = 256 := hrec.row30_len
  have h31 : (recordPayload pub'.records 31).length = 2048 := hrec.row31_len
  have h30_split : recordPayload pub'.records 30 =
      (recordPayload pub'.records 30).take 32 ++ (recordPayload pub'.records 30).drop 32 :=
    (List.take_append_drop 32 _).symm
  have h30a : ((recordPayload pub'.records 30).take 32).length = 32 := by
    rw [List.length_take, h30]; rfl
  have h30b : ((recordPayload pub'.records 30).drop 32).length = 224 := by
    rw [List.length_drop, h30]
  unfold compactProofBytesOfPublication
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using
      slice_append_mid (compactMagicBytes ++ compactVariantBytes)
        (compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records) _ 16 7031
        (by simp [hmagic, hvar]) (by omega)
  · simpa only [List.append_assoc] using
      slice_append_mid (compactMagicBytes ++ compactVariantBytes ++
          compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records)
        (compactValuesBytes (recordPayload pub'.records 27)) _ 7031 7495
        (by simp [hmagic, hvar, hsem]) (by omega)
  · simpa only [List.append_assoc] using
      slice_append_mid (compactMagicBytes ++ compactVariantBytes ++
          compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records ++
          compactValuesBytes (recordPayload pub'.records 27))
        (recordPayload pub'.records 28) _ 7495 7527
        (by simp [hmagic, hvar, hsem, hy1]) (by omega)
  · simpa only [List.append_assoc] using
      slice_append_mid (compactMagicBytes ++ compactVariantBytes ++
          compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records ++
          compactValuesBytes (recordPayload pub'.records 27) ++
          recordPayload pub'.records 28)
        (recordPayload pub'.records 29) _ 7527 7751
        (by simp [hmagic, hvar, hsem, hy1, h28]) (by omega)
  · conv_lhs => rw [h30_split]
    simpa only [List.append_assoc] using
      slice_append_mid (compactMagicBytes ++ compactVariantBytes ++
          compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records ++
          compactValuesBytes (recordPayload pub'.records 27) ++
          recordPayload pub'.records 28 ++
          recordPayload pub'.records 29)
        ((recordPayload pub'.records 30).take 32) _ 7751 7783
        (by simp [hmagic, hvar, hsem, hy1, h28, h29]) (by omega)
  · conv_lhs => rw [h30_split]
    simpa only [List.append_assoc] using
      slice_append_mid (compactMagicBytes ++ compactVariantBytes ++
          compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records ++
          compactValuesBytes (recordPayload pub'.records 27) ++
          recordPayload pub'.records 28 ++
          recordPayload pub'.records 29 ++
          (recordPayload pub'.records 30).take 32)
        ((recordPayload pub'.records 30).drop 32) _ 7783 8007
        (by simp [hmagic, hvar, hsem, hy1, h28, h29, h30a]) (by omega)
  · simpa only [List.append_assoc] using
      slice_append_mid (compactMagicBytes ++ compactVariantBytes ++
          compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records ++
          compactValuesBytes (recordPayload pub'.records 27) ++
          recordPayload pub'.records 28 ++
          recordPayload pub'.records 29 ++
          recordPayload pub'.records 30)
        (recordPayload pub'.records 31) _ 8007 10055
        (by simp [hmagic, hvar, hsem, hy1, h28, h29, h30]) (by omega)

/-! ## 3. `WideExact.from_le_bytes` → `WideExact.to_le_bytes` Roundtrip -/

private theorem u32_le_from_le_bytes (b0 b1 b2 b3 : U8) :
    le (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3] rfl)).val 4 =
      [Asm.sourceByte b0, Asm.sourceByte b1, Asm.sourceByte b2, Asm.sourceByte b3] := by
  have hb0 : b0.val < 256 := b0.bv.isLt
  have hb1 : b1.val < 256 := b1.bv.isLt
  have hb2 : b2.val < 256 := b2.bv.isLt
  have hb3 : b3.val < 256 := b3.bv.isLt
  have hv := PTOP.R2L.Material.four_bytes_value b0 b1 b2 b3
  simp only [le, List.map, List.range, List.range.loop, hv]
  refine List.ext_getElem (by rfl) fun i hi1 _ => ?_
  have : i < 4 := hi1
  interval_cases i <;> apply Fin.ext <;> simp [Asm.sourceByte] <;> omega

private theorem wide_exact_from_limbs_eq (a0 a1 a2 a3 a4 a5 a6 a7 : U32)
    (we : aspis_core.field.wide_exact.WideExact)
    (h : aspis_core.field.wide_exact.WideExact.from_limbs
      (Array.make 8#usize [a0, a1, a2, a3, a4, a5, a6, a7] rfl) = ok (some we)) :
    wideExactLimb we 0 = a0 ∧ wideExactLimb we 1 = a1 ∧ wideExactLimb we 2 = a2 ∧
    wideExactLimb we 3 = a3 ∧ wideExactLimb we 4 = a4 ∧ wideExactLimb we 5 = a5 ∧
    wideExactLimb we 6 = a6 ∧ wideExactLimb we 7 = a7 := by
  unfold aspis_core.field.wide_exact.WideExact.from_limbs at h
  have hidx : ∀ (k : Usize) (hk : k.val < 8),
      (Array.make 8#usize [a0, a1, a2, a3, a4, a5, a6, a7] rfl).index_usize k =
        ok ([a0, a1, a2, a3, a4, a5, a6, a7][k.val]'hk) := fun k hk => by
    simp [Array.index_usize, hk]
  rw [hidx 0#usize (by decide), hidx 1#usize (by decide), hidx 2#usize (by decide),
    hidx 3#usize (by decide), hidx 4#usize (by decide), hidx 5#usize (by decide),
    hidx 6#usize (by decide), hidx 7#usize (by decide)] at h
  simp only [bind_tc_eq, bind_ok] at h
  repeat (split at h; · cases Result.ok_injective h)
  have hwe := Option.some.inj (Result.ok_injective h)
  subst hwe
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem slice_index_usize_ok_of_lt (s : Slice U8) (k : Usize) (hk : k.val < s.val.length) :
    s.index_usize k = ok (s.val[k.val]'hk) := by
  simp [Slice.index_usize, hk]

theorem wide_exact_from_to_le_bytes (s : Slice U8) (we : aspis_core.field.wide_exact.WideExact)
    (a1 : Array U8 32#usize)
    (hfrom : aspis_core.field.wide_exact.WideExact.from_le_bytes s = ok (some we))
    (hto : aspis_core.field.wide_exact.WideExact.to_le_bytes we = ok a1) :
    a1.val.map Asm.sourceByte = s.val.map Asm.sourceByte := by
  obtain ⟨bytes, hbytes, hbytes_map⟩ := wide_exact_to_le_bytes_eq platformWord_holds we
  rw [hbytes] at hto
  cases Result.ok_injective hto
  have hsb_eq : R2L.sourceByte = Asm.sourceByte := by
    funext u; apply Fin.ext; simp [R2L.sourceByte, Asm.sourceByte]
  rw [← hsb_eq, hbytes_map]
  unfold aspis_core.field.wide_exact.WideExact.from_le_bytes at hfrom
  dsimp only at hfrom
  split at hfrom
  · cases Result.ok_injective hfrom
  · rename_i hne
    have hlen : s.val.length = 32 := by
      have hbl : aspis_core.field.wide_exact.WideExact.BYTE_LEN.val = 32 := by
        unfold aspis_core.field.wide_exact.WideExact.BYTE_LEN; rfl
      have hne' : ¬ (s.len != aspis_core.field.wide_exact.WideExact.BYTE_LEN) := by
        intro h1; exact hne (by simpa using h1)
      have hlen' : s.val.length = aspis_core.field.wide_exact.WideExact.BYTE_LEN.val := by
        simpa [bne_iff_ne, Slice.len] using hne'
      rw [hbl] at hlen'
      exact hlen'
    have hlt32 : ∀ k : Usize, k.val < 32 → k.val < s.val.length := fun _ hk => by omega
    rw [slice_index_usize_ok_of_lt s 0#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 1#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 2#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 3#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 4#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 5#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 6#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 7#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 8#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 9#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 10#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 11#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 12#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 13#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 14#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 15#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 16#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 17#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 18#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 19#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 20#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 21#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 22#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 23#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 24#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 25#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 26#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 27#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 28#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 29#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 30#usize (hlt32 _ (by decide)),
      slice_index_usize_ok_of_lt s 31#usize (hlt32 _ (by decide))] at hfrom
    simp only [lift, bind_tc_eq, bind_ok] at hfrom
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := wide_exact_from_limbs_eq _ _ _ _ _ _ _ _ we hfrom
    rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      h0, h1, h2, h3, h4, h5, h6, h7, u32_le_from_le_bytes]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < 32 := by simp [hlen] at hi2; exact hi2
      interval_cases i <;> simp [hsb_eq]

/-! ## 4. `verifier.candidate.wide_view` Field Extraction -/

theorem wide_view_fields_of_compact (proof sem y1 : Slice U8) (v : verifier.View)
    (pub' : PVSim.Causal.Publication) (hrec : CompactPrepRecordsOK pub'.records)
    (hproof : proof.val.map Asm.sourceByte = compactProofBytesOfPublication pub')
    (hwv : verifier.candidate.wide_view proof sem y1 = ok (.Ok v)) :
    v.variant = transport.Variant.S2 ∧
    v.semantic = sem ∧
    v.y1 = y1 ∧
    (∀ a1, aspis_core.field.wide_exact.WideExact.to_le_bytes v.inactive = ok a1 →
      a1.val.map Asm.sourceByte = recordPayload pub'.records 28) ∧
    v.round0.val.map Asm.sourceByte = recordPayload pub'.records 29 ∧
    v.round0.val.length < 2 ^ 32 ∧
    (∃ fr, v.folded_root = some fr ∧
      fr.val.map Asm.sourceByte ++ v.round1.val.map Asm.sourceByte = recordPayload pub'.records 30 ∧
      fr.val.length + v.round1.val.length < 2 ^ 32) ∧
    v.final_message.val.map Asm.sourceByte = recordPayload pub'.records 31 ∧
    v.final_message.val.length < 2 ^ 32 := by
  obtain ⟨_, ⟨inact, hinact, hinactv⟩, ⟨r0, hr0, hr0v⟩,
    ⟨fr_off, hfr, hfrv⟩, ⟨r1, hr1, hr1v⟩, ⟨fin, hfin, hfinv⟩, ⟨op, hop, hopv⟩, _⟩ :=
    compact_all_offsets_exact platformWord_holds
  obtain ⟨_, _, h28, h29, h30a, h30b, h31⟩ := compactProofBytes_slices pub' hrec
  unfold verifier.candidate.wide_view at hwv
  rw [hinact, hr0] at hwv
  simp only [bind_tc_eq, bind_ok] at hwv
  obtain ⟨s_in, hs_in, hwv⟩ := res_bind_eq_ok hwv
  obtain ⟨opt_we, hwe, hwv⟩ := res_bind_eq_ok hwv
  cases opt_we with
  | none => simp at hwv
  | some we =>
    rw [hfr] at hwv; simp only [bind_ok] at hwv
    obtain ⟨s_r0, hs_r0, hwv⟩ := res_bind_eq_ok hwv
    rw [hr1] at hwv; simp only [bind_ok] at hwv
    obtain ⟨s_fr, hs_fr, hwv⟩ := res_bind_eq_ok hwv
    obtain ⟨r_fr, htry, hwv⟩ := res_bind_eq_ok hwv
    obtain ⟨fr_arr, hunw, hwv⟩ := res_bind_eq_ok hwv
    rw [hfin] at hwv; simp only [bind_ok] at hwv
    obtain ⟨s_r1, hs_r1, hwv⟩ := res_bind_eq_ok hwv
    rw [hop] at hwv; simp only [bind_ok] at hwv
    obtain ⟨s_fin, hs_fin, hwv⟩ := res_bind_eq_ok hwv
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hwv
    subst hwv
    have h_in_map : s_in.val.map Asm.sourceByte = recordPayload pub'.records 28 := by
      have hv := (slice_index_range_val proof s_in inact r0 hs_in).2.2
      rw [hv, List.slice, hinactv, hr0v, List.map_take, List.map_drop, hproof]; exact h28
    have h_r0_map : s_r0.val.map Asm.sourceByte = recordPayload pub'.records 29 := by
      have hv := (slice_index_range_val proof s_r0 r0 fr_off hs_r0).2.2
      rw [hv, List.slice, hr0v, hfrv, List.map_take, List.map_drop, hproof]; exact h29
    have h_fr_map : s_fr.val.map Asm.sourceByte = (recordPayload pub'.records 30).take 32 := by
      have hv := (slice_index_range_val proof s_fr fr_off r1 hs_fr).2.2
      rw [hv, List.slice, hfrv, hr1v, List.map_take, List.map_drop, hproof]; exact h30a
    have h_r1_map : s_r1.val.map Asm.sourceByte = (recordPayload pub'.records 30).drop 32 := by
      have hv := (slice_index_range_val proof s_r1 r1 fin hs_r1).2.2
      rw [hv, List.slice, hr1v, hfinv, List.map_take, List.map_drop, hproof]; exact h30b
    have h_fin_map : s_fin.val.map Asm.sourceByte = recordPayload pub'.records 31 := by
      have hv := (slice_index_range_val proof s_fin fin op hs_fin).2.2
      rw [hv, List.slice, hfinv, hopv, List.map_take, List.map_drop, hproof]; exact h31
    have hfr_eq : fr_arr.val = s_fr.val := by
      unfold core.array.TryFromSharedArraySlice.try_from at htry
      split at htry
      · have hr := Result.ok_injective htry; subst hr
        simp only [core.result.Result.unwrap] at hunw
        have ha := Result.ok_injective hunw; subst ha
        exact Array.from_val _ _
      · have hr := Result.ok_injective htry; subst hr
        simp [core.result.Result.unwrap] at hunw
    dsimp only
    refine ⟨rfl, rfl, rfl, ?_, h_r0_map, ?_, ?_, h_fin_map, ?_⟩
    · intro a1 ha1
      rw [wide_exact_from_to_le_bytes s_in we a1 hwe ha1, h_in_map]
    · have := congrArg List.length h_r0_map; simp [hrec.row29_len] at this; omega
    · refine ⟨fr_arr, rfl, ?_, ?_⟩
      · rw [hfr_eq, h_fr_map, h_r1_map, List.take_append_drop]
      · have h1 := congrArg List.length h_fr_map
        have h2 := congrArg List.length h_r1_map
        simp [hrec.row30_len] at h1 h2; rw [hfr_eq]; omega
    · have := congrArg List.length h_fin_map; simp [hrec.row31_len] at this; omega

/-! ## 5. Proposed Class-B Stdlib Row for `Slice::chunks_exact(16).enumerate()` & `expand_values` -/

/-- Proposed Class-B Rust stdlib contract for `core::slice::<impl [u8]>::chunks_exact(16)` +
`core::iter::Iterator::enumerate` (`Enumerate::next`), used by `ProverAspis.compact.expand_values`:
on any slice `encoded` of length `16 * n`, `chunks_exact(16).enumerate()` yields `(k, encoded[16k..16k+16))`
for `k = 0, ..., n - 1` and then `none`. -/
def StdChunksExact16EnumerateU8Row : Prop :=
  ∀ (encoded : Slice U8) (n : Nat), encoded.val.length = 16 * n →
    ∃ (ce : core.slice.iter.ChunksExact U8)
      (iters : Fin (n + 1) →
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8)),
      core.slice.Slice.chunks_exact encoded 16#usize = ok ce ∧
      core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorChunksExact U8) ce = ok (iters ⟨0, Nat.zero_lt_succ _⟩) ∧
      (∀ (k : Nat) (hk : k < n),
        ∃ (ku : Usize) (chunk : Slice U8),
          ku.val = k ∧
          chunk.val = (encoded.val.drop (16 * k)).take 16 ∧
          core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorChunksExact U8) (iters ⟨k, by omega⟩) =
            ok (some (ku, chunk), iters ⟨k + 1, by omega⟩)) ∧
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorChunksExact U8) (iters ⟨n, Nat.lt_succ_self _⟩) =
        ok (none, iters ⟨n, Nat.lt_succ_self _⟩)

private theorem listN_toList_fromList {α : Type} :
    ∀ l : List α, (Data.ListN.ListN.fromList l).toList = l
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (listN_toList_fromList xs)

private theorem toChunksExact_chunk_length_aux {α : Type} (n : Nat) (hn : 0 < n) :
    ∀ (m : Nat) (b : List α), b.length ≤ m → ∀ c ∈ (List.toChunksExact n hn b).1, c.length = n
  | 0, b, hlen, c, hc => by
    rw [List.toChunksExact] at hc
    have hlt : b.length < n := by omega
    simp only [hlt, ↓reduceDIte, List.not_mem_nil] at hc
  | m + 1, b, hlen, c, hc => by
    rw [List.toChunksExact] at hc
    by_cases hlt : b.length < n
    · simp only [hlt, ↓reduceDIte, List.not_mem_nil] at hc
    · simp only [hlt, ↓reduceDIte, List.mem_cons] at hc
      rcases hc with rfl | hc'
      · rw [List.length_take]; omega
      · exact toChunksExact_chunk_length_aux n hn m (b.drop n) (by simp; omega) c hc'

private theorem chunksExact_positions_local {α : Type} (n : Nat) (hn : 0 < n)
    (blocks : Nat) (b : List α) (hl : b.length = n * blocks) :
    List.toChunksExact n hn b =
      ((List.range blocks).map (fun j => (b.drop (n * j)).take n), []) := by
  induction blocks generalizing b with
  | zero =>
    have he : b = [] := by simpa using hl
    subst b
    rw [List.toChunksExact]
    simp only [List.length_nil, hn, ↓reduceDIte, List.range_zero, List.map_nil]
  | succ k ih =>
    rw [List.toChunksExact]
    have hge : ¬ b.length < n := by rw [hl, Nat.mul_succ]; omega
    simp only [hge, ↓reduceDIte]
    rw [ih (b.drop n) (by simp [hl, Nat.mul_succ])]
    simp [List.range_succ_eq_map, List.map_map, List.drop_drop, Nat.mul_succ,
      Nat.add_comm]

private def valueChunks_local (encoded : Slice U8) : core.slice.iter.ChunksExact U8 :=
  let p := List.toChunksExact 16 (by decide) encoded.val
  ⟨p.1.attach.map (fun c => Slice.from c.val (by
      have hh := toChunksExact_chunk_length_aux 16 (by decide) encoded.val.length encoded.val (le_refl _) c.val c.property
      rw [hh]
      scalar_tac)),
    Slice.from p.2 (by
      have := List.toChunksExact_remainder_length (by decide : 0 < 16) encoded.val
      have := encoded.property
      dsimp only [p]
      omega)⟩

/-- Discharge of `StdChunksExact16EnumerateU8Row` directly from `Aeneas.Std`
(`Slice.chunks_exact`, `Iterator.enumerate.trait_default`, `IteratorEnumerate.next`,
`IteratorChunksExact.next`). No library row is assumed. -/
theorem stdChunksExact16EnumerateU8Row_holds : StdChunksExact16EnumerateU8Row := by
  intro encoded n hl
  have hmax : encoded.val.length ≤ Usize.max := encoded.property
  have hlt_bits : encoded.val.length < 2 ^ UScalarTy.Usize.numBits := by
    simpa [Slice.len] using UScalar.hmax (Slice.len encoded)
  let ce : core.slice.iter.ChunksExact U8 := valueChunks_local encoded
  let uOf (i : Fin (n + 1)) : Usize := Usize.ofNatCore i.val (by omega)
  let iters : Fin (n + 1) → core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8) :=
    fun i => ⟨⟨ce.chunks.drop i.val, ce.remainder⟩, uOf i⟩
  have hpos := chunksExact_positions_local 16 (by decide) n encoded.val hl
  have hmap : ce.chunks.map Slice.val = (List.range n).map (fun j => (encoded.val.drop (16 * j)).take 16) := by
    simp only [ce, valueChunks_local, List.map_map, Function.comp_def]
    have hfrom : ∀ (c : { x // x ∈ (List.toChunksExact 16 (by decide) encoded.val).1 }) h,
        (Slice.from c.val h).val = c.val := fun _ _ => listN_toList_fromList _
    simp only [hfrom]
    rw [List.map_attach_eq_pmap, List.pmap_eq_map, hpos]
    simp
  have hlen : ce.chunks.length = n := by
    have := congrArg List.length hmap
    simpa using this
  refine ⟨ce, iters, ?_, ?_, ?_, ?_⟩
  · unfold core.slice.Slice.chunks_exact
    simp only [show (16#usize).val = 16 by rfl, show (16 : Nat) > 0 by decide, ↓reduceDIte]
    rfl
  · have h0 : uOf ⟨0, Nat.zero_lt_succ _⟩ = 0#usize := UScalar.eq_of_val_eq rfl
    simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, iters, List.drop_zero, h0]
  · intro k hk
    have hk_lt : k < ce.chunks.length := by rw [hlen]; exact hk
    let chunk := ce.chunks[k]'hk_lt
    refine ⟨uOf ⟨k, by omega⟩, chunk, rfl, ?_, ?_⟩
    · have hget := congrArg (fun l => l[k]!) hmap
      simp only [getElem!_pos, List.length_map, hlen, hk, List.length_range,
        List.getElem_map, List.getElem_range] at hget
      exact hget
    · have hdrop : ce.chunks.drop k = chunk :: ce.chunks.drop (k + 1) :=
        List.drop_eq_getElem_cons hk_lt
      have hadd_spec := Usize.add_spec (x := uOf ⟨k, by omega⟩) (y := 1#usize) (by
        change k + 1 ≤ Usize.max; omega)
      have hk1_eq : (uOf ⟨k, by omega⟩ + 1#usize : Aeneas.Std.Result Usize) = ok (uOf ⟨k + 1, by omega⟩) := by
        cases hxy : (uOf ⟨k, by omega⟩ + 1#usize : Aeneas.Std.Result Usize) with
        | ret k1 =>
          rw [hxy] at hadd_spec
          have hk1_u : k1 = uOf ⟨k + 1, by omega⟩ := by
            apply UScalar.eq_of_val_eq
            simpa [uOf, UScalar.ofNatCore_val_eq] using hadd_spec
          rw [hk1_u]
        | vis _ _ => rw [hxy] at hadd_spec; simp at hadd_spec
        | div => rw [hxy] at hadd_spec; simp at hadd_spec
      simp [iters, hdrop, core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorChunksExact.next, hk1_eq]
  · have hdrop_n : ce.chunks.drop n = [] := List.drop_eq_nil_of_le (by rw [hlen])
    simp [iters, hdrop_n, core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorChunksExact.next]

private theorem mapM_with_length_const {α β : Type} (f : α → Result β) (b : β)
    (hf : ∀ x, f x = ok b) :
    ∀ l : List α, List.mapM_with_length f l = ok ⟨List.replicate l.length b, by simp⟩
  | [] => rfl
  | x :: xs => by
    simp only [List.mapM_with_length, hf x, mapM_with_length_const f b hf xs, bind_tc_eq, bind_ok, pure,
      List.length_cons, List.replicate_succ]

private theorem expand_values_loop_spec
    (encoded : Slice U8) (n : Nat) (bs : Bytes)
    (hbs_len : bs.length = 32 * n)
    (hzero : ∀ i < n, ∀ j, 16 ≤ j → j < 32 → bs[32 * i + j]! = ⟨0, by omega⟩)
    (henc : encoded.val.map Asm.sourceByte = compactValuesBytes bs)
    (iters : Fin (n + 1) → core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8))
    (hnext : ∀ (k : Nat) (hk : k < n),
      ∃ (ku : Usize) (chunk : Slice U8),
        ku.val = k ∧
        chunk.val = (encoded.val.drop (16 * k)).take 16 ∧
        core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorChunksExact U8) (iters ⟨k, by omega⟩) =
          ok (some (ku, chunk), iters ⟨k + 1, by omega⟩))
    (hdone : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorChunksExact U8) (iters ⟨n, Nat.lt_succ_self _⟩) =
      ok (none, iters ⟨n, Nat.lt_succ_self _⟩))
    (hn_lt : 32 * n < 2 ^ 32) :
    ∀ (rem k : Nat) (hk : k + rem = n) (cur out1 : Slice U8),
      cur.val.length = 32 * n →
      (∀ idx < 32 * k, Asm.sourceByte (cur.val[idx]!) = bs[idx]!) →
      compact.expand_values_loop (iters ⟨k, by omega⟩) cur = ok out1 →
      out1.val.length = 32 * n ∧ out1.val.map Asm.sourceByte = bs := by
  intro rem
  induction rem with
  | zero =>
    intro k hk cur out1 hcur_len hpref hloop
    have hkn : k = n := by omega
    subst hkn
    unfold compact.expand_values_loop at hloop
    rw [loop.eq_def] at hloop
    obtain ⟨cf_loop, hbody, hloop⟩ := res_bind_eq_ok hloop
    dsimp only [compact.expand_values_loop.body] at hbody
    rw [hdone] at hbody
    simp only [bind_ok] at hbody
    change ok (ControlFlow.done cur) = ok cf_loop at hbody
    cases Result.ok_injective hbody
    simp only [Result.ok.injEq] at hloop
    rcases hloop with rfl
    refine ⟨hcur_len, List.ext_getElem (by simp [hcur_len, hbs_len]) fun idx hi1 hi2 => ?_⟩
    simp only [List.getElem_map]
    have hidx : idx < 32 * k := by simp [hcur_len] at hi1; exact hi1
    have h1 := hpref idx hidx
    simpa [getElem!_pos, hcur_len, hbs_len, hidx] using h1
  | succ rem ih =>
    intro k hk cur out1 hcur_len hpref hloop
    obtain ⟨ku, chunk, hku, hchunk, hstep⟩ := hnext k (by omega)
    unfold compact.expand_values_loop at hloop
    rw [loop.eq_def] at hloop
    obtain ⟨cf_loop, hbody, hloop⟩ := res_bind_eq_ok hloop
    dsimp only [compact.expand_values_loop.body] at hbody
    rw [hstep] at hbody
    simp only [bind_ok, lift] at hbody
    have h32v : (32#usize).val = 32 := rfl
    have h32k : (Usize.wrapping_mul 32#usize ku).val = 32 * k :=
      (usize_mul_val_pub platformWord_holds 32#usize ku (by rw [h32v, hku]; omega)).trans (by rw [h32v, hku])
    have h32k32 : ((Usize.wrapping_mul 32#usize ku).wrapping_add 32#usize).val = 32 * k + 32 :=
      (usize_add_val_pub platformWord_holds _ 32#usize (by rw [h32k, h32v]; omega)).trans (by rw [h32k, h32v])
    obtain ⟨⟨o1, back0⟩, him0, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨⟨s0, back1⟩, him1, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨s1, hcopy, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨⟨s2, back2⟩, him2, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨s3, hfill, hbody⟩ := res_bind_eq_ok hbody
    simp only [Result.ok.injEq] at hbody
    subst hbody
    -- Compute the updated slice `out_next := back0 (back2 s3)`
    have ho1_eq : o1.val = cur.val.slice (32 * k) (32 * k + 32) ∧
        ∀ x : Slice U8, (back0 x).val = cur.val.setSlice! (32 * k) x.val := by
      simp only [core.slice.index.Slice.index_mut,
        core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at him0
      split at him0
      · simp only [bind_tc_eq, bind_ok, pure, Result.ok.injEq, Prod.mk.injEq] at him0
        rcases him0 with ⟨rfl, rfl⟩
        exact ⟨by simp [h32k, h32k32], fun x => by simp [h32k]⟩
      · simp at him0
    have ho1_len : o1.val.length = 32 := by
      rw [ho1_eq.1, List.slice, List.length_take, List.length_drop, hcur_len]; omega
    have hs1_eq : s1 = chunk := (slice_copy_from_slice_val s0 chunk s1 hcopy).2
    have hchunk_len : chunk.val.length = 16 := by
      have henc_len : encoded.val.length = 16 * n := by
        have := congrArg List.length henc
        rw [List.length_map, compactValuesBytes_length_eq bs n hbs_len] at this
        exact this
      rw [hchunk, List.length_take, List.length_drop, henc_len]; omega
    have ho2_eq : (back1 s1).val = chunk.val ++ o1.val.drop 16 := by
      simp only [core.slice.index.Slice.index_mut,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at him1
      split at him1
      · simp only [bind_tc_eq, bind_ok, pure, Result.ok.injEq, Prod.mk.injEq] at him1
        rcases him1 with ⟨_, rfl⟩
        simp [hs1_eq, list_setSlice_of_le, ho1_len, hchunk_len]
      · simp at him1
    have ho2_len : (back1 s1).val.length = 32 := by
      rw [ho2_eq, List.length_append, hchunk_len, List.length_drop, ho1_len]
    have hs2_eq : s2.val = o1.val.drop 16 ∧
        ∀ x : Slice U8, (back2 x).val = (back1 s1).val.setSlice! 16 x.val := by
      simp only [core.slice.index.Slice.index_mut,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at him2
      split at him2
      · simp only [bind_tc_eq, bind_ok, pure, Result.ok.injEq, Prod.mk.injEq] at him2
        rcases him2 with ⟨rfl, rfl⟩
        exact ⟨by simp [Slice.drop, ho2_eq, hchunk_len], fun x => by simp⟩
      · simp at him2
    have hs3_eq : s3.val = List.replicate 16 0#u8 := by
      unfold core.slice.Slice.fill at hfill
      simp only [core.clone.CloneU8, core.clone.Clone.clone] at hfill
      have hcl : ∀ _ : U8, liftFun1 core.clone.impls.CloneU8.clone 0#u8 = ok 0#u8 := fun _ => rfl
      rw [mapM_with_length_const _ 0#u8 hcl s2.val] at hfill
      simp only [bind_tc_eq, bind_ok, Result.ok.injEq] at hfill
      have hl : s2.val.length = 16 := by rw [hs2_eq.1, List.length_drop, ho1_len]
      rw [← hfill]
      exact (listN_toList_fromList _).trans (by rw [hl])
    have ho3_eq : (back2 s3).val = chunk.val ++ List.replicate 16 0#u8 := by
      rw [hs2_eq.2 s3, list_setSlice_of_le _ _ 16 (by rw [hs3_eq, List.length_replicate, ho2_len]),
        ho2_eq, hs3_eq, List.take_append_of_le_length (by omega),
        show 16 = chunk.val.length by omega, List.take_length,
        List.drop_eq_nil_of_le (by rw [List.length_append, List.length_drop, ho1_len, List.length_replicate]; omega),
        List.append_nil]
    have ho3_len : (back2 s3).val.length = 32 := by
      rw [ho3_eq, List.length_append, hchunk_len, List.length_replicate]
    have hnext_val : (back0 (back2 s3)).val =
        cur.val.take (32 * k) ++ (chunk.val ++ List.replicate 16 0#u8) ++ cur.val.drop (32 * k + 32) := by
      rw [ho1_eq.2, list_setSlice_of_le _ _ (32 * k) (by rw [ho3_len, hcur_len]; omega),
        ho3_eq, List.length_append, hchunk_len, List.length_replicate]
    have hnext_len : (back0 (back2 s3)).val.length = 32 * n := by
      rw [hnext_val, List.length_append, List.length_append, List.length_take,
        List.length_append, hchunk_len, List.length_replicate, List.length_drop, hcur_len]
      omega
    have hchunk_map : chunk.val.map Asm.sourceByte = (bs.drop (32 * k)).take 16 := by
      rw [hchunk, List.map_take, List.map_drop, henc]
      unfold compactValuesBytes
      rw [show bs.length / 32 = n by omega]
      have hsplit : List.range n = List.range k ++ [k] ++ (List.range (n - k - 1)).map (· + (k + 1)) := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          simp only [List.getElem_range]
          by_cases h1 : i < k
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
            simp [h1]
          · by_cases h2 : i = k
            · subst h2
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp [show i - (k + 1) + (k + 1) = i by omega]
      rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hpre_len : ((List.range k).flatMap (fun i => (bs.drop (32 * i)).take 16)).length = 16 * k := by
        rw [List.length_flatMap]
        have hm : (List.range k).map (fun i => ((bs.drop (32 * i)).take 16).length) = List.replicate k 16 := by
          apply List.ext_getElem (by simp) fun i hi1 _ => by
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
              List.length_take, List.length_drop, hbs_len]
            have : i < k := by simpa using hi1
            omega
        rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      have hmid_len : ((bs.drop (32 * k)).take 16).length = 16 := by
        rw [List.length_take, List.length_drop, hbs_len]; omega
      have hres := slice_append_mid
        ((List.range k).flatMap (fun i => (bs.drop (32 * i)).take 16))
        ((bs.drop (32 * k)).take 16)
        (((List.range (n - k - 1)).map (· + (k + 1))).flatMap (fun i => (bs.drop (32 * i)).take 16))
        (16 * k) (16 * k + 16) hpre_len (by rw [hmid_len])
      simpa only [Nat.add_sub_cancel_left] using hres
    refine ih (k + 1) (by omega) (back0 (back2 s3)) out1 hnext_len ?_ hloop
    intro idx hidx
    have hidx_lt : idx < (back0 (back2 s3)).val.length := by rw [hnext_len]; omega
    rw [getElem!_pos _ idx hidx_lt]
    by_cases hlt : idx < 32 * k
    · have hcur_lt : idx < cur.val.length := by rw [hcur_len]; omega
      have hget : (back0 (back2 s3)).val[idx]'hidx_lt = cur.val[idx]'hcur_lt := by
        simp only [hnext_val]
        rw [List.getElem_append_left (by simp [hcur_len]; omega),
          List.getElem_append_left (by simp [hcur_len]; omega), List.getElem_take]
      rw [hget]
      simpa [getElem!_pos, hcur_lt] using hpref idx hlt
    · have hj_lt : idx - 32 * k < 32 := by omega
      have hget : (back0 (back2 s3)).val[idx]'hidx_lt =
          (chunk.val ++ List.replicate 16 0#u8)[idx - 32 * k]'(by rw [List.length_append, hchunk_len, List.length_replicate]; exact hj_lt) := by
        simp only [hnext_val]
        rw [List.getElem_append_left (by simp [hcur_len, hchunk_len]; omega),
          List.getElem_append_right (by simp [hcur_len]; omega)]
        congr 1
        simp [hcur_len]; omega
      rw [hget]
      by_cases hj16 : idx - 32 * k < 16
      · rw [List.getElem_append_left (by omega)]
        have hcm := congrArg (fun l => l[idx - 32 * k]!) hchunk_map
        simp only [getElem!_pos, List.length_map, hchunk_len, hj16, List.getElem_map,
          List.length_take, List.length_drop, hbs_len, show min 16 (32 * n - 32 * k) = 16 by omega,
          List.getElem_take, List.getElem_drop, show 32 * k + (idx - 32 * k) = idx by omega] at hcm
        rw [hcm, getElem!_pos _ idx (by omega)]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]
        have hz := hzero k (by omega) (idx - 32 * k) (by omega) hj_lt
        rw [show 32 * k + (idx - 32 * k) = idx by omega] at hz
        rw [hz]
        rfl

theorem expand_values_spec
    (encoded out out1 : Slice U8) (n : Nat) (bs : Bytes)
    (hbs_len : bs.length = 32 * n)
    (hzero : ∀ i < n, ∀ j, 16 ≤ j → j < 32 → bs[32 * i + j]! = ⟨0, by omega⟩)
    (henc : encoded.val.map Asm.sourceByte = compactValuesBytes bs)
    (hn_lt : 32 * n < 2 ^ 32)
    (hexp : compact.expand_values encoded out = ok (.Ok (), out1)) :
    out.val.length = 32 * n ∧ out1.val.length = 32 * n ∧ out1.val.map Asm.sourceByte = bs := by
  have henc_len : encoded.val.length = 16 * n := by
    have := congrArg List.length henc
    rw [List.length_map, compactValuesBytes_length_eq bs n hbs_len] at this
    exact this
  obtain ⟨ce, iters, hce_ok, henum_ok, hnext, hdone⟩ :=
    stdChunksExact16EnumerateU8Row_holds encoded n henc_len
  unfold compact.expand_values at hexp
  obtain ⟨rem16, hrem16, hexp⟩ := res_bind_eq_ok hexp
  split at hexp
  · cases Result.ok_injective hexp
  · obtain ⟨mul2, hmul2, hexp⟩ := res_bind_eq_ok hexp
    split at hexp
    · cases Result.ok_injective hexp
    · rename_i hne_out
      have hout_len : out.val.length = 32 * n := by
        have hmul2v : mul2.val = 32 * n := by
          simp only [lift, Result.ok.injEq] at hmul2
          subst hmul2
          have h2v : (2#usize).val = 2 := rfl
          have hlen_enc : encoded.len.val = 16 * n := by simpa [Slice.len] using henc_len
          exact (usize_mul_val_pub platformWord_holds 2#usize encoded.len
            (by rw [h2v, hlen_enc]; omega)).trans (by rw [h2v, hlen_enc]; omega)
        have hne' : ¬ (out.len != mul2) := fun h1 => hne_out (by simpa using h1)
        have hlen' : out.val.length = mul2.val := by
          simpa [bne_iff_ne, Slice.len] using hne'
        rw [hmul2v] at hlen'
        exact hlen'
      rw [hce_ok] at hexp; simp only [bind_tc_eq, bind_ok] at hexp
      rw [henum_ok] at hexp; simp only [bind_tc_eq, bind_ok] at hexp
      obtain ⟨out', hloop, hexp⟩ := res_bind_eq_ok hexp
      simp only [Result.ok.injEq, Prod.mk.injEq] at hexp
      rcases hexp with ⟨_, rfl⟩
      exact ⟨hout_len, expand_values_loop_spec encoded n bs hbs_len hzero henc iters hnext hdone hn_lt
        n 0 (Nat.zero_add n) out out' hout_len (fun _ h => absurd h (Nat.not_lt_zero _)) hloop⟩

/-! ## 6. `compact.expand_semantic` Specification -/

private def compact_row_len_nat (k : Nat) : Nat :=
  if 14 ≤ k then 5 + 16 * (semanticRowSize k / 32) else 5 + semanticRowSize k

private def compact_row_offset (r : Nat) : Nat :=
  32 + ((List.range r).map compact_row_len_nat).sum

private def logical_row_offset (r : Nat) : Nat :=
  32 + ((List.range r).map (fun k => 5 + semanticRowSize k)).sum

private theorem compact_row_offset_27 : compact_row_offset 27 = 7015 := by decide
private theorem logical_row_offset_27 : logical_row_offset 27 = 13831 := by decide

private theorem compact_row_offset_succ (r : Nat) :
    compact_row_offset (r + 1) = compact_row_offset r + compact_row_len_nat r := by
  simp [compact_row_offset, List.range_succ, Nat.add_assoc]

private theorem logical_row_offset_succ (r : Nat) :
    logical_row_offset (r + 1) = logical_row_offset r + (5 + semanticRowSize r) := by
  simp [logical_row_offset, List.range_succ, Nat.add_assoc]

private theorem u8_lt_256_of_le27 (r : Nat) (hr : r ≤ 27) : r < 2 ^ UScalarTy.U8.numBits := by
  change r < 2 ^ 8; omega

private theorem u8_eq_iff (a b : U8) : a = b ↔ a.val = b.val :=
  ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private theorem u8_le_iff (a b : U8) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
private theorem u8_ge_iff (a b : U8) : a ≥ b ↔ a.val ≥ b.val := Iff.rfl

private theorem row_shape_u8_eq (u : U8) (hu : u.val < 27) :
    ∃ tag size, r1_wire.row_shape u = ok (some (tag, size)) ∧ size.val = semanticRowSize u.val := by
  have hmax := usize_max_eq64 platformWord_holds
  have hclaims : r1_wire.CLAIMS = ok 87#usize := by
    unfold r1_wire.CLAIMS r1_wire.POINTS r1_wire.LANES
    have h3 : (3#usize).val = 3 := rfl
    have h29 : (29#usize).val = 29 := rfl
    have h87 : (87#usize).val = 87 := rfl
    obtain ⟨x, hx, hxv⟩ := usize_mul_ok_pub platformWord_holds 3#usize 29#usize (by rw [h3, h29]; omega)
    rw [hx]; congr 1; apply UScalar.eq_of_val_eq; rw [hxv, h3, h29, h87]
  have h28v : (28#usize).val = 28 := rfl
  have h29v : r1_wire.LANES.val = 29 := by unfold r1_wire.LANES; rfl
  have h32v : (32#usize).val = 32 := rfl
  have h87v : (87#usize).val = 87 := rfl
  have h28_32v : (Usize.wrapping_mul 28#usize 32#usize).val = 896 :=
    (usize_mul_val_pub platformWord_holds 28#usize 32#usize (by rw [h28v, h32v]; omega)).trans (by rw [h28v, h32v])
  have h116v : (Usize.wrapping_add 87#usize r1_wire.LANES).val = 116 :=
    (usize_add_val_pub platformWord_holds 87#usize r1_wire.LANES (by rw [h87v, h29v]; omega)).trans (by rw [h87v, h29v])
  have h116_32v : (Usize.wrapping_mul (Usize.wrapping_add 87#usize r1_wire.LANES) 32#usize).val = 3712 :=
    (usize_mul_val_pub platformWord_holds _ 32#usize (by rw [h116v, h32v]; omega)).trans (by rw [h116v, h32v])
  have h29_32v : (Usize.wrapping_mul r1_wire.LANES 32#usize).val = 928 :=
    (usize_mul_val_pub platformWord_holds r1_wire.LANES 32#usize (by rw [h29v, h32v]; omega)).trans (by rw [h29v, h32v])
  unfold r1_wire.row_shape
  split
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
  · simp only [hclaims, bind_tc_eq, bind_ok, lift]
    exact ⟨_, _, rfl, by rw [h116_32v]; rfl⟩
  · simp only [bind_tc_eq, bind_ok, lift]
    exact ⟨_, _, rfl, by rw [h29_32v]; rfl⟩
  · have h0u : (0#8#uscalar : U8).val = 0 := rfl
    have h1u : (1#8#uscalar : U8).val = 1 := rfl
    have h2u : (2#8#uscalar : U8).val = 2 := rfl
    have h3u : (3#u8).val = 3 := rfl
    have h3s : (3#8#uscalar : U8).val = 3 := rfl
    have h13u : (13#u8).val = 13 := rfl
    have h13s : (13#8#uscalar : U8).val = 13 := rfl
    have h14u : (14#8#uscalar : U8).val = 14 := rfl
    have h15u : (15#u8).val = 15 := rfl
    have h15s : (15#8#uscalar : U8).val = 15 := rfl
    have h24u : (24#u8).val = 24 := rfl
    have h24s : (24#8#uscalar : U8).val = 24 := rfl
    have h25u : (25#8#uscalar : U8).val = 25 := rfl
    have h26u : (26#8#uscalar : U8).val = 26 := rfl
    split_ifs
    all_goals
      try simp only [bind_tc_eq, bind_ok, lift]
      first
      | exact ⟨_, _, rfl, by
          have hkv : u.val < 27 := hu
          simp only [u8_eq_iff, u8_le_iff, u8_ge_iff, Bool.and_eq_true, decide_eq_true_eq,
            h0u, h1u, h2u, h3u, h3s, h13u, h13s, h14u, h15u, h15s, h24u, h24s, h25u, h26u] at *
          generalize hk : u.val = k at *
          interval_cases k <;> first | rfl | exact h28_32v | omega⟩
      | (exfalso
         clear hmax hclaims h28v h29v h32v h87v h28_32v h116v h116_32v h29_32v
         have hbv_val : ∀ (n : Nat), (UScalar.mk (BitVec.ofNat 8 n) : U8).val = n % 256 := fun _ => rfl
         have h256 : 2 ^ UScalarTy.U8.numBits = 256 := rfl
         rcases u with ⟨bv⟩
         have hbv : bv.toNat < 27 := hu
         have hbv_eq : bv = BitVec.ofNat 8 bv.toNat := by simp
         generalize hk : bv.toNat = k at hbv hbv_eq
         subst hbv_eq
         interval_cases k <;>
           first
           | contradiction
           | (simp only [u8_le_iff, u8_ge_iff, hbv_val, h3u, h13u, h15u, h24u] at *; omega))

private theorem row_shape_size_eq (r : Nat) (hr : r < 27) :
    ∃ tag size, r1_wire.row_shape (U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))) =
      ok (some (tag, size)) ∧ size.val = semanticRowSize r := by
  have hval : (U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))).val = r := U8.ofNatCore_val_eq _
  simpa [hval] using row_shape_u8_eq (U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))) (by omega)

private theorem compact_row_eq (r : Nat) (hr : r < 27) :
    compact.compact_row (U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))) =
      ok (decide (14 ≤ r)) := by
  unfold compact.compact_row
  interval_cases r <;> rfl

private theorem semantic_row_framed_len_local (c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) (r : Nat) (hr : r < 27) :
    let p := semanticPayloadOf c2Root records r
    (framed4 p.1 p.2).length = 5 + semanticRowSize r := by
  dsimp only [framed4]
  simp only [List.length_append, List.length_cons, List.length_nil, le, List.length_map, List.length_range]
  have hp2 : (semanticPayloadOf c2Root records r).2.length = semanticRowSize r := by
    by_cases h2 : r = 2
    · subst h2; simp [semanticPayloadOf, semanticRowSize, bytes]
    · by_cases h14 : 14 ≤ r
      · have hle : 14 ≤ r ∧ r ≤ 26 := ⟨h14, by omega⟩
        simp only [semanticPayloadOf, h2, ↓reduceIte, hle]
        exact (hhigh r h14 (by omega)).1
      · have hnot : ¬ (14 ≤ r ∧ r ≤ 26) := fun h => h14 h.1
        simp only [semanticPayloadOf, h2, ↓reduceIte, hnot, semanticRowSize]
        simp only [List.length_nil]
        split_ifs <;> omega
  omega

private theorem compact_row_chunk_len_local (c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) (r : Nat) (hr : r < 27) :
    (let p := semanticPayloadOf c2Root records r
     if 14 ≤ r then [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2
     else framed4 p.1 p.2).length = compact_row_len_nat r := by
  by_cases h14 : 14 ≤ r
  · simp only [h14, ↓reduceIte, compact_row_len_nat, List.length_append, List.length_cons,
      List.length_nil, le, List.length_map, List.length_range]
    have hp2 : (semanticPayloadOf c2Root records r).2 = recordPayload records r := by
      have h2 : r ≠ 2 := by omega
      have hle : 14 ≤ r ∧ r ≤ 26 := ⟨h14, by omega⟩
      simp [semanticPayloadOf, h2, hle]
    rw [hp2]
    have hlen := (hhigh r h14 (by omega)).1
    have hdiv : semanticRowSize r = 32 * (semanticRowSize r / 32) := by
      unfold semanticRowSize; split_ifs <;> omega
    have hc := compactValuesBytes_length_eq (recordPayload records r) (semanticRowSize r / 32)
      (by omega)
    omega
  · simp only [h14, ↓reduceIte, compact_row_len_nat]
    exact semantic_row_framed_len_local c2Root records hhigh r hr

private theorem rebuildSemanticBytes_len (c1Root c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) :
    (rebuildSemanticBytes c1Root c2Root records).length = 13831 := by
  unfold rebuildSemanticBytes
  rw [List.length_append, show (bytes c1Root).length = 32 from by simp [bytes], List.length_flatMap]
  have hm : (List.range 27).map (fun r => (let p := semanticPayloadOf c2Root records r; framed4 p.1 p.2).length) =
      (List.range 27).map (fun r => 5 + semanticRowSize r) :=
    List.map_congr_left fun r hr => semantic_row_framed_len_local c2Root records hhigh r (List.mem_range.mp hr)
  rw [hm]
  exact logical_row_offset_27

private theorem range_27_split (r : Nat) (hr : r < 27) :
    List.range 27 = List.range r ++ [r] ++ (List.range (27 - r - 1)).map (· + (r + 1)) := by
  apply List.ext_getElem (by simp; omega) fun i hi1 _ => by
    simp only [List.getElem_range]
    by_cases h1 : i < r
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp [h1]
    · by_cases h2 : i = r
      · subst h2; rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range, List.length_append, List.length_range,
          List.length_singleton]
        omega

private theorem compactSemanticBytes_row_slice (c1Root c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) (r : Nat) (hr : r < 27) :
    ((compactSemanticBytes c1Root c2Root records).drop (compact_row_offset r)).take (compact_row_len_nat r) =
      let p := semanticPayloadOf c2Root records r
      if 14 ≤ r then [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2
      else framed4 p.1 p.2 := by
  unfold compactSemanticBytes
  rw [range_27_split r hr, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, ← List.append_assoc]
  have hpre_len : (bytes c1Root ++ (List.range r).flatMap (fun k =>
      let p := semanticPayloadOf c2Root records k
      if 14 ≤ k then [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2 else framed4 p.1 p.2)).length =
      compact_row_offset r := by
    rw [List.length_append, show (bytes c1Root).length = 32 from by simp [bytes], List.length_flatMap]
    unfold compact_row_offset
    congr 2
    exact List.map_congr_left fun k hk =>
      compact_row_chunk_len_local c2Root records hhigh k (by have := List.mem_range.mp hk; omega)
  have hmid_len := compact_row_chunk_len_local c2Root records hhigh r hr
  have hres := slice_append_mid
    (bytes c1Root ++ (List.range r).flatMap (fun k =>
      let p := semanticPayloadOf c2Root records k
      if 14 ≤ k then [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2 else framed4 p.1 p.2))
    (let p := semanticPayloadOf c2Root records r
      if 14 ≤ r then [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2 else framed4 p.1 p.2)
    (((List.range (27 - r - 1)).map (· + (r + 1))).flatMap (fun k =>
      let p := semanticPayloadOf c2Root records k
      if 14 ≤ k then [p.1] ++ le p.2.length 4 ++ compactValuesBytes p.2 else framed4 p.1 p.2))
    (compact_row_offset r) (compact_row_offset r + compact_row_len_nat r)
    hpre_len (by rw [hmid_len])
  simpa only [Nat.add_sub_cancel_left, List.append_assoc] using hres

private theorem rebuildSemanticBytes_row_slice (c1Root c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records) (r : Nat) (hr : r < 27) :
    ((rebuildSemanticBytes c1Root c2Root records).drop (logical_row_offset r)).take (5 + semanticRowSize r) =
      let p := semanticPayloadOf c2Root records r
      framed4 p.1 p.2 := by
  unfold rebuildSemanticBytes
  rw [range_27_split r hr, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, ← List.append_assoc]
  have hpre_len : (bytes c1Root ++ (List.range r).flatMap (fun k =>
      let p := semanticPayloadOf c2Root records k
      framed4 p.1 p.2)).length = logical_row_offset r := by
    rw [List.length_append, show (bytes c1Root).length = 32 from by simp [bytes], List.length_flatMap]
    unfold logical_row_offset
    congr 2
    exact List.map_congr_left fun k hk =>
      semantic_row_framed_len_local c2Root records hhigh k (by have := List.mem_range.mp hk; omega)
  have hmid_len := semantic_row_framed_len_local c2Root records hhigh r hr
  have hres := slice_append_mid
    (bytes c1Root ++ (List.range r).flatMap (fun k =>
      let p := semanticPayloadOf c2Root records k; framed4 p.1 p.2))
    (let p := semanticPayloadOf c2Root records r; framed4 p.1 p.2)
    (((List.range (27 - r - 1)).map (· + (r + 1))).flatMap (fun k =>
      let p := semanticPayloadOf c2Root records k; framed4 p.1 p.2))
    (logical_row_offset r) (logical_row_offset r + (5 + semanticRowSize r))
    hpre_len (by rw [hmid_len])
  simpa only [Nat.add_sub_cancel_left, List.append_assoc] using hres

private theorem step_u8_next_lt27_local (r : Nat) (hr : r < 27) :
    core.iter.range.IteratorRange.next core.iter.range.StepU8
      { start := U8.ofNatCore r (u8_lt_256_of_le27 r (by omega)),
        «end» := compact.SEMANTIC_ROWS } =
      ok (some (U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))),
          { start := U8.ofNatCore (r + 1) (u8_lt_256_of_le27 (r + 1) (by omega)),
            «end» := compact.SEMANTIC_ROWS }) := by
  have h1v : (1#usize).val = 1 := rfl
  have hrval : (U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))).val = r := U8.ofNatCore_val_eq _
  have hadd : (U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))).val + (1#usize).val ≤ UScalar.max .U8 := by
    rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq, hrval, h1v]; omega
  have h27 : (27#u8).val = 27 := rfl
  have hcmp : (decide ((U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))).val < (27#u8).val)) = true :=
    decide_eq_true (by rw [hrval, h27]; exact hr)
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU8 core.iter.range.UScalarStep
    core.iter.range.UScalarStep.forward_checked core.cmp.PartialOrdU8
    core.cmp.impls.PartialOrdU8.lt core.clone.CloneU8 compact.SEMANTIC_ROWS
  simp only [bind_ok, hcmp, ↓reduceIte, hadd, ↓reduceDIte]
  congr 1

private theorem step_u8_next_eq27_local :
    core.iter.range.IteratorRange.next core.iter.range.StepU8
      { start := U8.ofNatCore 27 (u8_lt_256_of_le27 27 (le_refl _)),
        «end» := compact.SEMANTIC_ROWS } =
      ok (none, { start := U8.ofNatCore 27 (u8_lt_256_of_le27 27 (le_refl _)),
                  «end» := compact.SEMANTIC_ROWS }) := by
  have h27 : (27#u8).val = 27 := rfl
  have hrval : (U8.ofNatCore 27 (u8_lt_256_of_le27 27 (le_refl _))).val = 27 := U8.ofNatCore_val_eq _
  have hlt : decide ((U8.ofNatCore 27 (u8_lt_256_of_le27 27 (le_refl _))).val < (27#u8).val) = false :=
    decide_eq_false (by rw [hrval, h27]; omega)
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU8 core.iter.range.UScalarStep
    core.cmp.PartialOrdU8 core.cmp.impls.PartialOrdU8.lt compact.SEMANTIC_ROWS
  simp only [bind_ok, hlt, Bool.false_eq_true, ↓reduceIte]

private theorem splice_hdr_pay_spec
    {α : Type} [Inhabited α] (f : α → Fin 256) (cur hdr pay out1 out2 : List α) (target : Bytes)
    (N d sz : Nat)
    (hcur_len : cur.length = N)
    (hhdr_len : hdr.length = 5)
    (hpay_len : pay.length = sz)
    (hbound : d + 5 + sz ≤ N)
    (htarg_len : target.length = N)
    (hout1 : out1 = cur.take d ++ hdr ++ cur.drop (d + 5))
    (hout2 : out2 = out1.take (d + 5) ++ pay ++ out1.drop (d + 5 + sz))
    (hpref : ∀ idx < d, f (cur[idx]!) = target[idx]!)
    (hhdr_map : hdr.map f = (target.drop d).take 5)
    (hpay_map : pay.map f = (target.drop (d + 5)).take sz) :
    out2.length = N ∧ ∀ idx < d + 5 + sz, f (out2[idx]!) = target[idx]! := by
  have hout1_len : out1.length = N := by
    rw [hout1, List.length_append, List.length_append, List.length_take, hhdr_len,
      List.length_drop, hcur_len]; omega
  have hout2_len : out2.length = N := by
    rw [hout2, List.length_append, List.length_append, List.length_take, hpay_len,
      List.length_drop, hout1_len]; omega
  refine ⟨hout2_len, fun idx hidx => ?_⟩
  have hidx_N : idx < N := by omega
  have hidx_out2 : idx < out2.length := by rw [hout2_len]; exact hidx_N
  rw [getElem!_pos _ idx hidx_out2]
  by_cases hlt1 : idx < d
  · have h1 : out2[idx]'hidx_out2 = cur[idx]'(by rw [hcur_len]; omega) := by
      simp only [hout2]
      rw [List.getElem_append_left (by simp [hout1_len]; omega),
        List.getElem_append_left (by simp [hout1_len]; omega), List.getElem_take]
      simp only [hout1]
      rw [List.getElem_append_left (by simp [hcur_len]; omega),
        List.getElem_append_left (by simp [hcur_len]; omega), List.getElem_take]
    rw [h1]
    have hp := hpref idx hlt1
    rw [getElem!_pos _ idx (by rw [hcur_len]; omega)] at hp
    exact hp
  · by_cases hlt2 : idx < d + 5
    · have h1 : out2[idx]'hidx_out2 = hdr[idx - d]'(by omega) := by
        simp only [hout2]
        rw [List.getElem_append_left (by simp [hout1_len]; omega),
          List.getElem_append_left (by simp [hout1_len]; omega), List.getElem_take]
        simp only [hout1]
        rw [List.getElem_append_left (by simp [hcur_len, hhdr_len]; omega),
          List.getElem_append_right (by simp [hcur_len]; omega)]
        congr 1; simp [hcur_len]; omega
      rw [h1]
      have hm := congrArg (fun l => l[idx - d]!) hhdr_map
      have hmin5 : min 5 (N - d) = 5 := by omega
      have hadd : d + (idx - d) = idx := by omega
      simp only [getElem!_pos, List.length_map, hhdr_len, List.getElem_map,
        List.length_take, List.length_drop, htarg_len, hmin5,
        show idx - d < 5 by omega, List.getElem_take, List.getElem_drop, hadd] at hm
      rw [hm, getElem!_pos _ idx (by rw [htarg_len]; omega)]
    · have hj_lt : idx - (d + 5) < sz := by omega
      have h1 : out2[idx]'hidx_out2 = pay[idx - (d + 5)]'(by omega) := by
        simp only [hout2]
        rw [List.getElem_append_left (by simp [hout1_len, hpay_len]; omega),
          List.getElem_append_right (by simp [hout1_len]; omega)]
        congr 1; simp [hout1_len]; omega
      rw [h1]
      have hm := congrArg (fun l => l[idx - (d + 5)]!) hpay_map
      have hminsz : min sz (N - (d + 5)) = sz := by omega
      have hadd : d + 5 + (idx - (d + 5)) = idx := by omega
      simp only [getElem!_pos, List.length_map, hpay_len, hj_lt, List.getElem_map,
        List.length_take, List.length_drop, htarg_len, hminsz,
        List.getElem_take, List.getElem_drop, hadd] at hm
      rw [hm, getElem!_pos _ idx (by rw [htarg_len]; omega)]

private theorem expand_semantic_loop_spec
    (encoded : Slice U8) (c1Root c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records)
    (henc : encoded.val.map Asm.sourceByte = compactSemanticBytes c1Root c2Root records) :
    ∀ (rem r : Nat) (hr : r + rem = 27) (cur out1 : Slice U8) (src dst : Usize),
      cur.val.length = 13831 →
      src.val = compact_row_offset r →
      dst.val = logical_row_offset r →
      (∀ idx < dst.val, Asm.sourceByte (cur.val[idx]!) = (rebuildSemanticBytes c1Root c2Root records)[idx]!) →
      compact.expand_semantic_loop
        { start := U8.ofNatCore r (u8_lt_256_of_le27 r (by omega)), «end» := compact.SEMANTIC_ROWS }
        encoded cur src dst = ok (.Ok (), out1) →
      out1.val.length = 13831 ∧ out1.val.map Asm.sourceByte = rebuildSemanticBytes c1Root c2Root records := by
  intro rem
  induction rem with
  | zero =>
    intro r hr cur out1 src dst hcur_len hsrc hdst hpref hloop
    have hr27 : r = 27 := by omega
    subst hr27
    unfold compact.expand_semantic_loop at hloop
    rw [loop.eq_def] at hloop
    obtain ⟨cf_loop, hbody, hloop⟩ := res_bind_eq_ok hloop
    dsimp only [compact.expand_semantic_loop.body] at hbody
    rw [step_u8_next_eq27_local] at hbody
    simp only [bind_tc_eq, bind_ok, pure, lift] at hbody
    have hcf : cf_loop = ControlFlow.done (core.result.Result.Ok (), cur) := by
      split_ifs at hbody
      · cases Result.ok_injective hbody; simp at hloop
      · cases Result.ok_injective hbody; simp at hloop
      · exact (Result.ok_injective hbody).symm
    subst hcf
    simp only [Result.ok.injEq, Prod.mk.injEq] at hloop
    rcases hloop with ⟨_, rfl⟩
    have hrb_len := rebuildSemanticBytes_len c1Root c2Root records hhigh
    have hdst27 : dst.val = 13831 := by rw [hdst, logical_row_offset_27]
    refine ⟨hcur_len, List.ext_getElem (by simp [hcur_len, hrb_len]) fun idx hi1 _ => ?_⟩
    simp only [List.getElem_map]
    have hidx : idx < 13831 := by simp [hcur_len] at hi1; exact hi1
    have h1 := hpref idx (by omega)
    simpa [getElem!_pos, hcur_len, hrb_len, hidx] using h1
  | succ rem ih =>
    intro r hr cur out1 src dst hcur_len hsrc hdst hpref hloop
    have hr27 : r < 27 := by omega
    have hrb_len := rebuildSemanticBytes_len c1Root c2Root records hhigh
    have henc_len : encoded.val.length = 7015 := by
      have := congrArg List.length henc
      rw [List.length_map, compactSemanticBytes_length c1Root c2Root records hhigh] at this
      exact this
    obtain ⟨tag, size, hshape, hsize⟩ := row_shape_size_eq r hr27
    unfold compact.expand_semantic_loop at hloop
    rw [loop.eq_def] at hloop
    obtain ⟨cf_loop, hbody, hloop⟩ := res_bind_eq_ok hloop
    dsimp only [compact.expand_semantic_loop.body] at hbody
    rw [step_u8_next_lt27_local r hr27] at hbody
    simp only [bind_ok] at hbody
    obtain ⟨o1, ho1, hbody⟩ := res_bind_eq_ok hbody
    rw [hshape] at ho1
    cases Result.ok_injective ho1
    simp only [bind_tc_eq, bind_ok, compact_row_eq r hr27, lift] at hbody
    have hdst_le : logical_row_offset r + (5 + semanticRowSize r) ≤ 13831 := by
      rw [← logical_row_offset_succ]
      have hmono : ∀ k ≤ 27, logical_row_offset k ≤ 13831 := by
        intro k hk; interval_cases k <;> decide
      exact hmono (r + 1) (by omega)
    have hdst_bound : dst.val + 5 + semanticRowSize r ≤ 13831 := by
      rw [Nat.add_assoc, hdst]; exact hdst_le
    have hsrc_le : compact_row_offset r + compact_row_len_nat r ≤ 7015 := by
      rw [← compact_row_offset_succ]
      have hmono : ∀ k ≤ 27, compact_row_offset k ≤ 7015 := by
        intro k hk; interval_cases k <;> decide
      exact hmono (r + 1) (by omega)
    have h5v : (5#usize).val = 5 := rfl
    have hdst5 : (dst.wrapping_add 5#usize).val = dst.val + 5 :=
      (usize_add_val_pub platformWord_holds dst 5#usize (by rw [hdst, h5v]; omega)).trans (by rw [h5v])
    have hsrc5 : (src.wrapping_add 5#usize).val = src.val + 5 :=
      (usize_add_val_pub platformWord_holds src 5#usize (by rw [hsrc, h5v]; omega)).trans (by rw [h5v])
    obtain ⟨⟨s_hdr, back_hdr⟩, him_hdr, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨s1_hdr, hi_hdr, hbody⟩ := res_bind_eq_ok hbody
    obtain ⟨s2_hdr, hcopy_hdr, hbody⟩ := res_bind_eq_ok hbody
    have hs1_hdr_val : s1_hdr.val = (encoded.val.drop src.val).take 5 := by
      have hv := (slice_index_range_val encoded s1_hdr src (src.wrapping_add 5#usize) hi_hdr).2.2
      rw [hv, List.slice, hsrc5, Nat.add_sub_cancel_left]
    have hs1_hdr_len : s1_hdr.val.length = 5 := by
      have hlen5 : 5 ≤ compact_row_len_nat r := by unfold compact_row_len_nat; split_ifs <;> omega
      rw [hs1_hdr_val, List.length_take, List.length_drop, henc_len, hsrc]; omega
    have hs2_hdr_eq : s2_hdr = s1_hdr := (slice_copy_from_slice_val s_hdr s1_hdr s2_hdr hcopy_hdr).2
    have hfrom : ∀ (l : List U8) h, (Slice.from l h).val = l := fun _ _ => listN_toList_fromList _
    have hout1_val : (back_hdr s2_hdr).val =
        cur.val.take dst.val ++ s1_hdr.val ++ cur.val.drop (dst.val + 5) := by
      simp only [core.slice.index.Slice.index_mut,
        core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at him_hdr
      split at him_hdr
      · simp only [bind_tc_eq, bind_ok, pure, Result.ok.injEq, Prod.mk.injEq] at him_hdr
        rcases him_hdr with ⟨_, rfl⟩
        rw [hfrom, hs2_hdr_eq, list_setSlice_of_le _ _ dst.val (by rw [hs1_hdr_len, hcur_len, hdst]; omega), hs1_hdr_len]
      · simp at him_hdr
    have hout1_len : (back_hdr s2_hdr).val.length = 13831 := by
      rw [hout1_val, List.length_append, List.length_append, List.length_take, hs1_hdr_len,
        List.length_drop, hcur_len, hdst]; omega
    have hrow_rb := rebuildSemanticBytes_row_slice c1Root c2Root records hhigh r hr27
    have hrow_cp := compactSemanticBytes_row_slice c1Root c2Root records hhigh r hr27
    have hhdr_map : s1_hdr.val.map Asm.sourceByte =
        ((rebuildSemanticBytes c1Root c2Root records).drop dst.val).take 5 := by
      rw [hs1_hdr_val, List.map_take, List.map_drop, henc, hsrc, hdst]
      have h5cp : ((compactSemanticBytes c1Root c2Root records).drop (compact_row_offset r)).take 5 =
          (((compactSemanticBytes c1Root c2Root records).drop (compact_row_offset r)).take (compact_row_len_nat r)).take 5 := by
        rw [List.take_take, Nat.min_eq_left (by unfold compact_row_len_nat; split_ifs <;> omega)]
      have h5rb : ((rebuildSemanticBytes c1Root c2Root records).drop (logical_row_offset r)).take 5 =
          (((rebuildSemanticBytes c1Root c2Root records).drop (logical_row_offset r)).take (5 + semanticRowSize r)).take 5 := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [h5cp, h5rb, hrow_cp, hrow_rb]
      by_cases h14 : 14 ≤ r <;> simp [h14, framed4, List.take_append_of_le_length, le]
    by_cases h14 : 14 ≤ r
    · simp only [h14, decide_true, ↓reduceIte] at hbody
      obtain ⟨half, hhalf, hbody⟩ := res_bind_eq_ok hbody
      have hhalfv : half.val = semanticRowSize r / 2 := by
        obtain ⟨q, hq, hqv⟩ := usize_div_ok_pub size 2#usize (by decide)
        rw [hq] at hhalf; cases Result.ok_injective hhalf; rw [hqv, hsize]; rfl
      have hdiv32 : semanticRowSize r = 32 * (semanticRowSize r / 32) := by
        unfold semanticRowSize; split_ifs <;> omega
      have hhalf16 : half.val = 16 * (semanticRowSize r / 32) := by omega
      have hsrc1_add : ((src.wrapping_add 5#usize).wrapping_add half).val = compact_row_offset (r + 1) := by
        have hv := (usize_add_val_pub platformWord_holds (src.wrapping_add 5#usize) half
          (by rw [hsrc5, hsrc, hhalf16]; unfold compact_row_len_nat at hsrc_le; simp [h14] at hsrc_le; omega))
        rw [hv, hsrc5, hsrc, hhalf16, compact_row_offset_succ, compact_row_len_nat]
        simp [h14]; omega
      have hdst1_add : ((dst.wrapping_add 5#usize).wrapping_add size).val = logical_row_offset (r + 1) := by
        have hv := (usize_add_val_pub platformWord_holds (dst.wrapping_add 5#usize) size
          (by rw [hdst5, hdst, hsize]; omega))
        rw [hv, hdst5, hdst, hsize, logical_row_offset_succ]; omega
      obtain ⟨s3, hi_s3, hbody⟩ := res_bind_eq_ok hbody
      obtain ⟨⟨s4, back_pay⟩, him_pay, hbody⟩ := res_bind_eq_ok hbody
      obtain ⟨⟨rexp, s5⟩, hexp, hbody⟩ := res_bind_eq_ok hbody
      obtain ⟨cf, hcf, hbody⟩ := res_bind_eq_ok hbody
      cases cf with
      | Break residual =>
        obtain ⟨r1_err, hfr_err, hbody⟩ := res_bind_eq_ok hbody
        simp only [Result.ok.injEq] at hbody
        subst hbody
        simp only [Result.ok.injEq, Prod.mk.injEq] at hloop
        rcases hloop with ⟨h1_eq, _⟩
        cases residual with
        | Ok n => cases n
        | Err e =>
          obtain ⟨e', he'⟩ := from_residual_never (α := Unit) (core.result.Result.Err e)
          rw [he'] at hfr_err; cases Result.ok_injective hfr_err; cases h1_eq
      | Continue _ =>
        simp only [Result.ok.injEq] at hbody
        subst hbody
        have hrexp_ok : rexp = .Ok () := by
          cases rexp with
          | Ok u => cases u; rfl
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        subst hrexp_ok
        have hs3_map : s3.val.map Asm.sourceByte = compactValuesBytes (recordPayload records r) := by
          have hv := (slice_index_range_val encoded s3 (src.wrapping_add 5#usize)
            ((src.wrapping_add 5#usize).wrapping_add half) hi_s3).2.2
          rw [hv, List.slice, hsrc1_add, hsrc5, hsrc, compact_row_offset_succ, compact_row_len_nat]
          simp only [h14, ↓reduceIte, List.map_take, List.map_drop, henc]
          have hsub : ((compactSemanticBytes c1Root c2Root records).drop (compact_row_offset r + 5)).take
              (16 * (semanticRowSize r / 32)) =
              (((compactSemanticBytes c1Root c2Root records).drop (compact_row_offset r)).take
                (compact_row_len_nat r)).drop 5 := by
            rw [List.drop_take, List.drop_drop, Nat.add_comm]
            unfold compact_row_len_nat; simp [h14]
          rw [show compact_row_offset r + (5 + 16 * (semanticRowSize r / 32)) - (compact_row_offset r + 5) =
              16 * (semanticRowSize r / 32) by omega, hsub, hrow_cp]
          have hp2 : (semanticPayloadOf c2Root records r).2 = recordPayload records r := by
            have h2 : r ≠ 2 := by omega
            simp [semanticPayloadOf, h2, h14, show r ≤ 26 by omega]
          simp [h14, hp2, le, List.drop_append_of_le_length]
        obtain ⟨_, hs5_len, hs5_map⟩ := expand_values_spec s3 s4 s5 (semanticRowSize r / 32)
          (recordPayload records r) (by rw [(hhigh r h14 (by omega)).1]; exact hdiv32)
          (hhigh r h14 (by omega)).2 hs3_map (by omega) hexp
        have hout2_val : (back_pay s5).val =
            (back_hdr s2_hdr).val.take (dst.val + 5) ++ s5.val ++
              (back_hdr s2_hdr).val.drop (dst.val + 5 + semanticRowSize r) := by
          simp only [core.slice.index.Slice.index_mut,
            core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at him_pay
          split at him_pay
          · simp only [bind_tc_eq, bind_ok, pure, Result.ok.injEq, Prod.mk.injEq] at him_pay
            rcases him_pay with ⟨_, rfl⟩
            rw [hfrom, list_setSlice_of_le _ _ (dst.wrapping_add 5#usize).val
              (by rw [hdst5, hs5_len, ← hdiv32, hout1_len, hdst]; omega), hdst5, hs5_len, ← hdiv32]
          · simp at him_pay
        have hs5_pay_map : s5.val.map Asm.sourceByte =
            ((rebuildSemanticBytes c1Root c2Root records).drop (dst.val + 5)).take (semanticRowSize r) := by
          rw [hs5_map, hdst]
          have hsub : ((rebuildSemanticBytes c1Root c2Root records).drop (logical_row_offset r + 5)).take (semanticRowSize r) =
              (((rebuildSemanticBytes c1Root c2Root records).drop (logical_row_offset r)).take (5 + semanticRowSize r)).drop 5 := by
            rw [List.drop_take, List.drop_drop, Nat.add_comm]; simp
          have hp2 : (semanticPayloadOf c2Root records r).2 = recordPayload records r := by
            have h2 : r ≠ 2 := by omega
            simp [semanticPayloadOf, h2, h14, show r ≤ 26 by omega]
          rw [hsub, hrow_rb]
          simp [framed4, hp2, le, List.drop_append_of_le_length]
        obtain ⟨hout2_len, hpref2⟩ := splice_hdr_pay_spec Asm.sourceByte cur.val s1_hdr.val s5.val
          (back_hdr s2_hdr).val (back_pay s5).val (rebuildSemanticBytes c1Root c2Root records)
          13831 dst.val (semanticRowSize r) hcur_len hs1_hdr_len (hs5_len.trans hdiv32.symm)
          hdst_bound hrb_len hout1_val hout2_val hpref hhdr_map hs5_pay_map
        exact ih (r + 1) (by omega) (back_pay s5) out1
          ((src.wrapping_add 5#usize).wrapping_add half)
          ((dst.wrapping_add 5#usize).wrapping_add size)
          hout2_len hsrc1_add hdst1_add
          (fun idx hidx => hpref2 idx (by rw [hdst1_add, logical_row_offset_succ] at hidx; rw [Nat.add_assoc, hdst]; exact hidx))
          (by simpa only [compact.expand_semantic_loop] using hloop)
    · simp only [h14, decide_false, Bool.false_eq_true, ↓reduceIte] at hbody
      have hsrc1_add : ((src.wrapping_add 5#usize).wrapping_add size).val = compact_row_offset (r + 1) := by
        have hv := usize_add_val_pub platformWord_holds (src.wrapping_add 5#usize) size
          (by rw [hsrc5, hsrc, hsize]; unfold compact_row_len_nat at hsrc_le; simp [h14] at hsrc_le; omega)
        rw [hv, hsrc5, hsrc, hsize, compact_row_offset_succ, compact_row_len_nat]
        simp [h14]; omega
      have hdst1_add : ((dst.wrapping_add 5#usize).wrapping_add size).val = logical_row_offset (r + 1) := by
        have hv := usize_add_val_pub platformWord_holds (dst.wrapping_add 5#usize) size
          (by rw [hdst5, hdst, hsize]; omega)
        rw [hv, hdst5, hdst, hsize, logical_row_offset_succ]; omega
      obtain ⟨⟨s3, back_pay⟩, him_pay, hbody⟩ := res_bind_eq_ok hbody
      obtain ⟨s4, hi_s4, hbody⟩ := res_bind_eq_ok hbody
      obtain ⟨s5, hcopy_pay, hbody⟩ := res_bind_eq_ok hbody
      simp only [Result.ok.injEq] at hbody
      subst hbody
      have hs5_eq : s5 = s4 := (slice_copy_from_slice_val s3 s4 s5 hcopy_pay).2
      have hs4_val : s4.val = (encoded.val.drop (src.val + 5)).take (semanticRowSize r) := by
        have hv := (slice_index_range_val encoded s4 (src.wrapping_add 5#usize)
          ((src.wrapping_add 5#usize).wrapping_add size) hi_s4).2.2
        rw [hv, List.slice, hsrc1_add, hsrc5, hsrc, compact_row_offset_succ, compact_row_len_nat]
        simp only [h14, ↓reduceIte]
        congr 1; omega
      have hs4_len : s4.val.length = semanticRowSize r := by
        rw [hs4_val, List.length_take, List.length_drop, henc_len, hsrc]
        unfold compact_row_len_nat at hsrc_le; simp [h14] at hsrc_le; omega
      have hout2_val : (back_pay s5).val =
          (back_hdr s2_hdr).val.take (dst.val + 5) ++ s4.val ++
            (back_hdr s2_hdr).val.drop (dst.val + 5 + semanticRowSize r) := by
        simp only [core.slice.index.Slice.index_mut,
          core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at him_pay
        split at him_pay
        · simp only [bind_tc_eq, bind_ok, pure, Result.ok.injEq, Prod.mk.injEq] at him_pay
          rcases him_pay with ⟨_, rfl⟩
          rw [hfrom, hs5_eq, list_setSlice_of_le _ _ (dst.wrapping_add 5#usize).val
            (by rw [hdst5, hs4_len, hout1_len, hdst]; omega), hdst5, hs4_len]
        · simp at him_pay
      have hs4_map : s4.val.map Asm.sourceByte =
          ((rebuildSemanticBytes c1Root c2Root records).drop (dst.val + 5)).take (semanticRowSize r) := by
        rw [hs4_val, List.map_take, List.map_drop, henc, hsrc, hdst]
        have hsub1 : ((compactSemanticBytes c1Root c2Root records).drop (compact_row_offset r + 5)).take (semanticRowSize r) =
            (((compactSemanticBytes c1Root c2Root records).drop (compact_row_offset r)).take (compact_row_len_nat r)).drop 5 := by
          rw [List.drop_take, List.drop_drop, Nat.add_comm]
          unfold compact_row_len_nat; simp [h14]
        have hsub2 : ((rebuildSemanticBytes c1Root c2Root records).drop (logical_row_offset r + 5)).take (semanticRowSize r) =
            (((rebuildSemanticBytes c1Root c2Root records).drop (logical_row_offset r)).take (5 + semanticRowSize r)).drop 5 := by
          rw [List.drop_take, List.drop_drop, Nat.add_comm]; simp
        rw [hsub1, hsub2, hrow_cp, hrow_rb]; simp [h14]
      obtain ⟨hout2_len, hpref2⟩ := splice_hdr_pay_spec Asm.sourceByte cur.val s1_hdr.val s4.val
        (back_hdr s2_hdr).val (back_pay s5).val (rebuildSemanticBytes c1Root c2Root records)
        13831 dst.val (semanticRowSize r) hcur_len hs1_hdr_len hs4_len
        hdst_bound hrb_len hout1_val hout2_val hpref hhdr_map hs4_map
      exact ih (r + 1) (by omega) (back_pay s5) out1
        ((src.wrapping_add 5#usize).wrapping_add size)
        ((dst.wrapping_add 5#usize).wrapping_add size)
        hout2_len hsrc1_add hdst1_add
        (fun idx hidx => hpref2 idx (by rw [hdst1_add, logical_row_offset_succ] at hidx; rw [Nat.add_assoc, hdst]; exact hidx))
        (by simpa only [compact.expand_semantic_loop] using hloop)

theorem expand_semantic_spec
    (encoded out out1 : Slice U8) (c1Root c2Root : State) (records : List PublishedRecord8)
    (hhigh : SemanticRowsHighZero records)
    (henc : encoded.val.map Asm.sourceByte = compactSemanticBytes c1Root c2Root records)
    (hexp : compact.expand_semantic encoded out = ok (.Ok (), out1)) :
    out.val.length = 13831 ∧ out1.val.length = 13831 ∧
      out1.val.map Asm.sourceByte = rebuildSemanticBytes c1Root c2Root records := by
  have henc_len : encoded.val.length = 7015 := by
    have := congrArg List.length henc
    rw [List.length_map, compactSemanticBytes_length c1Root c2Root records hhigh] at this
    exact this
  unfold compact.expand_semantic at hexp
  obtain ⟨cs, hcs, hexp⟩ := res_bind_eq_ok hexp
  split at hexp
  · cases Result.ok_injective hexp
  · obtain ⟨ls, hls, hexp⟩ := res_bind_eq_ok hexp
    split at hexp
    · cases Result.ok_injective hexp
    · rename_i hne_out
      have hlsv : ls.val = 13831 := by
        obtain ⟨x, hx, hxv⟩ := compact_logical_semantic_val platformWord_holds
        rw [hx] at hls; cases Result.ok_injective hls; exact hxv
      have hout_len : out.val.length = 13831 := by
        have hne' : ¬ (out.len != ls) := fun h1 => hne_out (by simpa using h1)
        have hlen' : out.val.length = ls.val := by simpa [bne_iff_ne, Slice.len] using hne'
        rw [hlsv] at hlen'; exact hlen'
      obtain ⟨⟨s_c1, back_c1⟩, him_c1, hexp⟩ := res_bind_eq_ok hexp
      obtain ⟨s1_c1, hi_c1, hexp⟩ := res_bind_eq_ok hexp
      obtain ⟨s2_c1, hcopy_c1, hexp⟩ := res_bind_eq_ok hexp
      have hs1_c1_val : s1_c1.val = encoded.val.take 32 := (slice_index_rangeTo_val encoded s1_c1 32#usize hi_c1).2
      have hs1_c1_len : s1_c1.val.length = 32 := by rw [hs1_c1_val, List.length_take, henc_len]; decide
      have hs2_c1_eq : s2_c1 = s1_c1 := (slice_copy_from_slice_val s_c1 s1_c1 s2_c1 hcopy_c1).2
      have hout_c1_val : (back_c1 s2_c1).val = s1_c1.val ++ out.val.drop 32 := by
        simp only [core.slice.index.Slice.index_mut,
          core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at him_c1
        split at him_c1
        · simp only [bind_tc_eq, bind_ok, pure, Result.ok.injEq, Prod.mk.injEq] at him_c1
          rcases him_c1 with ⟨_, rfl⟩
          simp [hs2_c1_eq, list_setSlice_of_le, hout_len, hs1_c1_len]
        · simp at him_c1
      have hout_c1_len : (back_c1 s2_c1).val.length = 13831 := by
        rw [hout_c1_val, List.length_append, hs1_c1_len, List.length_drop, hout_len]
      have hrb_len := rebuildSemanticBytes_len c1Root c2Root records hhigh
      have hc1_map : s1_c1.val.map Asm.sourceByte = bytes c1Root := by
        rw [hs1_c1_val, List.map_take, henc, compactSemanticBytes,
          List.take_append_of_le_length (by simp [bytes]),
          show 32 = (bytes c1Root).length by simp [bytes], List.take_length]
      refine ⟨hout_len, expand_semantic_loop_spec encoded c1Root c2Root records hhigh henc
        27 0 rfl (back_c1 s2_c1) out1 32#usize 32#usize hout_c1_len rfl rfl ?_ hexp⟩
      intro idx hidx
      have hidx32 : idx < 32 := hidx
      rw [getElem!_pos _ idx (by rw [hout_c1_len]; omega)]
      have hget : (back_c1 s2_c1).val[idx]'(by rw [hout_c1_len]; omega) = s1_c1.val[idx]'(by omega) := by
        simp only [hout_c1_val]; rw [List.getElem_append_left (by omega)]
      rw [hget]
      have hm := congrArg (fun l => l[idx]!) hc1_map
      simp only [getElem!_pos, List.length_map, hs1_c1_len, hidx32, List.getElem_map,
        show (bytes c1Root).length = 32 from by simp [bytes]] at hm
      rw [hm, getElem!_pos _ idx (by omega)]
      unfold rebuildSemanticBytes
      rw [List.getElem_append_left (by simp [bytes]; omega)]

/-! ## 7. `r1_wire.Prefix.parse` → `PrefixMatchesPub` -/

private theorem parse_record_at_spec (sem : Slice U8) (r : Nat) (hr : r < 27)
    (off : Usize) (fr : Slice U8) (nextOff : Usize)
    (h : r1_wire.parse_record_at sem (U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))) off =
      ok (.Ok (fr, nextOff)))
    (hoff_le : off.val + (5 + semanticRowSize r) ≤ sem.val.length)
    (hsem_lt : sem.val.length < 2 ^ 32) :
    nextOff.val = off.val + (5 + semanticRowSize r) ∧
    fr.val = (sem.val.drop off.val).take (5 + semanticRowSize r) := by
  obtain ⟨tag, size, hshape, hsize⟩ := row_shape_size_eq r hr
  unfold r1_wire.parse_record_at at h
  rw [hshape] at h
  simp only [bind_ok, lift] at h
  obtain ⟨⟨tag', size'⟩, hunwrap, h⟩ := res_bind_eq_ok h
  unfold core.option.Option.unwrap at hunwrap
  cases Result.ok_injective hunwrap
  have h5v : (5#usize).val = 5 := rfl
  have hlen_val : (Usize.wrapping_add 5#usize size).val = 5 + semanticRowSize r :=
    (usize_add_val_pub platformWord_holds 5#usize size (by rw [h5v, hsize]; omega)).trans (by rw [h5v, hsize])
  have hnext_val : (Usize.wrapping_add off (Usize.wrapping_add 5#usize size)).val =
      off.val + (5 + semanticRowSize r) :=
    (usize_add_val_pub platformWord_holds off _ (by rw [hlen_val]; omega)).trans (by rw [hlen_val])
  obtain ⟨opt_s, hget, h⟩ := res_bind_eq_ok h
  cases opt_s with
  | none =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    cases Result.ok_injective h
  | some s =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r_pr, _, h⟩ := res_bind_eq_ok h
    obtain ⟨cf_pr, hcf_pr, h⟩ := res_bind_eq_ok h
    cases cf_pr with
    | Break residual =>
      cases residual with
      | Ok n => cases n
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
        obtain ⟨_, _, h⟩ := res_bind_eq_ok h
        cases Result.ok_injective h
    | Continue _ =>
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨hnext_val, ?_⟩
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at hget
      split at hget
      · have hs := Option.some.inj (Result.ok_injective hget)
        subst hs
        simp [List.slice, hnext_val]
      · cases Result.ok_injective hget

theorem prefix_parse_matches_pub (sem : Slice U8) (pub' : PVSim.Causal.Publication)
    (pref : r1_wire.Prefix)
    (hhigh : SemanticRowsHighZero pub'.records)
    (hsem : sem.val.map Asm.sourceByte = rebuildSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records)
    (hparse : r1_wire.Prefix.parse sem = ok (.Ok pref)) :
    PrefixMatchesPub pub' pref := by
  have hsem_len : sem.val.length = 13831 := by
    have := congrArg List.length hsem
    rw [List.length_map, rebuildSemanticBytes_len pub'.roots.1 pub'.roots.2.1 pub'.records hhigh] at this
    exact this
  unfold r1_wire.Prefix.parse at hparse
  dsimp only at hparse
  have h32_not : ¬ (Slice.len sem < 32#usize) := by
    intro hlt
    have hv : (Slice.len sem).val < (32#usize).val := hlt
    have hlen : (Slice.len sem).val = 13831 := (Slice.len_val sem).trans hsem_len
    have h32v : (32#usize).val = 32 := rfl
    omega
  rw [if_neg h32_not] at hparse
  obtain ⟨s_c1, hi_c1, hparse⟩ := res_bind_eq_ok hparse
  obtain ⟨r_c1, htry_c1, hparse⟩ := res_bind_eq_ok hparse
  cases r_c1 with
  | Err _ => cases Result.ok_injective hparse
  | Ok c1_arr =>
      dsimp only at hparse
      have hc1_val : c1_arr.val = sem.val.take 32 := by
        unfold core.array.TryFromSharedArraySlice.try_from at htry_c1
        split at htry_c1
        · cases Result.ok_injective htry_c1
          rw [Array.from_val]
          exact (slice_index_rangeTo_val sem s_c1 32#usize hi_c1).2
        · cases Result.ok_injective htry_c1
      have hc1_state : toState c1_arr = pub'.roots.1 := by
        have hmap : c1_arr.val.map Asm.sourceByte = bytes pub'.roots.1 := by
          rw [hc1_val, List.map_take, hsem, rebuildSemanticBytes,
            List.take_append_of_le_length (by simp [bytes]),
            show 32 = (bytes pub'.roots.1).length by simp [bytes], List.take_length]
        apply List.ofFn_injective
        change bytes (toState c1_arr) = bytes pub'.roots.1
        rw [← hmap]
        exact (array32_map_sourceByte_eq_bytes c1_arr).symm
      -- Step through the 27 sequential `parse_record_at` calls cleanly
      have stepRec : ∀ (r : Nat) (hr : r < 27) (off : Usize)
          (k : Slice U8 × Usize → Result (core.result.Result r1_wire.Prefix r1_wire.Error)),
          off.val = logical_row_offset r →
          (do
            let res ← r1_wire.parse_record_at sem (U8.ofNatCore r (u8_lt_256_of_le27 r (by omega))) off
            let cf ← core.result.Result.Insts.CoreOpsTry.branch res
            match cf with
            | .Continue p => k p
            | .Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                r1_wire.Prefix (core.convert.FromSame r1_wire.Error) residual) = ok (.Ok pref) →
          ∃ fr nextOff,
            fr.val = (sem.val.drop (logical_row_offset r)).take (5 + semanticRowSize r) ∧
            nextOff.val = logical_row_offset (r + 1) ∧
            k (fr, nextOff) = ok (.Ok pref) := by
        intro r hr off k hoff hdo
        obtain ⟨res, hres, hdo1⟩ := res_bind_eq_ok hdo
        obtain ⟨cf, hcf, hdo2⟩ := res_bind_eq_ok hdo1
        cases cf with
        | Break residual =>
          cases residual with
          | Ok n => cases n
          | Err e =>
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hdo2
            obtain ⟨_, _, hdo3⟩ := res_bind_eq_ok hdo2
            cases Result.ok_injective hdo3
        | Continue p =>
          rcases p with ⟨fr, nextOff⟩
          change k (fr, nextOff) = ok (.Ok pref) at hdo2
          have hres_ok : res = .Ok (fr, nextOff) := by
            cases res with
            | Ok v => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf; cases hcf; rfl
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          subst hres_ok
          have hle : off.val + (5 + semanticRowSize r) ≤ sem.val.length := by
            rw [hoff, hsem_len, ← logical_row_offset_succ]
            have hm : ∀ m ≤ 27, logical_row_offset m ≤ 13831 := fun m hm => by interval_cases m <;> decide
            exact hm (r + 1) (by omega)
          obtain ⟨hno, hfr⟩ := parse_record_at_spec sem r hr off fr nextOff hres hle (by omega)
          rw [hoff] at hno hfr
          exact ⟨fr, nextOff, hfr, hno.trans (logical_row_offset_succ r).symm, hdo2⟩
      obtain ⟨r0, o1, hr0, ho1, hparse⟩ := stepRec 0 (by decide) 32#usize _ rfl hparse
      obtain ⟨r1, o2, hr1, ho2, hparse⟩ := stepRec 1 (by decide) o1 _ ho1 hparse
      obtain ⟨r2, o3, hr2, ho3, hparse⟩ := stepRec 2 (by decide) o2 _ ho2 hparse
      obtain ⟨r3, o4, hr3, ho4, hparse⟩ := stepRec 3 (by decide) o3 _ ho3 hparse
      obtain ⟨r4, o5, hr4, ho5, hparse⟩ := stepRec 4 (by decide) o4 _ ho4 hparse
      obtain ⟨r5, o6, hr5, ho6, hparse⟩ := stepRec 5 (by decide) o5 _ ho5 hparse
      obtain ⟨r6, o7, hr6, ho7, hparse⟩ := stepRec 6 (by decide) o6 _ ho6 hparse
      obtain ⟨r7, o8, hr7, ho8, hparse⟩ := stepRec 7 (by decide) o7 _ ho7 hparse
      obtain ⟨r8, o9, hr8, ho9, hparse⟩ := stepRec 8 (by decide) o8 _ ho8 hparse
      obtain ⟨r9, o10, hr9, ho10, hparse⟩ := stepRec 9 (by decide) o9 _ ho9 hparse
      obtain ⟨r10, o11, hr10, ho11, hparse⟩ := stepRec 10 (by decide) o10 _ ho10 hparse
      obtain ⟨r11, o12, hr11, ho12, hparse⟩ := stepRec 11 (by decide) o11 _ ho11 hparse
      obtain ⟨r12, o13, hr12, ho13, hparse⟩ := stepRec 12 (by decide) o12 _ ho12 hparse
      obtain ⟨r13, o14, hr13, ho14, hparse⟩ := stepRec 13 (by decide) o13 _ ho13 hparse
      obtain ⟨r14, o15, hr14, ho15, hparse⟩ := stepRec 14 (by decide) o14 _ ho14 hparse
      obtain ⟨r15, o16, hr15, ho16, hparse⟩ := stepRec 15 (by decide) o15 _ ho15 hparse
      obtain ⟨r16, o17, hr16, ho17, hparse⟩ := stepRec 16 (by decide) o16 _ ho16 hparse
      obtain ⟨r17, o18, hr17, ho18, hparse⟩ := stepRec 17 (by decide) o17 _ ho17 hparse
      obtain ⟨r18, o19, hr18, ho19, hparse⟩ := stepRec 18 (by decide) o18 _ ho18 hparse
      obtain ⟨r19, o20, hr19, ho20, hparse⟩ := stepRec 19 (by decide) o19 _ ho19 hparse
      obtain ⟨r20, o21, hr20, ho21, hparse⟩ := stepRec 20 (by decide) o20 _ ho20 hparse
      obtain ⟨r21, o22, hr21, ho22, hparse⟩ := stepRec 21 (by decide) o21 _ ho21 hparse
      obtain ⟨r22, o23, hr22, ho23, hparse⟩ := stepRec 22 (by decide) o22 _ ho22 hparse
      obtain ⟨r23, o24, hr23, ho24, hparse⟩ := stepRec 23 (by decide) o23 _ ho23 hparse
      obtain ⟨r24, o25, hr24, ho25, hparse⟩ := stepRec 24 (by decide) o24 _ ho24 hparse
      obtain ⟨r25, o26, hr25, ho26, hparse⟩ := stepRec 25 (by decide) o25 _ ho25 hparse
      obtain ⟨r26, o27, hr26, ho27, hparse⟩ := stepRec 26 (by decide) o26 _ ho26 hparse
      have ho27_eq : o27 = sem.len := UScalar.eq_of_val_eq
        (by rw [ho27, logical_row_offset_27]; exact ((Slice.len_val sem).trans hsem_len).symm)
      have htr : ¬ ((o27 != sem.len) = true) := by simp [ho27_eq]
      change (if (o27 != sem.len) = true then _ else _) = _ at hparse
      rw [if_neg htr] at hparse
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hparse
      subst hparse
      refine ⟨hc1_state, fun r hr vr hvr => ?_⟩
      let u8r : U8 := U8.ofNatCore r (by change r < 256; omega)
      change r1_wire.Prefix.validated_record _ u8r = ok (.Ok vr) at hvr
      unfold r1_wire.Prefix.validated_record at hvr
      obtain ⟨res, hrec_call, hvr1⟩ := res_bind_eq_ok hvr
      unfold r1_wire.Prefix.record at hrec_call
      have hlt27 : ¬ (u8r >= 27#u8) := by
        simp [u8r, UScalar.ofNatCore_val_eq]; omega
      simp only [hlt27, ↓reduceIte, lift, bind_ok] at hrec_call
      obtain ⟨fr, hidx, hres⟩ := res_bind_eq_ok hrec_call
      cases Result.ok_injective hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        Result.ok.injEq, core.result.Result.Ok.injEq] at hvr1
      subst hvr1
      refine ⟨rfl, fr, rfl, ?_⟩
      have hfr_val : fr.val = (sem.val.drop (logical_row_offset r)).take (5 + semanticRowSize r) := by
        have hcast : (UScalar.cast .Usize u8r).val = r := by
          have h1 : (UScalar.cast .Usize u8r).val = u8r.val % 2 ^ UScalarTy.Usize.numBits := by
            change (BitVec.setWidth UScalarTy.Usize.numBits u8r.bv).toNat = _
            exact BitVec.toNat_setWidth _ _
          have hu8r : u8r.val = r := rfl
          rw [h1, hu8r]
          exact Nat.mod_eq_of_lt (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))
        simp [Array.index_usize, hcast, hr, Array.make_val] at hidx
        rw [← hidx]
        match r, hr with
        | 0, _ => exact hr0 | 1, _ => exact hr1 | 2, _ => exact hr2
        | 3, _ => exact hr3 | 4, _ => exact hr4 | 5, _ => exact hr5
        | 6, _ => exact hr6 | 7, _ => exact hr7 | 8, _ => exact hr8
        | 9, _ => exact hr9 | 10, _ => exact hr10 | 11, _ => exact hr11
        | 12, _ => exact hr12 | 13, _ => exact hr13 | 14, _ => exact hr14
        | 15, _ => exact hr15 | 16, _ => exact hr16 | 17, _ => exact hr17
        | 18, _ => exact hr18 | 19, _ => exact hr19 | 20, _ => exact hr20
        | 21, _ => exact hr21 | 22, _ => exact hr22 | 23, _ => exact hr23
        | 24, _ => exact hr24 | 25, _ => exact hr25 | 26, _ => exact hr26
        | _ + 27, h => exact absurd h (by omega)
      rw [hfr_val, List.map_take, List.map_drop, hsem]
      exact rebuildSemanticBytes_row_slice pub'.roots.1 pub'.roots.2.1 pub'.records hhigh r hr

/-! ## 8. Master Theorem: `preparePackedParse` → `ViewMatchesPub` -/

theorem viewMatchesPub_of_preparePackedParse
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (pub' : PVSim.Causal.Publication)
    (hrec : CompactPrepRecordsOK pub'.records)
    (rawSlice : Slice U8)
    (hraw : rawSlice.val.map Asm.sourceByte = compactProofBytesOfPublication pub')
    (v : verifier.View)
    (hparse : preparePackedParse rawSlice = ok (.Ok v)) :
    ViewMatchesPub (PTOP.R2L.Compile.sourcePublic (I3.publicOf32 payment compiled))
      pub' (WrapDCore.publicOfPayment payment compiled) v := by
  obtain ⟨⟨offY1, hoffY1, hoffY1v⟩, ⟨offIn, hoffIn, hoffInv⟩, _, _, _, _, _, _⟩ :=
    compact_all_offsets_exact platformWord_holds
  obtain ⟨ls, hls, hlsv⟩ := compact_logical_semantic_val platformWord_holds
  obtain ⟨hsem_sl, hy1_sl, _, _, _, _, _⟩ := compactProofBytes_slices pub' hrec
  unfold preparePackedParse at hparse
  rw [hls] at hparse
  simp only [bind_ok, lift] at hparse
  obtain ⟨ly1, hly1, hparse⟩ := res_bind_eq_ok hparse
  obtain ⟨r_fill, hfill, hparse⟩ := res_bind_eq_ok hparse
  obtain ⟨r1_fill, hmap_err, hparse⟩ := res_bind_eq_ok hparse
  obtain ⟨cf0, hcf0, hparse⟩ := res_bind_eq_ok hparse
  cases cf0 with
  | Break residual =>
    cases residual with
    | Ok n => cases n
    | Err e =>
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hparse
      obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
      cases Result.ok_injective hparse
  | Continue buf =>
    obtain ⟨⟨⟨sem_in, y1_in⟩, split_back⟩, hsplit, hparse⟩ := res_bind_eq_ok hparse
    rw [hoffY1] at hparse; simp only [bind_ok] at hparse
    obtain ⟨s1, hi_s1, hparse⟩ := res_bind_eq_ok hparse
    obtain ⟨⟨r2, sem1⟩, hexp_sem, hparse⟩ := res_bind_eq_ok hparse
    obtain ⟨cf1, hcf1, hparse⟩ := res_bind_eq_ok hparse
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok n => cases n
      | Err e =>
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hparse
        obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
        cases Result.ok_injective hparse
    | Continue _ =>
      have hr2_ok : r2 = .Ok () := by
        cases r2 with
        | Ok u => cases u; rfl
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      subst hr2_ok
      rw [hoffIn] at hparse; simp only [bind_ok] at hparse
      obtain ⟨cf1b, hcf1b, hparse⟩ := res_bind_eq_ok hparse
      cases cf1b with
      | Break residual =>
        cases residual with
        | Ok n => cases n
        | Err e =>
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hparse
          obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
          cases Result.ok_injective hparse
      | Continue _ =>
        obtain ⟨s2, hi_s2, hparse⟩ := res_bind_eq_ok hparse
        obtain ⟨⟨r3, y11⟩, hexp_y1, hparse⟩ := res_bind_eq_ok hparse
        obtain ⟨cf2, hcf2, hparse⟩ := res_bind_eq_ok hparse
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok n => cases n
          | Err e =>
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hparse
            obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
            cases Result.ok_injective hparse
        | Continue _ =>
          have hr3_ok : r3 = .Ok () := by
            cases r3 with
            | Ok u => cases u; rfl
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          subst hr3_ok
          obtain ⟨cf2b, hcf2b, hparse⟩ := res_bind_eq_ok hparse
          cases cf2b with
          | Break residual =>
            cases residual with
            | Ok n => cases n
            | Err e =>
              unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hparse
              obtain ⟨_, _, hparse⟩ := res_bind_eq_ok hparse
              cases Result.ok_injective hparse
          | Continue _ =>
            obtain ⟨s4, hi_s4, hparse⟩ := res_bind_eq_ok hparse
            obtain ⟨s5, hi_s5, hparse⟩ := res_bind_eq_ok hparse
            -- `s1` is `compactSemanticBytes` and `s2` is `compactValuesBytes (row 27)`
            have hs1_map : s1.val.map Asm.sourceByte =
                compactSemanticBytes pub'.roots.1 pub'.roots.2.1 pub'.records := by
              have hv := (slice_index_range_val rawSlice s1 compact.OFF_SEMANTIC offY1 hi_s1).2.2
              have hoff16 : compact.OFF_SEMANTIC.val = 16 := by unfold compact.OFF_SEMANTIC compact.HEADER; rfl
              rw [hv, List.slice, hoff16, hoffY1v, List.map_take, List.map_drop, hraw]; exact hsem_sl
            have hs2_map : s2.val.map Asm.sourceByte =
                compactValuesBytes (recordPayload pub'.records 27) := by
              have hv := (slice_index_range_val rawSlice s2 offY1 offIn hi_s2).2.2
              rw [hv, List.slice, hoffY1v, hoffInv, List.map_take, List.map_drop, hraw]; exact hy1_sl
            obtain ⟨hsem_in_len, hsem1_len, hsem1_map⟩ := expand_semantic_spec s1 sem_in sem1
              pub'.roots.1 pub'.roots.2.1 pub'.records hrec.semHighZero hs1_map hexp_sem
            obtain ⟨hy1_in_len, hy11_len, hy11_map⟩ := expand_values_spec s2 y1_in y11 29
              (recordPayload pub'.records 27) hrec.row27_len hrec.row27_highZero hs2_map (by decide) hexp_y1
            -- `s4.val = sem1.val` and `s5.val = y11.val`
            have hback_val : (split_back (sem1, y11)).val = sem1.val ++ y11.val := by
              simp only [core.slice.Slice.split_at_mut] at hsplit
              split at hsplit
              · simp only [Result.ok.injEq, Prod.mk.injEq] at hsplit
                rcases hsplit with ⟨⟨hpair1, hpair2⟩, rfl⟩
                have hsem_in_val : sem_in.val = (List.splitAt ls.val buf.slice.val).1 := by
                  have h1 := congrArg Slice.val hpair1
                  simpa only [Slice.from, Slice.val, listN_toList_fromList] using h1.symm
                have hy1_in_val : y1_in.val = (List.splitAt ls.val buf.slice.val).2 := by
                  have h2 := congrArg Slice.val hpair2
                  simpa only [Slice.from, Slice.val, listN_toList_fromList] using h2.symm
                have hcond : sem1.val.length = (List.splitAt ls.val buf.slice.val).1.length ∧
                    y11.val.length = (List.splitAt ls.val buf.slice.val).2.length := by
                  rw [← hsem_in_val, ← hy1_in_val, hsem_in_len, hsem1_len, hy1_in_len, hy11_len]
                  exact ⟨rfl, rfl⟩
                simp only [hcond, and_self, ↓reduceDIte]
                exact listN_toList_fromList _
              · simp at hsplit
            have hs4_val : s4.val = sem1.val := by
              simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at hi_s4
              split at hi_s4
              · cases Result.ok_injective hi_s4
                simp [List.slice, hback_val, hlsv, hsem1_len]
              · simp at hi_s4
            have hs5_val : s5.val = y11.val := by
              simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at hi_s5
              split at hi_s5
              · cases Result.ok_injective hi_s5
                simp [Slice.drop, hback_val, hlsv, hsem1_len]
              · simp at hi_s5
            obtain ⟨hvar, hvsem, hvy1, hinact, hr0, hr0_len, hr1, hfin, hfin_len⟩ :=
              wide_view_fields_of_compact rawSlice s4 s5 v pub' hrec hraw hparse
            refine ⟨pubBytes_eq_of_compiledPayment payment compiled, hvar, ?_, ?_, ?_, hinact, hr0, hr0_len, hr1, hfin, hfin_len⟩
            · intro pref hpref
              rw [hvsem] at hpref
              exact prefix_parse_matches_pub s4 pub' pref hrec.semHighZero (by rw [hs4_val]; exact hsem1_map) hpref
            · rw [hvy1, hs5_val]; exact hy11_map
            · rw [hvy1, hs5_val, hy11_len]; decide

end AspisRRPageOut3PrepParse

#check @AspisRRPageOut3PrepParse.stdChunksExact16EnumerateU8Row_holds
#print axioms AspisRRPageOut3PrepParse.stdChunksExact16EnumerateU8Row_holds
#check @AspisRRPageOut3PrepParse.viewMatchesPub_of_preparePackedParse
#print axioms AspisRRPageOut3PrepParse.viewMatchesPub_of_preparePackedParse
end
