import AspisGenesisTargets27
import AspisPoolHashPageWire3

/-! Round 27. The 128-byte two-root prefix written to the fresh genesis page
by new_root_page_prefix_two_v1, as a symbolic byte list. The lane key bytes
come from one SDK observation (Pubkey.to_bytes); the digest bytes are the
emitted digest encoder's results. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash27
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.Pool

def PagePrefix27 (laneBytes first second : Array U8 32#usize) : List U8 :=
  [65#u8,83#u8,80#u8,82#u8,1#u8,8#u8,1#u8,0#u8] ++ laneBytes.val ++
    List.replicate 16 (0#u8) ++ [2#u8,0#u8] ++ List.replicate 6 (0#u8) ++ first.val ++ second.val

def Header27 (laneBytes : Array U8 32#usize) : List U8 :=
  [65#u8,83#u8,80#u8,82#u8,1#u8,8#u8,1#u8,0#u8] ++ laneBytes.val ++
    List.replicate 16 (0#u8) ++ [2#u8,0#u8] ++ List.replicate 6 (0#u8)

theorem to_bytes_spec27 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (h : solana_pubkey.Pubkey.to_bytes key = .ok laneBytes) :
    solana_pubkey.Pubkey.to_bytes key ⦃ out => out = laneBytes ⦄ := by
  rw [h]; exact (spec_ok _).mpr rfl

attribute [local step] to_bytes_spec27

theorem header_probe27 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes key = .ok laneBytes) :
    history.root_page_header_bytes_v1 key (0#u64) (0#u64) (2#u16) ⦃ out => out.val = Header27 laneBytes ⦄ := by
  unfold history.root_page_header_bytes_v1
  step*
  all_goals try (simp only [history.PAGE_POOL_OFFSET,history.PAGE_NUMBER_OFFSET,history.PAGE_FIRST_SEQUENCE_OFFSET,
    history.PAGE_FILLED_OFFSET]; scalar_tac)
  all_goals try (subst_vars; simp only [history.PAGE_POOL_OFFSET,history.PAGE_NUMBER_OFFSET,
    history.PAGE_FIRST_SEQUENCE_OFFSET,history.PAGE_FILLED_OFFSET,Slice.length,Array.length_to_slice,
    Array.length_eq,UScalar.ofNatCore_val_eq,Array.to_slice,Slice.from_val] at *; scalar_tac)
  simp only [s12_post2,s14_post,s13_post,a3_post,s11_post,s10_post,a2_post,s9_post2,s8_post,s7_post,a1_post,
    s6_post2,s5_post,s4_post,s3_post2,header4_post,header3_post,header2_post,s_post2,s2_post,s1_post,a_post,
    history.PAGE_POOL_OFFSET,history.PAGE_NUMBER_OFFSET,history.PAGE_FIRST_SEQUENCE_OFFSET,
    history.PAGE_FILLED_OFFSET,Array.set_val_eq,Array.repeat_val,Array.to_slice,Slice.from_val,Header27,
    UScalar.ofNatCore_val_eq]
  have ll : laneBytes.val.length = 32 := by simp
  simp [-List.reduceReplicate,List.setSlice!,Array.repeat_val,Array.make_val,List.take_append,List.drop_append,List.take_take,
    List.append_assoc,ll,aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_MAGIC,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_VERSION,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY_LOG2,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,replicate_set_head3,
    List.take_of_length_le,Array.to_slice]
  simp [BitVec.toLEBytes]
  decide

#print axioms header_probe27

theorem prefix96_27 : history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES = .ok 96#usize := by
  unfold history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES history.PAGE_ROOTS_OFFSET
  have hs : (64#usize + 32#usize : Result Usize) ⦃ z => z = 96#usize ⦄ := by
    step*
  obtain ⟨z,h,rfl⟩ := spec_result hs
  exact h

theorem prefix128_27 : history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES = .ok 128#usize := by
  unfold history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES history.PAGE_ROOTS_OFFSET
  have hs : (64#usize + 64#usize : Result Usize) ⦃ z => z = 128#usize ⦄ := by
    step*
  obtain ⟨z,h,rfl⟩ := spec_result hs
  exact h

theorem header_spec27 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes key = .ok laneBytes) :
    history.root_page_header_bytes_v1 key (0#u64) (0#u64) (2#u16) ⦃ out => out.val = Header27 laneBytes ⦄ :=
  header_probe27 key laneBytes keyBytes

theorem encode_spec27 (d : Digest12) :
    aspis_statement.atomic_statement.encode_digest_canonical d ⦃ out => out = digestEncoderBytes d ⦄ := by
  rw [digest_encoder_returns d]; exact (spec_ok _).mpr rfl

attribute [local step] header_spec27 encode_spec27

theorem prefix_probe27 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes key = .ok laneBytes) (first second : Digest12) :
    history.new_root_page_prefix_two_v1 key (0#u64) (0#u64) first second
      ⦃ out => out.val = PagePrefix27 laneBytes (digestEncoderBytes first) (digestEncoderBytes second) ⦄ := by
  unfold history.new_root_page_prefix_two_v1
  simp only [prefix96_27,prefix128_27,bind_ok]
  step*
  all_goals try (subst_vars; simp only [history.PAGE_ROOTS_OFFSET,Slice.length,Array.length_eq,
    UScalar.ofNatCore_val_eq,Array.to_slice,Slice.from_val] at *; scalar_tac)
  simp only [s6_post2,s8_post,s7_post,a2_post,s3_post2,s5_post,s4_post,a1_post,s_post2,s2_post,s1_post,a_post,
    history.PAGE_ROOTS_OFFSET,Array.repeat_val,Array.to_slice,Slice.from_val,UScalar.ofNatCore_val_eq]
  have hl : (Header27 laneBytes).length = 64 := by simp [Header27]
  have d1 : (digestEncoderBytes first).val.length = 32 := by simp
  have d2 : (digestEncoderBytes second).val.length = 32 := by simp
  simp [-List.reduceReplicate,List.setSlice!,List.take_append,List.drop_append,List.take_take,
    List.append_assoc,hl,d1,d2,PagePrefix27,Header27,List.take_of_length_le]

/-- The emitted constructor of the two-root prefix returns exactly the 128 bytes
header ++ lane key ++ first root encoding ++ second root encoding, given one
Pubkey.to_bytes observation for the lane key. -/
theorem prefix_two27 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes key = .ok laneBytes) (first second : Digest12) :
    ∃ out : Array U8 128#usize,
      history.new_root_page_prefix_two_v1 key (0#u64) (0#u64) first second = .ok out ∧
      out.val = PagePrefix27 laneBytes (digestEncoderBytes first) (digestEncoderBytes second) := by
  obtain ⟨out,he,hv⟩ := spec_result (prefix_probe27 key laneBytes keyBytes first second)
  exact ⟨out,he,hv⟩

#print axioms prefix_probe27
#print axioms prefix_two27
end AspisRefine.PoolHash27
end
