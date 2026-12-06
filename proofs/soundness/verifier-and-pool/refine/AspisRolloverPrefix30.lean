import AspisGenesisPrefix27

/-! Round 30. The 96-byte one-root prefix written to the fresh page of the
rollover (page number 1, first sequence 256, filled 1) by
`new_root_page_prefix_one_v1`, as a symbolic byte list: generic header
(page number, first sequence, filled count) and one canonical digest encoding.
The lane key bytes come from one `Pubkey.to_bytes` observation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.Pool
open AspisRefine.PoolHash27

def Header30 (laneBytes : Array U8 32#usize) (pn fs : U64) (filled : U16) : List U8 :=
  [65#u8,83#u8,80#u8,82#u8,1#u8,8#u8,1#u8,0#u8] ++ laneBytes.val ++
    (core.num.U64.to_le_bytes pn).val ++ (core.num.U64.to_le_bytes fs).val ++
    (core.num.U16.to_le_bytes filled).val ++ List.replicate 6 (0#u8)

def PagePrefixOne30 (laneBytes : Array U8 32#usize) (pn fs : U64) (filled : U16)
    (first : Array U8 32#usize) : List U8 :=
  Header30 laneBytes pn fs filled ++ first.val

attribute [local step] to_bytes_spec27

theorem header_probe30 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (pn fs : U64) (filled : U16)
    (keyBytes : solana_pubkey.Pubkey.to_bytes key = .ok laneBytes) :
    history.root_page_header_bytes_v1 key pn fs filled ⦃ out => out.val = Header30 laneBytes pn fs filled ⦄ := by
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
    history.PAGE_FILLED_OFFSET,Array.set_val_eq,Array.repeat_val,Array.to_slice,Slice.from_val,Header30,
    UScalar.ofNatCore_val_eq]
  have ll : laneBytes.val.length = 32 := by simp
  have l8a : (core.num.U64.to_le_bytes pn).val.length = 8 := by simp
  have l8b : (core.num.U64.to_le_bytes fs).val.length = 8 := by simp
  have l2 : (core.num.U16.to_le_bytes filled).val.length = 2 := by simp
  simp [-List.reduceReplicate,List.setSlice!,Array.repeat_val,Array.make_val,List.take_append,List.drop_append,List.take_take,
    List.append_assoc,ll,l8a,l8b,l2,aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_MAGIC,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_VERSION,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY_LOG2,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,replicate_set_head3,
    List.take_of_length_le,Array.to_slice]
  simp [core.num.U64.to_le_bytes,core.num.U16.to_le_bytes]

theorem header_spec30 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes key = .ok laneBytes) (pn fs : U64) (filled : U16) :
    history.root_page_header_bytes_v1 key pn fs filled ⦃ out => out.val = Header30 laneBytes pn fs filled ⦄ :=
  header_probe30 key laneBytes pn fs filled keyBytes

attribute [local step] header_spec30 encode_spec27

theorem prefix_probe30 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes key = .ok laneBytes) (pn fs : U64) (root : Digest12) :
    history.new_root_page_prefix_one_v1 key pn fs root
      ⦃ out => out.val = PagePrefixOne30 laneBytes pn fs 1#u16 (digestEncoderBytes root) ⦄ := by
  unfold history.new_root_page_prefix_one_v1
  simp only [prefix96_27,bind_ok]
  step*
  all_goals try (subst_vars; simp only [history.PAGE_ROOTS_OFFSET,Slice.length,Array.length_eq,
    UScalar.ofNatCore_val_eq,Array.to_slice,Slice.from_val] at *; scalar_tac)
  simp only [s3_post2,s5_post,s4_post,a1_post,s_post2,s2_post,s1_post,a_post,
    history.PAGE_ROOTS_OFFSET,Array.repeat_val,Array.to_slice,Slice.from_val,UScalar.ofNatCore_val_eq]
  have hl : (Header30 laneBytes pn fs 1#u16).length = 64 := by simp [Header30]
  have d1 : (digestEncoderBytes root).val.length = 32 := by simp
  simp [-List.reduceReplicate,List.setSlice!,List.take_append,List.drop_append,List.take_take,
    List.append_assoc,hl,d1,PagePrefixOne30,List.take_of_length_le]

/-- The emitted constructor of the one-root prefix returns exactly the header
(page number, first sequence, filled 1) followed by the root's canonical
encoding, given one `Pubkey.to_bytes` observation for the lane key. -/
theorem prefix_one30 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes key = .ok laneBytes) (pn fs : U64) (root : Digest12) :
    ∃ out : Array U8 96#usize,
      history.new_root_page_prefix_one_v1 key pn fs root = .ok out ∧
      out.val = PagePrefixOne30 laneBytes pn fs 1#u16 (digestEncoderBytes root) := by
  obtain ⟨out,he,hv⟩ := spec_result (prefix_probe30 key laneBytes keyBytes pn fs root)
  exact ⟨out,he,hv⟩

#print axioms header_probe30
#print axioms prefix_one30
end AspisRefine.PoolHash30
end
