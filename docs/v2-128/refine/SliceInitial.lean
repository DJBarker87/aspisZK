import SliceWrites
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_types

theorem domain_lengths : Slice.len r1_wire.DOMAIN = 42#usize ∧ Slice.len DOMAIN_TAG = 26#usize ∧
    r1_wire.DOMAIN.val.length = 42 ∧ DOMAIN_TAG.val.length = 26 := by
  rw [r1_wire.DOMAIN,DOMAIN_TAG]
  exact ⟨UScalar.val_eq_imp _ _ rfl,UScalar.val_eq_imp _ _ rfl,rfl,rfl⟩

set_option maxRecDepth 4096 in
theorem state_supplied {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (b : Slice U8) (s : SolanaDigest) (x : Bytes)
    (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    {a ks c} (sizes : SliceSizes c)
    (run : Returns H (Observed.read_state_f5_with_slices pub (some c) b s) (.Ok a) ks) :
    ks.head? = some (Pin3Wire.pin3Header ++ supplied pub c ++ slice x 16 32) := by
  unfold Observed.read_state_f5_with_slices at run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  split at run
  · simp [returns_pure] at run
  obtain ⟨root,read,run⟩ := (returns_local h).mp run
  obtain ⟨ld,lt,dl,tl⟩ := domain_lengths
  have size := total_length sizes
  unfold total at size
  simp only [Aeneas.Std.lift,returns_ok,size,ld,lt,
    usize_wrapping_add_eq 0#usize 42#usize 42#usize rfl] at run
  obtain ⟨⟨_,_⟩,a,run⟩ := (returns_local h).mp run
  obtain ⟨_,b₁,run⟩ := (returns_local h).mp run
  simp only [returns_ok,usize_wrapping_add_eq 42#usize 26#usize 68#usize rfl] at run
  obtain ⟨⟨_,_⟩,d,run⟩ := (returns_local h).mp run
  obtain ⟨_,e,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_,f,run⟩ := (returns_local h).mp run
  simp only [returns_ok,usize_wrapping_add_eq 68#usize 1#usize 69#usize rfl,usize_wrapping_add_eq 69#usize 4#usize 73#usize rfl] at run
  obtain ⟨⟨_,_⟩,g,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_,i,run⟩ := (returns_local h).mp run
  simp only [returns_ok,usize_wrapping_add_eq 73#usize 8#usize 81#usize rfl] at run
  obtain ⟨⟨_,_⟩,k,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_,l,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_,m,run⟩ := (returns_local h).mp run
  obtain ⟨⟨_,_⟩,n,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_,o,run⟩ := (returns_local h).mp run
  obtain ⟨⟨_,_⟩,p,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨_,q,run⟩ := (returns_local h).mp run
  obtain ⟨hdr,r,run⟩ := (returns_local h).mp run
  simp only [returns_ok] at run
  obtain ⟨post,start,_⟩ := returns_hash h run
  have h₁ := wrote_prefix (p := []) (by simp) a b₁ (by simp [dl]) (by decide)
  have h₂ := wrote_prefix h₁ d e (by simp [tl]) (by decide)
  have h₃ := wrote_byte h₂ f (by decide)
  have h₄ := wrote_prefix (i := 69#usize) h₃ g i (by simp) (by decide)
  have h₅ := wrote_prefix h₄ k l (by simp) (by decide)
  have h₆ := wrote_byte (p := []) (by simp) m (by decide)
  have h₇ := wrote_prefix (i := 1#usize) h₆ n o (by simp) (by decide)
  have h₈ := wrote_prefix h₇ p q (by simp) (by decide)
  rw [List.take_of_length_le (by simp)] at h₈
  have hu := read_header r
  rw [UScalar.ofNatCore_val_eq] at h₅
  rw [start,List.head?_cons]
  simp only [keyBytes,Array.val_to_slice,Array.make_val,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,hu,h₅,h₈,root_prefix b root x wire len read]
  rw [← domain_header,← show bytes (core.num.U32.to_le_bytes 2037#u32).val = le32 2037 from word_bytes _]
  simp only [supplied,identifier,laneBytes,Array.make_val,List.nil_append,
    bytes,List.map_append,List.append_assoc]
  rfl

#print axioms domain_lengths
#print axioms state_supplied
end
end V2.Refine
