import R2LEffectsExpanderRejection

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 500000

/-- Bounded domain literal, independent of any recurrence evaluation. -/
theorem mask_expand_ascii :
    "aspis:state-only:private-mask-expand:v1".toUTF8.toList =
      ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,109,97,115,107,45,101,120,112,97,110,100,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:private-mask-expand:v1".toUTF8.size = 39 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem mask_expand_domain_bytes :
    MASK_EXPAND_DOMAIN.val.map sourceByte = ascii "aspis:state-only:private-mask-expand:v1" := by
  simp only [MASK_EXPAND_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,mask_expand_ascii]
  decide

/-- Bounded domain literal, independent of any recurrence evaluation. -/
theorem source_expand_ascii :
    "aspis:state-only:profile21:source-expand:v1".toUTF8.toList =
      ([97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,111,102,105,108,101,50,49,58,115,111,117,114,99,101,45,101,120,112,97,110,100,58,118,49] : List UInt8) := by
  have size : "aspis:state-only:profile21:source-expand:v1".toUTF8.size = 43 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size,Nat.reduceLT,Nat.reduceAdd,ite_true,ite_false])
  decide

theorem source_expand_domain_bytes :
    PROFILE21_SOURCE_EXPAND_DOMAIN.val.map sourceByte = ascii "aspis:state-only:profile21:source-expand:v1" := by
  simp only [PROFILE21_SOURCE_EXPAND_DOMAIN,Array.to_slice,Slice.from_val,Array.make_val,ascii,source_expand_ascii]
  decide

private theorem le_succ (n k : Nat) :
    le n (k + 1) = ⟨n % 256, Nat.mod_lt _ (by omega)⟩ :: le (n / 256) k := by
  unfold le
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · apply Fin.ext; simp
  · apply List.map_congr_left
    intro i _
    apply Fin.ext
    simp only [Function.comp_apply, Nat.pow_succ', Nat.div_div_eq_div_mul]

private theorem toLEBytes_map_sourceByte : ∀ (k : Nat) (b : BitVec (8 * k)),
    b.toLEBytes.map (fun x => sourceByte (UScalar.mk (ty := .U8) x)) = le b.toNat k
  | 0, b => by
    simp [BitVec.toLEBytes, le]
  | k + 1, b => by
    have hw : 8 * (k + 1) > 0 := by omega
    have hsub : 8 * (k + 1) - 8 = 8 * k := by omega
    rw [BitVec.toLEBytes, if_pos hw, List.map_cons, le_succ]
    congr 1
    · apply Fin.ext
      change (b.setWidth 8).toNat % 256 = b.toNat % 256
      rw [BitVec.toNat_setWidth]
      norm_num
    · have hcast : ∀ {m n : Nat} (h : m = n) (x : BitVec (8 * (k + 1))),
          (x.setWidth m).toLEBytes = (x.setWidth n).toLEBytes := by
        intro m n h x; subst h; rfl
      rw [hcast hsub, toLEBytes_map_sourceByte k ((b >>> 8).setWidth (8 * k))]
      have hval : ((b >>> 8).setWidth (8 * k)).toNat = b.toNat / 256 := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hlt : b.toNat < 2 ^ (8 * (k + 1)) := b.isLt
        have hdiv : b.toNat / 2 ^ 8 < 2 ^ (8 * k) := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num)]
          have hpow : 2 ^ (8 * k) * 2 ^ 8 = 2 ^ (8 * (k + 1)) := by
            rw [← Nat.pow_add]
            rfl
          omega
        simpa using Nat.mod_eq_of_lt hdiv
      rw [hval]

/-- Eight symbolic counter bytes, not a concrete large-numeral reduction. -/
theorem expander_counter_bytes (counter : U64) :
    (core.num.U64.to_le_bytes counter).val.map sourceByte = le counter.val 8 := by
  simp only [core.num.U64.to_le_bytes, Array.from_val, List.map_map]
  exact toLEBytes_map_sourceByte 8 counter.bv

/-- Four symbolic little-endian bytes for U32 indices (used by leaf salt). -/
theorem u32_le_bytes (index : U32) :
    (core.num.U32.to_le_bytes index).val.map sourceByte = le index.val 4 := by
  simp only [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
  exact toLEBytes_map_sourceByte 4 index.bv

/-- Exact model address for a SeedExpander refill block. -/
theorem mask_expand_model_address (seed : State) (counter : U64) :
    digestAddress (expanderParts MASK_EXPAND_DOMAIN (sourceState seed) counter) =
      (ExtraFrame.expand false seed counter.val).address := by
  simp only [digestAddress,expanderParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    mask_expand_domain_bytes,expander_counter_bytes,ExtraFrame.address,Bool.false_eq_true,
    ite_false,List.append_assoc]

/-- Exact model address for a Profile21SourceExpander refill block. -/
theorem source_expand_model_address (seed : State) (counter : U64) :
    digestAddress (expanderParts PROFILE21_SOURCE_EXPAND_DOMAIN (sourceState seed) counter) =
      (ExtraFrame.expand true seed counter.val).address := by
  simp only [digestAddress,expanderParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,sourceState_bytes,
    source_expand_domain_bytes,expander_counter_bytes,ExtraFrame.address,
    ite_true,List.append_assoc]

/-- At word = 8 with model seed, maskWordProgram asks the exact model expand address. -/
theorem mask_word_model_refresh {A : Type} (self : SeedExpander Hash) (seed : State)
    (refresh : self.word = 8#usize) (seedEq : self.seed = sourceState seed)
    (next : U32 × SeedExpander Hash → Program Bytes State (Result A)) :
    maskWordProgram self next =
      .ask (ExtraFrame.expand false seed self.counter.val).address fun answer =>
        resultProgram (Material.consumeMaskBlock {self with
          counter := core.num.U64.wrapping_add self.counter 1#u64,
          block := sourceState answer, word := 0#usize}) next := by
  simp only [maskWordProgram, if_pos refresh, seedEq, mask_expand_model_address]

/-- At word = 8 with model seed under Zeroizing deref, sourceWordProgram asks the exact model expand address. -/
theorem source_word_model_refresh {A : Type} (self : Profile21SourceExpander Hash) (seed : State)
    (refresh : self.word = 8#usize)
    (derefEq : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seed = ok (sourceState seed))
    (next : U32 × Profile21SourceExpander Hash → Program Bytes State (Result A)) :
    sourceWordProgram self next =
      .ask (ExtraFrame.expand true seed self.counter.val).address fun answer =>
        resultProgram (Material.consumeBlock {self with
          counter := core.num.U64.wrapping_add self.counter 1#u64,
          block := sourceState answer, word := 0#usize}) next := by
  simp only [sourceWordProgram, if_pos refresh, derefEq, result_program_ok, source_expand_model_address]

/-- Acceptance and exhausted rejection both preserve the digest state. -/
theorem mask_rejection_hash {H : Type} (dg : aspis_core.digest.Digest32 H) (n : Nat) :
    ∀ (self : SeedExpander H) out,
    Material.rejectMaskM31 dg n self = ok out → out.2.hash = self.hash := by
  induction n with
  | zero =>
    intro self out returned
    simp only [Material.rejectMaskM31] at returned
    cases Result.ok_injective returned
    rfl
  | succ n ih =>
    intro self out returned
    simp only [Material.rejectMaskM31] at returned
    obtain ⟨⟨word,st⟩,hw,returned⟩ := I1.bind_returns _ _ _ returned
    have hs := mask_next_word_hash dg self (word,st) hw
    simp only [uncurry_apply_pair] at returned
    split at returned
    · cases Result.ok_injective returned; exact hs
    · exact (ih st out returned).trans hs

theorem source_rejection_hash {H : Type} (dg : aspis_core.digest.Digest32 H) (n : Nat) :
    ∀ (self : Profile21SourceExpander H) out,
    Material.rejectM31 dg n self = ok out → out.2.hash = self.hash := by
  induction n with
  | zero =>
    intro self out returned
    simp only [Material.rejectM31] at returned
    cases Result.ok_injective returned
    rfl
  | succ n ih =>
    intro self out returned
    simp only [Material.rejectM31] at returned
    obtain ⟨⟨word,st⟩,hw,returned⟩ := I1.bind_returns _ _ _ returned
    have hs := source_next_word_hash dg self (word,st) hw
    simp only [uncurry_apply_pair] at returned
    split at returned
    · cases Result.ok_injective returned; exact hs
    · exact (ih st out returned).trans hs

theorem mask_m31_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) out
    (returned : SeedExpander.m31 dg self = ok out) :
    out.2.hash = self.hash := by
  rw [Material.mask_m31] at returned
  exact mask_rejection_hash dg 16 self out returned

theorem source_m31_hash {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : Profile21SourceExpander H) out
    (returned : Profile21SourceExpander.m31 dg self = ok out) :
    out.2.hash = self.hash := by
  rw [Material.m31] at returned
  exact source_rejection_hash dg 16 self out returned

#print axioms mask_expand_model_address
#print axioms source_expand_model_address
#print axioms mask_word_model_refresh
#print axioms source_word_model_refresh
#print axioms mask_m31_hash
#print axioms source_m31_hash
end PTOP.R2L.Gm
end
