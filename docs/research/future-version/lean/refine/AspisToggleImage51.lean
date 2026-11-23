import AspisWitnessLemmas45
import AspisFrozenCall50

/-! Round 51, part 3a. Freeze and thaw: the state-byte image and the instruction.

`replaceState51 bytes v` is `bytes` with byte 108 (the account state) replaced by `v`; `withState51 img v` is the image `img`
(165 bytes) with that replacement, owner and lamports kept. Facts proved here, each for any 165-byte image:
the amount, the amount bytes, the owner, the lamports and the custody configuration bytes are unchanged
(`withState_amount51`, `withState_packed51`, `withState_config51`); the state byte is `v` (`withState_stateByte51`);
the data is `img`'s data with `List.set 108 v` (`withState_set51`, the form row G speaks of); the `is_native` tag
bytes are unchanged (`withState_shape51`); `withState51 img 2` is a frozen non-native image when `img` has the legacy shape
(`withState_frozen51`) and `withState51 img 1` is not frozen (`withState_notFrozen51`).

`toggleIx51 token tag vault mint auth` is a Token-program instruction with one data byte `tag` and accounts
`vault` (writable), `mint`, `auth` (signer). `decode_toggle51`: for the tags 10 (freeze) and 11 (thaw) the adopted
decoder `instructionOp3` reads `AmountOp3.unchanged`, whatever the ancestors. `metaKey_toggle51`: its first account is `vault`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.BorrowFix44 AspisRefine.BorrowFix45 AspisRefine.BorrowFix48
attribute [local instance] Classical.propDecidable

def replaceState51 (bytes : List U8) (v : U8) : List U8 := bytes.take 108 ++ [v] ++ bytes.drop 109

theorem replaceState_len51 (bytes : List U8) (hb : bytes.length = 165) (v : U8) :
    (replaceState51 bytes v).length = 165 := by
  simp [replaceState51, hb]

theorem replaceState_set51 (bytes : List U8) (hb : bytes.length = 165) (v : U8) :
    replaceState51 bytes v = bytes.set 108 v := by
  apply List.ext_getElem
  · simp [replaceState51, hb]
  · intro i h1 h2
    simp only [replaceState51, List.getElem_append, List.length_append, List.length_take, List.length_drop, hb,
      List.length_singleton, List.getElem_take, List.getElem_drop, List.getElem_singleton, List.getElem_set]
    split_ifs <;> first | rfl | omega | (congr 1; omega) | simp_all

def withState51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) : account_write.AccountCopyV1 :=
  {img with copied_data := ⟨Slice.from (replaceState51 img.copied_data.deref.val v) (by
    have := replaceState_len51 _ hb v
    scalar_tac)⟩}

theorem withState_bytes51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    (withState51 img v hb).copied_data.deref.val = replaceState51 img.copied_data.deref.val v := by
  simp only [withState51, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val]

theorem withState_set51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    (withState51 img v hb).copied_data.deref.val = img.copied_data.deref.val.set 108 v := by
  rw [withState_bytes51, replaceState_set51 _ hb]

theorem withState_len51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    (withState51 img v hb).copied_data.deref.val.length = 165 := by
  rw [withState_bytes51]; exact replaceState_len51 _ hb v

theorem withState_owner51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    (withState51 img v hb).copied_owner = img.copied_owner := rfl

theorem withState_lamports51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    (withState51 img v hb).copied_lamports = img.copied_lamports := rfl

theorem withState_drop51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    (withState51 img v hb).copied_data.deref.val.drop 109 = img.copied_data.deref.val.drop 109 := by
  rw [withState_bytes51]
  simp only [replaceState51, List.append_assoc, List.singleton_append]
  rw [List.drop_append]
  simp [hb]

theorem withState_mid51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    ((withState51 img v hb).copied_data.deref.val.drop 64).take 8 =
      (img.copied_data.deref.val.drop 64).take 8 := by
  rw [withState_bytes51]
  simp only [replaceState51, List.append_assoc]
  rw [List.drop_append_of_le_length (by simp [hb])]
  rw [List.drop_take]
  rw [List.take_append_of_le_length (by simp [hb])]
  rw [List.take_take]
  simp [hb, List.take_drop]

theorem withState_amount51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    vaultAmount1 (withState51 img v hb) = vaultAmount1 img := by
  simp only [vaultAmount1, withState_len51 img v hb, hb, if_true, withState_mid51]

theorem withState_amountBytes51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    amountBytes3 (withState51 img v hb) = amountBytes3 img := by
  simp only [amountBytes3, withState_mid51]

theorem withState_stateByte51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    stateByte11 (withState51 img v hb) = some v := by
  rw [stateByte11, withState_bytes51]
  simp [replaceState51, hb]

theorem withState_packed51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    PackedEffect11 img (withState51 img v hb) := by
  refine ⟨rfl, (img.copied_data.deref.val.take 64), ((img.copied_data.deref.val.drop 64).take 8),
    ((img.copied_data.deref.val.drop 64).take 8), ((img.copied_data.deref.val.drop 72).take 36),
    (img.copied_data.deref.val.drop 109),
    img.copied_data.deref.val[108]'(by omega), v,
    by simp [hb], by simp [hb], by simp [hb], by simp [hb], by simp [hb], ?_, ?_⟩
  · simp only [packed11]
    apply List.ext_getElem
    · simp [hb]
    · intro i h1 h2
      simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop, hb,
        List.length_singleton, List.getElem_take, List.getElem_drop, List.getElem_singleton]
      split_ifs <;> first | rfl | (congr 1; omega) | omega
  · simp only [packed11]
    rw [withState_bytes51]
    apply List.ext_getElem
    · simp [replaceState51, hb]
    · intro i h1 h2
      simp only [replaceState51, List.getElem_append, List.length_append, List.length_take, List.length_drop, hb,
        List.length_singleton, List.getElem_take, List.getElem_drop, List.getElem_singleton]
      split_ifs <;> first | rfl | (congr 1; omega) | omega | simp_all

theorem withState_config51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) :
    custodyConfigurationBytes (withState51 img v hb) = custodyConfigurationBytes img :=
  packed_effect_custody11 _ _ (withState_packed51 img v hb)

theorem withState_live51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) (h : v = 1#u8 ∨ v = 2#u8) :
    Live11 (withState51 img v hb) := by
  unfold Live11
  rw [withState_stateByte51]
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem withState_shape51 (token : solana_pubkey.Pubkey) (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) (h : NonNativeShape48 token img) :
    NonNativeShape48 token (withState51 img v hb) :=
  ⟨h.1, withState_len51 img v hb, by rw [withState_drop51]; exact h.2.2⟩

theorem withState_frozen51 (token : solana_pubkey.Pubkey) (img : account_write.AccountCopyV1)
    (hb : img.copied_data.deref.val.length = 165) (h : NonNativeShape48 token img) :
    AspisX2.FrozenNonNative50 token (withState51 img 2#u8 hb) := by
  refine ⟨h.1, withState_len51 img _ hb, ?_, by rw [withState_drop51]; exact h.2.2⟩
  have := withState_stateByte51 img 2#u8 hb
  simpa [stateByte11] using this

theorem withState_notFrozen51 (token : solana_pubkey.Pubkey) (img : account_write.AccountCopyV1)
    (hb : img.copied_data.deref.val.length = 165) :
    ¬ AspisX2.FrozenAccount48 token (withState51 img 1#u8 hb) := by
  intro h
  have := withState_stateByte51 img 1#u8 hb
  have h2 := h.2.2
  simp only [stateByte11] at this
  rw [this] at h2
  simp at h2

def toggleIx51 (token : solana_pubkey.Pubkey) (tag : U8) (vault mint auth : solana_pubkey.Pubkey) :
    solana_instruction.Instruction :=
  { program_id := token
    accounts := ⟨Array.to_slice (Array.make 3#usize [⟨vault,false,true⟩,⟨mint,false,false⟩,⟨auth,true,false⟩])⟩
    data := ⟨Array.to_slice (Array.make 1#usize [tag])⟩ }

theorem decode_freeze51 (token vault mint auth : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) :
    instructionOp3 (toggleIx51 token 10#u8 vault mint auth, anc) = some AmountOp3.unchanged := by
  simp [instructionOp3, decodedFlow1, fallbackOp3, toggleIx51, Array.to_slice, Array.make, alloc.vec.Vec.val,
    littleEndian1]

theorem decode_thaw51 (token vault mint auth : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) :
    instructionOp3 (toggleIx51 token 11#u8 vault mint auth, anc) = some AmountOp3.unchanged := by
  simp [instructionOp3, decodedFlow1, fallbackOp3, toggleIx51, Array.to_slice, Array.make, alloc.vec.Vec.val,
    littleEndian1]

theorem metaKey_toggle51 (token : solana_pubkey.Pubkey) (tag : U8) (vault mint auth : solana_pubkey.Pubkey) :
    metaKey1 (toggleIx51 token tag vault mint auth) 0 = some vault := by
  simp [metaKey1, toggleIx51, Array.to_slice, Array.make, alloc.vec.Vec.val]

theorem head_toggle51 (token : solana_pubkey.Pubkey) (tag : U8) (vault mint auth : solana_pubkey.Pubkey) :
    (toggleIx51 token tag vault mint auth).data.slice.val.head? = some tag := by
  simp [toggleIx51, Array.to_slice, Array.make, alloc.vec.Vec.val]

#print axioms replaceState_set51
#print axioms withState_amount51
#print axioms withState_packed51
#print axioms withState_config51
#print axioms withState_live51
#print axioms withState_frozen51
#print axioms withState_notFrozen51
#print axioms decode_freeze51
#print axioms decode_thaw51
#print axioms metaKey_toggle51
#print axioms head_toggle51
end AspisRefine.BorrowFix51
end
