import AspisSequence45
import AspisWitness44
import AspisWithdrawWire24

/-! Round 45, part 6a. Generic lemmas for a witness in which the vault's eight amount bytes change
(a transfer INTO the vault).

* `withAmount45 img amt`: the image `img` with bytes [64,72) replaced by `amt` (a 165-byte image and an
  eight-byte replacement).
* `replace_len45`, `replace_amount45`: width stays 165, the decoded amount is `littleEndian1 amt`.
* `replace_packed45`: the replacement is a `PackedEffect11` of the old image (same owner, same bytes
  outside [64,72), same state byte), hence `replace_config45` (custody configuration bytes unchanged) and
  `replace_live45` (live byte unchanged).
* `amountOf45`: the amount of a 165-byte image fits in 64 bits (`amount_lt44`), and `U64` images:
  `le_amount45` the eight little-endian bytes of a `U64` decode to its value. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.BorrowFix44
attribute [local instance] Classical.propDecidable

theorem replace_len45 (bytes amt : List U8) (hb : bytes.length = 165) (ha : amt.length = 8) :
    (replaceAmount bytes amt).length = 165 := by
  simp [replaceAmount, hb, ha]

def withAmount45 (img : account_write.AccountCopyV1) (amt : List U8)
    (hb : img.copied_data.deref.val.length = 165) (ha : amt.length = 8) : account_write.AccountCopyV1 :=
  {img with copied_data := ⟨Slice.from (replaceAmount img.copied_data.deref.val amt) (by
    have := replace_len45 _ _ hb ha
    scalar_tac)⟩}

theorem withAmount_bytes45 (img : account_write.AccountCopyV1) (amt : List U8)
    (hb : img.copied_data.deref.val.length = 165) (ha : amt.length = 8) :
    (withAmount45 img amt hb ha).copied_data.deref.val = replaceAmount img.copied_data.deref.val amt := by
  simp only [withAmount45, alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val]

theorem withAmount_owner45 (img : account_write.AccountCopyV1) (amt : List U8)
    (hb : img.copied_data.deref.val.length = 165) (ha : amt.length = 8) :
    (withAmount45 img amt hb ha).copied_owner = img.copied_owner := rfl

theorem replace_amount45 (img : account_write.AccountCopyV1) (amt : List U8)
    (hb : img.copied_data.deref.val.length = 165) (ha : amt.length = 8) :
    vaultAmount1 (withAmount45 img amt hb ha) = some (littleEndian1 amt) := by
  have len : (withAmount45 img amt hb ha).copied_data.deref.val.length = 165 := by
    rw [withAmount_bytes45]; exact replace_len45 _ _ hb ha
  have hmid : ((withAmount45 img amt hb ha).copied_data.deref.val.drop 64).take 8 = amt := by
    rw [withAmount_bytes45]
    have h64 : (img.copied_data.deref.val.take 64).length = 64 := by simp [hb]
    simp [replaceAmount, List.drop_append, h64, ha]
  simp only [vaultAmount1, len, if_true, hmid]

theorem replace_packed45 (img : account_write.AccountCopyV1) (amt : List U8)
    (hb : img.copied_data.deref.val.length = 165) (ha : amt.length = 8) :
    PackedEffect11 img (withAmount45 img amt hb ha) := by
  obtain ⟨-, head, oa, na, d, t, os, ns, hl, ol, nl, dl, tl, b, a⟩ := packed_refl44 img hb
  have bytes : img.copied_data.deref.val = packed11 head oa d os t := by
    rw [b]
  refine ⟨rfl, head, oa, amt, d, t, os, os, hl, ol, ha, dl, tl, bytes, ?_⟩
  rw [withAmount_bytes45, bytes]
  simp [replaceAmount, packed11, List.take_append, List.drop_append, hl, ol, dl]

theorem replace_config45 (img : account_write.AccountCopyV1) (amt : List U8)
    (hb : img.copied_data.deref.val.length = 165) (ha : amt.length = 8) :
    custodyConfigurationBytes (withAmount45 img amt hb ha) = custodyConfigurationBytes img :=
  packed_effect_custody11 _ _ (replace_packed45 img amt hb ha)

theorem replace_state45 (img : account_write.AccountCopyV1) (amt : List U8)
    (hb : img.copied_data.deref.val.length = 165) (ha : amt.length = 8) :
    stateByte11 (withAmount45 img amt hb ha) = stateByte11 img := by
  obtain ⟨-, head, oa, na, d, t, os, ns, hl, ol, nl, dl, tl, b, a⟩ := packed_refl44 img hb
  have bytes : img.copied_data.deref.val = packed11 head oa d os t := by
    rw [b]
  have e1 := packed_state11 img head oa d t os hl ol dl bytes
  have eq2 : (withAmount45 img amt hb ha).copied_data.deref.val = packed11 head amt d os t := by
    rw [withAmount_bytes45, bytes]
    simp [replaceAmount, packed11, List.take_append, List.drop_append, hl, ol, dl]
  rw [e1]
  exact packed_state11 _ head amt d t os hl ha dl eq2

theorem replace_live45 (img : account_write.AccountCopyV1) (amt : List U8)
    (hb : img.copied_data.deref.val.length = 165) (ha : amt.length = 8) (live : Live11 img) :
    Live11 (withAmount45 img amt hb ha) := by
  unfold Live11 at *
  rw [replace_state45]; exact live

theorem le_amount45 (n : Nat) (h : n < 2 ^ 64) :
    ∃ x : U64, x.val = n ∧ (core.num.U64.to_le_bytes x).val.length = 8 ∧
      littleEndian1 (core.num.U64.to_le_bytes x).val = n := by
  refine ⟨⟨BitVec.ofNat 64 n⟩, ?_, ?_, ?_⟩
  · show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  · have := (core.num.U64.to_le_bytes ⟨BitVec.ofNat 64 n⟩).length_eq
    simpa using this
  · have := AspisRefine.BorrowFix24.amount_wire24 ⟨BitVec.ofNat 64 n⟩
    rw [this]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

#print axioms replace_len45
#print axioms withAmount_bytes45
#print axioms replace_amount45
#print axioms replace_packed45
#print axioms replace_config45
#print axioms replace_state45
#print axioms replace_live45
#print axioms le_amount45
end AspisRefine.BorrowFix45
end
