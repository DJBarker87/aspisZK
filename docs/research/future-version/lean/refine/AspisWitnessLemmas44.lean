import AspisSequence44
import AspisVaultPhysicalWitnessTools6

/-! Round 44, part 5a. Generic lemmas for the class (d) witness (a third-party Token instruction that
leaves the vault unchanged).

* `littleEndian_lt44`: an eight-byte little-endian decoding is below 2^64.
* `config_length44`: a 165-byte image fixes the length of any image with the same custody
  configuration bytes (the configuration compares bytes [0,64), [72,108), [109,end)).
* `packed_refl44`: a 165-byte image packs onto itself (`PackedEffect11 s s`).
* `ixUi44`, `decode_ixUi44`: the legacy Token instruction with tag 21 (UiAmountToAmount family, no
  amount change); `instructionOp3` decodes it as `AmountOp3.unchanged` at any ancestry. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix44
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11
attribute [local instance] Classical.propDecidable

theorem littleEndian_lt44 : ∀ l : List U8, littleEndian1 l < 256 ^ l.length
  | [] => by simp [littleEndian1]
  | b :: bs => by
    have ih := littleEndian_lt44 bs
    have hb : b.val < 256 := by
      have := b.hBounds
      simpa using this
    simp only [littleEndian1, List.length_cons, Nat.pow_succ]
    omega

theorem amount_lt44 (a : account_write.AccountCopyV1) (n : Nat) (h : vaultAmount1 a = some n) :
    n < 2 ^ 64 := by
  unfold vaultAmount1 at h
  split_ifs at h with hl
  · injection h with h
    subst h
    have := littleEndian_lt44 ((a.copied_data.deref.val.drop 64).take 8)
    have hlen : ((a.copied_data.deref.val.drop 64).take 8).length ≤ 8 := by simp
    have : 256 ^ ((a.copied_data.deref.val.drop 64).take 8).length ≤ 256 ^ 8 :=
      Nat.pow_le_pow_right (by norm_num) hlen
    omega

theorem config_length44 (x y : account_write.AccountCopyV1)
    (h : custodyConfigurationBytes x = custodyConfigurationBytes y)
    (hy : y.copied_data.deref.val.length = 165) : x.copied_data.deref.val.length = 165 := by
  have hl := congrArg (fun p => p.2.length) h
  simp only [custodyConfigurationBytes, List.length_append, List.length_take, List.length_drop, hy] at hl
  omega

theorem packed_refl44 (s : account_write.AccountCopyV1) (h : s.copied_data.deref.val.length = 165) :
    PackedEffect11 s s := by
  refine ⟨rfl, (s.copied_data.deref.val.take 64), ((s.copied_data.deref.val.drop 64).take 8),
    ((s.copied_data.deref.val.drop 64).take 8), ((s.copied_data.deref.val.drop 72).take 36),
    (s.copied_data.deref.val.drop 109),
    s.copied_data.deref.val[108]'(by omega), s.copied_data.deref.val[108]'(by omega),
    by simp [h], by simp [h], by simp [h], by simp [h], by simp [h], ?_, ?_⟩ <;>
  · simp only [packed11]
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop, h,
        List.length_singleton, List.getElem_take, List.getElem_drop, List.getElem_singleton]
      split_ifs <;> first | rfl | (congr 1; omega) | omega

def ixUi44 (token : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  ⟨token, ⟨Slice.from [] (by scalar_tac)⟩, ⟨Slice.from [21#u8] (by scalar_tac)⟩⟩

theorem decode_ixUi44 (token : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey) :
    instructionOp3 (ixUi44 token, anc) = some AmountOp3.unchanged := by
  have hv : (ixUi44 token).data.slice.val = [21#u8] := rfl
  simp [instructionOp3, decodedFlow1, fallbackOp3, hv]

#print axioms littleEndian_lt44
#print axioms amount_lt44
#print axioms config_length44
#print axioms packed_refl44
#print axioms decode_ixUi44
end AspisRefine.BorrowFix44
end
