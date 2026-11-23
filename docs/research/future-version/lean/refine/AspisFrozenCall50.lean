import contracts.SPL_LEGACY_EXEC21_frozenOnlyThawClose50
import AspisFrozenVault49

/-! Round 50, part 1. Row H (`frozenOnlyThawClose50`, OWNER-DECISIONS item 27) with rows G (`freezeThawState49`, item 25) and
the custody row's packed alternative: what a successful Token instruction does to the AMOUNT observation of a frozen,
non-native vault.

* `frozen_amount50`: let the vault image before the call be frozen and non-native (`FrozenNonNative50`), the call a successful
  Token instruction, and the vault image after it 165 bytes wide (which the packed alternative of `rawCustody16` supplies).
  Then the vault's amount observation is the same after as before.
  - alternative (i) of row H (a thaw): row G, `toggle_effect49`, gives an unchanged amount;
  - alternative (ii) (a close): the data after is empty, which contradicts the width 165;
  - alternative (iii): the data after equals the data before.
  The proof uses no premise about the vault's amount, and in particular not the source's zero-balance requirement for
  closing.
* `frozenNonNative_of_shape50`: a live image of the legacy shape that is frozen is a `FrozenNonNative50` image. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix50
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix48 AspisRefine.BorrowFix49 AspisRefine.Pool.VaultCons
open AspisRefine.Pool.VaultConfig.Split11
attribute [local instance] Classical.propDecidable

theorem frozenNonNative_of_shape50 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1)
    (shape : NonNativeShape48 token a) (fz : FrozenAccount48 token a) : FrozenNonNative50 token a :=
  ⟨fz.1, fz.2.1, fz.2.2, shape.2.2⟩

theorem frozen_amount50 {exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState}
    {token key : solana_pubkey.Pubkey}
    (rowG : AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token)
    (rowH : AspisContracts.SPL_LEGACY_EXEC21.frozenOnlyThawClose50 exec token)
    (r : Receipt1) (b a : PhysicalAccountState)
    (program : r.1.program_id = token) (ran : exec r.1 b = some a)
    (frozen : FrozenNonNative50 token (b key))
    (width : (a key).copied_data.deref.val.length = 165) :
    vaultAmount1 (a key) = vaultAmount1 (b key) := by
  have bwidth : (b key).copied_data.deref.val.length = 165 := frozen.2.1
  rcases rowH r b a key program ran frozen with ⟨head, first⟩ | ⟨-, -, gone⟩ | ⟨-, data⟩
  · obtain ⟨-, x, hx, -, y, hy, -, eq, -⟩ := toggle_effect49 (key := key) rowG r b a 11#u8
      program ran head first (Or.inr rfl) bwidth
    rw [hx, hy]
    congr 1
  · rw [gone] at width
    simp at width
  · exact AspisRefine.BorrowFix7Proof.data_amount7 _ _ data

#print axioms frozenNonNative_of_shape50
#print axioms frozen_amount50
end AspisRefine.BorrowFix50
end
