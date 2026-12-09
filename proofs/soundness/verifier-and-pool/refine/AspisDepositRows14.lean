import AspisDepositPageFrontier13

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10

theorem pubkeyEqTotality13_of_adopted
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    AspisContracts.SdkTypeModels.poolPubkeyEq := row

theorem asRefTotality13_of_adopted
    (row : AspisContracts.SdkTypeModels.poolAsRef10) :
    AspisContracts.SdkTypeModels.poolAsRef10 := row

/-- The two surviving round-13 premises are projections of Fixed10. -/
theorem five_premises_from_fixed14 (fixed : Fixed10) :
    AspisContracts.SdkTypeModels.poolPubkeyEq ∧
    AspisContracts.SdkTypeModels.poolAsRef10 :=
  ⟨fixed.1, fixed.2.2.2.2.1⟩

/-- The byte row gives constructor totality on arrays; its first member
relates successful to_bytes observations. It does not quantify byte returns
for every supplied key. -/
theorem key_bytes_injective14
    (row : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (p q : solana_pubkey.Pubkey) (bytes : Array U8 32#usize)
    (hp : solana_pubkey.Pubkey.to_bytes p = .ok bytes)
    (hq : solana_pubkey.Pubkey.to_bytes q = .ok bytes) : p = q := by
  exact Result.ok_injective ((row.1 p bytes hp).symm.trans (row.1 q bytes hq))

#print axioms pubkeyEqTotality13_of_adopted
#print axioms asRefTotality13_of_adopted
#print axioms five_premises_from_fixed14
#print axioms key_bytes_injective14
end AspisRefine.BorrowFix14
end
