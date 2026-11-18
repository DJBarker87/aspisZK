import AspisDepositPageFrontier13

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10

theorem sliceComparisonTotality13_of_adopted
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    AspisContracts.CoreArraySliceOps.poolSliceArrayNe := row

theorem pubkeyEqTotality13_of_adopted
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    AspisContracts.SdkTypeModels.poolPubkeyEq := row

theorem isOkAndTotality13_of_adopted
    (row : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd) :
    AspisContracts.CoreOptionResultCombinators.poolIsOkAnd := row

theorem optionResultTotality13_of_adopted
    (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10) :
    AspisContracts.CoreOptionResultCombinators.poolDeposit10 := row

theorem asRefTotality13_of_adopted
    (row : AspisContracts.SdkTypeModels.poolAsRef10) :
    AspisContracts.SdkTypeModels.poolAsRef10 := row

/-- All five round-13 premises are projections of the unchanged Fixed10. -/
theorem five_premises_from_fixed14 (fixed : Fixed10) :
    AspisContracts.CoreArraySliceOps.poolSliceArrayNe ∧
    AspisContracts.SdkTypeModels.poolPubkeyEq ∧
    AspisContracts.CoreOptionResultCombinators.poolIsOkAnd ∧
    AspisContracts.CoreOptionResultCombinators.poolDeposit10 ∧
    AspisContracts.SdkTypeModels.poolAsRef10 :=
  ⟨fixed.2.2.2.2.1, fixed.1, fixed.2.2.2.2.2.1,
    fixed.2.2.2.2.2.2.2.1, fixed.2.2.2.2.2.2.2.2.1⟩

/-- The combinator returns successfully when its supplied closure does. -/
theorem is_ok_and_relative14
    (row : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    {T E F : Type} (inst : core.ops.function.FnOnce F T Bool)
    (f : F) (v : T) (b : Bool) (closure : inst.call_once f v = .ok b) :
    core.result.Result.is_ok_and inst (core.result.Result.Ok v : core.result.Result T E) f = .ok b := by
  rw [row T E F inst (.Ok v) f]; exact closure

/-- The Default instance is an explicit caller interpretation. -/
theorem unwrap_default_relative14
    (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    {T : Type} (inst : core.default.Default T) (v : T) (returns : inst.default = .ok v) :
    core.option.Option.unwrap_or_default inst none = .ok v := by
  rw [row.1 T inst none]; exact returns

/-- The byte row gives constructor totality on arrays; its first member
relates successful to_bytes observations. It does not quantify byte returns
for every supplied key. -/
theorem key_bytes_injective14
    (row : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (p q : solana_pubkey.Pubkey) (bytes : Array U8 32#usize)
    (hp : solana_pubkey.Pubkey.to_bytes p = .ok bytes)
    (hq : solana_pubkey.Pubkey.to_bytes q = .ok bytes) : p = q := by
  exact Result.ok_injective ((row.1 p bytes hp).symm.trans (row.1 q bytes hq))

#print axioms sliceComparisonTotality13_of_adopted
#print axioms pubkeyEqTotality13_of_adopted
#print axioms isOkAndTotality13_of_adopted
#print axioms optionResultTotality13_of_adopted
#print axioms asRefTotality13_of_adopted
#print axioms five_premises_from_fixed14
#print axioms is_ok_and_relative14
#print axioms unwrap_default_relative14
#print axioms key_bytes_injective14
end AspisRefine.BorrowFix14
end
