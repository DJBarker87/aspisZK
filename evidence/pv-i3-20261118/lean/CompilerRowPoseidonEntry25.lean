import CompilerRowPoseidonRows25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false

/-- A successful emitted private-transfer compile return implies the Poseidon round relation on
every one of its 57 written blocks (values of the registry bank, mod the writer's modulus). -/
theorem poseidon_rows_transfer25 (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    PoseidonRows25 c :=
  poseidon_rows_of_storage25 platform c (transfer_storage p w ctx s c h)

/-- Same for the withdrawal entry. -/
theorem poseidon_rows_withdrawal25 (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    PoseidonRows25 c :=
  poseidon_rows_of_storage25 platform c (withdrawal_storage p w ctx s c h)

end I2
