import I3PoseidonFullPowerLoop
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

theorem packed_full_power_loop_attachment
    (iter : core.ops.range.Range Usize) (state constants : Array aspis_core.field.QM31 16#usize) :
    aspis_statement.state_only_poseidon.full_round_packed_loop iter state constants=
      aspis_statement.state_only_poseidon.full_round_loop iter state constants := by
  unfold aspis_statement.state_only_poseidon.full_round_packed_loop aspis_statement.state_only_poseidon.full_round_loop
  congr 1

#print axioms packed_full_power_loop_attachment
end I3
