import f10.Projection

namespace V2.Compose.Step3
open Lean V2.Funds10 V2.Funds2.RuntimeRows24

-- Check the translated soundness target before importing any witness.
run_cmd do
  let env ← getEnv
  for n in [`V2.Compose.stackHeightLivenessRow, `V2.Compose.clearReturnDataLivenessRow,
      `V2.Compose.Linked.Withdrawal.sysvarLivenessRow,
      `V2.Compose.Step3.stackHeightLivenessRow, `V2.Compose.Step3.clearReturnDataLivenessRow,
      `V2.Compose.Step3.Linked.Withdrawal.sysvarLivenessRow, `V2.Compose.Step3.Checks,
      `V2.Compose.Step3.Transfer, `V2.Compose.Step3.TaggedReturn] do
    if env.contains n then throwError "unexpected witness dependency {n}"

example {p sys v cb rb cl s t q}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : processAtW24 p v cb cl s t (.spend q)) : AcceptedW24 p q :=
  ((processAtW24_sound sdk run).2.2 q (List.mem_singleton_self _)).1

#print axioms processAtW24_sound
#print axioms funds_pin5_w24
end V2.Compose.Step3
