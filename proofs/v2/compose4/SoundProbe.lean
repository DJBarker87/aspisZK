import compose.Security
import compose4.Isolation

namespace V2.Compose.Step3
open Lean

run_cmd do
  let env ← getEnv
  for n in [`V2.Compose.stackHeightLivenessRow, `V2.Compose.clearReturnDataLivenessRow,
      `V2.Compose.Linked.Withdrawal.sysvarLivenessRow,
      `V2.Compose.Step3.stackHeightLivenessRow, `V2.Compose.Step3.clearReturnDataLivenessRow,
      `V2.Compose.Step3.Linked.Withdrawal.sysvarLivenessRow, `V2.Compose.Step3.Checks,
      `V2.Compose.Step3.Transfer, `V2.Compose.Step3.TaggedReturn, `V2.Compose.Step3.Fixture] do
    if env.contains n then throwError "unexpected witness dependency {n}"

#check @Experiment.sound
#print axioms Experiment.sound
#print axioms Experiment.authorised_of_spend
end V2.Compose.Step3
