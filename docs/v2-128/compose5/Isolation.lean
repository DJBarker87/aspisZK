import compose4.SoundProbe

open Lean
-- The imports end at the security statements, before the witness module.
run_cmd do
  let env ← getEnv
  let ns := `V2.Compose.Step3.Capture
  for (n, _) in env.constants do
    if ns.isPrefixOf n then throwError "unexpected witness declaration {n}"

#print axioms V2.Funds10.processAtW24_sound
#print axioms V2.Compose.Experiment.sound
#print axioms V2.Compose.Experiment.authorised_of_spend
