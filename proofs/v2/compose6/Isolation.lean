import compose4.SoundProbe

open Lean
-- Verify that no COMPOSE5/COMPOSE6 witness, codec, or realisability declaration
-- enters the import closure of the headline security theorems.
run_cmd do
  let env ← getEnv
  for ns in [`V2.Compose.Step3.Capture, `V2.Compose.Codec, `V2.Compose.Realisability] do
    for (n, _) in env.constants do
      if ns.isPrefixOf n then
        throwError "unexpected witness dependency {n}"

#print axioms V2.Compose.Experiment.sound
#print axioms V2.Compose.Experiment.authorised_of_spend
#print axioms V2.Funds10.processAtW24_sound
#print axioms V2.Funds10.funds_pin5_w24
