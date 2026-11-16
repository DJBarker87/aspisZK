module
public import AspisX1Probe
public import AspisX2Probe
open Lean Elab Command
set_option pp.fullNames true
#check AspisX1.solana_pubkey.Pubkey
#check AspisX2.solana_pubkey.Pubkey
#check AspisX1.solana_pubkey.Pubkey.new_from_array
#check AspisX2.solana_pubkey.Pubkey.new_from_array
run_cmd do
  let env ← getEnv
  for (pat, _, info) in Aeneas.Extract.rustTypes.ext.getState env do
    if pat == "solana_pubkey::Pubkey" then logInfo m!"TYPE-REG {pat} {info.extract}"
  for (pat, _, info) in Aeneas.Extract.rustFuns.ext.getState env do
    if pat == "solana_pubkey::{solana_pubkey::Pubkey}::new_from_array" then logInfo m!"FUN-REG {pat} {info.extract}"
