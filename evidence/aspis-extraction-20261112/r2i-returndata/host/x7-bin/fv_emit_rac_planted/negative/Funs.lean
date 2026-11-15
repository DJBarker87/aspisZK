-- Lane R2F: planted NEGATIVE cases for fv_emit_read_after_call.py (gate viii'). Each root reads every account field it
-- needs before its first call or boundary, and after it uses only the boundary's returned values (fields named
-- copied_*) and account keys. The gate must pass all of them.
namespace PlantedRacNeg

/-- N4: reads first, then the call, then only values. -/
def test.n4_reads_then_call
  (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let o := ai.owner
  let w := ai.is_writable
  let n ← solana_account_info.AccountInfo.data_len ai
  let r ← solana_program.program.invoke ix infos
  if w
  then ok r
  else ok r

/-- N5: a CPI read boundary, then its returned values and a key. -/
def test.n5_boundary_values
  (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let r ← account_write.invoke_copy_v1 ix infos 0#usize
  match r with
  | core.result.Result.Ok copy =>
    let b ← core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey copy.copied_owner ai.key
    let n := copy.copied_data
    ok (core.result.Result.Ok ())
  | core.result.Result.Err e => ok (core.result.Result.Err e)

/-- N6: a call on one branch, a read on the other, nothing after the join. -/
def test.n6_exclusive_branches
  (b : Bool) (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  if b
  then solana_program.program.invoke ix infos
  else
    let n ← solana_account_info.AccountInfo.data_len ai
    ok (core.result.Result.Ok ())

end PlantedRacNeg
