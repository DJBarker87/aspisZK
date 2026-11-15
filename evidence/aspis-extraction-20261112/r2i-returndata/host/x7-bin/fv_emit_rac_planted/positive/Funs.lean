-- Lane R2F: planted POSITIVE cases for fv_emit_read_after_call.py (gate viii'), in the form Aeneas emits. Each root
-- reads an account (a field projection or a read external) after a cross-program call, a CPI read boundary or a write
-- boundary on some path; the gate must report every one. Not compiled (the shapes matter, not the types).
namespace PlantedRac

/-- a helper that reads a flag -/
def test.reads_flag (ai : solana_account_info.AccountInfo) : Result Bool := do
  ok ai.is_signer

/-- C1: an unsigned call, then the owner field. -/
def test.c1_call_then_owner
  (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let r ← solana_program.program.invoke ix infos
  match r with
  | core.result.Result.Ok _ =>
    let b ← core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey ai.owner ai.key
    ok (core.result.Result.Ok ())
  | core.result.Result.Err e => ok (core.result.Result.Err e)

/-- C2: a signed call, then the data length of ANOTHER account (the gate is not account-sensitive). -/
def test.c2_signed_call_then_other_data_len
  (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (seeds : Slice (Slice (Slice Std.U8))) (other : solana_account_info.AccountInfo) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let r ← solana_program.program.invoke_signed ix infos seeds
  let n ← solana_account_info.AccountInfo.data_len other
  ok r

/-- C3: a call on one branch only, then a data borrow after the join. -/
def test.c3_call_on_branch_then_borrow
  (b : Bool) (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let r ←
    if b
    then solana_program.program.invoke ix infos
    else ok (core.result.Result.Ok ())
  let (r1, _) ← solana_account_info.AccountInfo.try_borrow_data ai
  ok r

/-- C4: a call, then a call of a definition that reads a flag. -/
def test.c4_call_then_reader
  (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let r ← solana_program.program.invoke ix infos
  let f ← test.reads_flag ai
  ok r

/-- C5: a CPI read boundary, then the lamports read external. -/
def test.c5_boundary_then_lamports
  (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
  := do
  let r ← account_write.invoke_copy_v1 ix infos 0#usize
  let l ← solana_account_info.AccountInfo.impl.lamports ai
  ok r

/-- C6: the call made by a runtime instance method through the trait parameter, then a flag read. -/
structure test.Runtime (Self : Type _) where
  call : Self → solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Result ((core.result.Result Unit solana_program_error.ProgramError) × Self)

def test.SolanaRuntime.Insts.TestRuntime.call
  (self : test.SolanaRuntime) (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × test.SolanaRuntime) := do
  let r ← solana_program.program.invoke ix infos
  ok (r, self)

@[reducible]
def test.SolanaRuntime.Insts.TestRuntime : test.Runtime test.SolanaRuntime := {
  call := test.SolanaRuntime.Insts.TestRuntime.call
}

def test.c6_instance_call_then_read
  {R : Type} (RuntimeInst : test.Runtime R) (runtime : R)
  (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × R)
  := do
  let (r, runtime1) ← RuntimeInst.call runtime ix infos
  if ai.executable
  then ok (r, runtime1)
  else ok (r, runtime1)

/-- C7: a write boundary, then the writable flag (field reads now count after writes too). -/
def test.c7_write_then_flag
  (ai : solana_account_info.AccountInfo) (s : Slice Std.U8) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let r ← account_write.write_account_data_v1 ai 0#usize 8#usize s
  if ai.is_writable
  then ok r
  else ok r

/-- C8: a call, then a field of a tuple component (`p.1.owner`). -/
def test.c8_call_then_tuple_field
  (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (p : (Std.U8 × solana_account_info.AccountInfo)) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let r ← solana_program.program.invoke ix infos
  let o := p.1.owner
  ok r

/-- C9 (loop body): reads the data emptiness, then calls; the loop runs it again. -/
def test.c9_loop.body
  (i : Std.Usize) (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result (ControlFlow Std.Usize Unit)
  := do
  let e ← solana_account_info.AccountInfo.data_is_empty ai
  let r ← solana_program.program.invoke ix infos
  ok (cont (i + 1#usize))

def test.c9_loop
  (i : Std.Usize) (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  (ai : solana_account_info.AccountInfo) :
  Result Unit
  := do
  loop
    (fun i1 =>
      test.c9_loop.body i1 ix infos ai)
    i

end PlantedRac
