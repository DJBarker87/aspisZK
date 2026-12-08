/-
F2 fidelity harness (test-only, not a proof): the runtime state of one Pool instruction and the effects of the
runtime boundary items of the emission.

State model. The account state of the run is one value (`State`): every account of the instruction by key
(lamports, owner, data, executable, rent epoch), the return data, the ordered list of effects, and the error
of an aborted cross-program call. The emitted functions are pure and their external signatures return no state:
`write_account_data_v1 : AccountInfo -> Usize -> Usize -> Slice U8 -> Result (Result Unit ProgramError)`,
`invoke : Instruction -> Slice AccountInfo -> Result (Result Unit ProgramError)`. The harness therefore threads the
state value through the run in one reference cell (`stateRef`), updated at each boundary call in call order by
the realisation of that call (the only effects of the run), and read back by the driver after the handler
returns. Reads of account data, lamports and owner by the emitted code are functions of the `AccountInfo`
value it holds (the emitted signatures give them nothing else); see FunsExternal.lean.

Fixture. The fixture (instruction, accounts before, sysvars, oracle values) is read once at program start
from the file named by the environment variable F2_FIXTURE (one line per item, hexadecimal bytes).

Sources of the semantics realised here:
- runtime CPI privilege checks: agave 4.2.1 program-runtime `InvokeContext::prepare_next_instruction`
  (an account of the callee instruction must be an account of the caller's instruction, MissingAccount;
  writable or signer only if the caller has the privilege or the key is one of the program-derived signers,
  PrivilegeEscalation) and bpf_loader 4.2.1 `syscalls/cpi.rs` (`translate_signers`: each seed set through
  `create_program_address` with the caller's program id; an account info for every instruction account,
  MissingAccount).
- System program: solana-system-program 4.2.1 `system_processor.rs` (allocate 74-109, assign 111-127,
  create_account 141-171, transfer_verified 211-238, transfer 240-260, dispatch 299-...), with the
  BorrowedAccount checks of solana-transaction-context (`set_owner`, `set_data_length`, lamport changes).
- SPL Token: spl-token 3.5.0 processor (`InitializeAccount3`, tag 18; `TransferChecked`, tag 12; `Transfer`,
  tag 3), account layout 165 bytes (mint 0..32, owner 32..64, amount 64..72, delegate 72..108, state 108,
  is_native 109..121, delegated amount 121..129, close authority 129..165), mint layout 82 bytes (decimals 44,
  is_initialized 45). TokenError codes: NotRentExempt 0, InsufficientFunds 1, InvalidMint 2, MintMismatch 3,
  OwnerMismatch 4, AlreadyInUse 6, UninitializedState 9, InvalidInstruction 12, AccountFrozen 17,
  MintDecimalsMismatch 18.
- the verifier program: not executed here; its result for the recorded call is an oracle value of the fixture.
- the account write boundary: ASPIS-PIN-RULES section 5 (after the call the account's data equals the old data
  with the given bytes at the given offset; nothing else changes; a failed borrow is an error with nothing
  changed), with the range behaviour of the boundary's text (`data[start..end].copy_from_slice(bytes)` panics
  when the range is outside the data or of another length than the bytes).
-/
module
public import Aeneas
public import AspisX2.Types
public import F2.Base
@[expose] public section
open Aeneas Aeneas.Std Result AspisX2

namespace F2

structure Acct where
  lamports : Nat
  owner : ByteArray
  data : ByteArray
  executable : Bool
  rentEpoch : Nat
deriving Inhabited

structure InstrAcct where
  key : ByteArray
  isSigner : Bool
  isWritable : Bool
deriving Inhabited

structure Fixture where
  fxName : String := ""
  programId : ByteArray := ByteArray.empty
  data : ByteArray := ByteArray.empty
  accounts : Array InstrAcct := #[]
  pre : List (ByteArray × Acct) := []
  clockSlot : Nat := 0
  clockEpochStart : Int := 0
  clockEpoch : Nat := 0
  clockLeaderEpoch : Nat := 0
  clockUnix : Int := 0
  rentLpby : Nat := 0
  rentThresholdBits : UInt64 := 0
  rentBurn : Nat := 0
  stackHeight : Nat := 1
  verifierProgram : ByteArray := ByteArray.empty
  verifierResult : String := "absent"
  returnDataOracle : Option (ByteArray × ByteArray) := none
  trace : Bool := false
  loadError : String := ""
deriving Inhabited

structure State where
  accts : List (ByteArray × Acct) := []
  returnData : ByteArray × ByteArray := (ByteArray.empty, ByteArray.empty)
  events : Array String := #[]
  abort : Option String := none
  runtimeError : Option String := none
deriving Inhabited

def systemId : ByteArray := ByteArray.mk (Array.replicate 32 0)
def tokenId : ByteArray := (b58Decode "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA" 32).getD ByteArray.empty

/-! ## fixture file -/

def words (l : String) : List String := (l.splitOn " ").filter (· ≠ "")

def hexOr (s : String) : ByteArray := (unhex s).getD ByteArray.empty

def parseInt (s : String) : Int := s.toInt!

/-- line format (one item per line, fields separated by one space):
`name <text>` `program_id <hex>` `data <hex>` `clock <slot> <epoch_start_ts> <epoch> <leader_epoch> <unix_ts>`
`rent <lamports_per_byte_year> <threshold f64 bits as a decimal u64> <burn_percent>` `stack_height <n>`
`verifier <hex program id> <ok | error text>` `return_data <hex program id> <hex data>`
`ix_account <hex key> <signer 0|1> <writable 0|1>` (instruction order, duplicates allowed)
`account <hex key> <lamports> <hex owner> <executable 0|1> <rent_epoch> <hex data or ->` (one per key) -/
def parseFixture (text : String) : Fixture := Id.run do
  let mut fx : Fixture := {}
  for line in text.splitOn "\n" do
    match words line with
    | ["name", n] => fx := { fx with fxName := n }
    | ["program_id", h] => fx := { fx with programId := hexOr h }
    | ["data", h] => fx := { fx with data := hexOr h }
    | ["data"] => fx := { fx with data := ByteArray.empty }
    | ["clock", a, b, c, d, e] =>
      fx := { fx with clockSlot := a.toNat!, clockEpochStart := parseInt b, clockEpoch := c.toNat!,
                      clockLeaderEpoch := d.toNat!, clockUnix := parseInt e }
    | ["rent", a, b, c] =>
      fx := { fx with rentLpby := a.toNat!, rentThresholdBits := UInt64.ofNat b.toNat!, rentBurn := c.toNat! }
    | ["stack_height", a] => fx := { fx with stackHeight := a.toNat! }
    | "verifier" :: p :: rest => fx := { fx with verifierProgram := hexOr p, verifierResult := " ".intercalate rest }
    | ["return_data", p, d] => fx := { fx with returnDataOracle := some (hexOr p, hexOr d) }
    | ["return_data", p] => fx := { fx with returnDataOracle := some (hexOr p, ByteArray.empty) }
    | ["ix_account", k, s, w] =>
      fx := { fx with accounts := fx.accounts.push { key := hexOr k, isSigner := s == "1", isWritable := w == "1" } }
    | ["account", k, l, o, x, re, d] =>
      let acct : Acct := { lamports := l.toNat!, owner := hexOr o, data := if d == "-" then ByteArray.empty else hexOr d,
                           executable := x == "1", rentEpoch := re.toNat! }
      fx := { fx with pre := fx.pre ++ [(hexOr k, acct)] }
    | ["trace", a] => fx := { fx with trace := a == "1" }
    | [] => pure ()
    | _ => fx := { fx with loadError := fx.loadError ++ s!"[unparsed line of length {line.length}]" }
  return fx

def loadFixtureIO : IO Fixture := do
  match (← IO.getEnv "F2_FIXTURE") with
  | none => return { loadError := "F2_FIXTURE not set" }
  | some p =>
    let text ← IO.FS.readFile p
    return parseFixture text

initialize theFixture : Fixture ← loadFixtureIO

initialize stateRef : IO.Ref State ← IO.mkRef {}

/-! ## state helpers -/

def State.get? (st : State) (k : ByteArray) : Option Acct :=
  (st.accts.find? (fun p => bytesEq p.1 k)).map (·.2)

def State.put (st : State) (k : ByteArray) (a : Acct) : State :=
  { st with accts := st.accts.map (fun p => if bytesEq p.1 k then (k, a) else p) }

def State.log (st : State) (e : String) : State := { st with events := st.events.push e }

def initialState (fx : Fixture) : State := { accts := fx.pre }

def callerAcct? (fx : Fixture) (k : ByteArray) : Option InstrAcct :=
  fx.accounts.find? (fun a => bytesEq a.key k)

/-! ## rent (solana-rent 2.2.1 lib.rs 93-102) -/

def minimumBalance (lpby : Nat) (thresholdBits : UInt64) (dataLen : Nat) : Nat :=
  let prod := ((128 + dataLen) * lpby) % 2 ^ 64
  ((Float.ofNat prod) * (Float.ofBits thresholdBits)).toUInt64.toNat

def fixtureMinimumBalance (fx : Fixture) (dataLen : Nat) : Nat :=
  minimumBalance fx.rentLpby fx.rentThresholdBits dataLen

/-! ## callee semantics on the state -/

/-- One account of a callee instruction as the callee sees it. -/
structure CalleeAcct where
  key : ByteArray
  isSigner : Bool
  isWritable : Bool
deriving Inhabited

abbrev CalleeM := Except String

def getA (st : State) (k : ByteArray) : CalleeM Acct :=
  match st.get? k with
  | some a => pure a
  | none => throw "MissingAccount"

def isZeroed (b : ByteArray) : Bool := b.toList.all (· == 0)

/-- BorrowedAccount::set_lamports checks of solana-transaction-context: a writable account; a decrease only by
the owner program; no change of an executable account. -/
def setLamports (st : State) (prog : ByteArray) (a : CalleeAcct) (new : Nat) : CalleeM State := do
  let acct ← getA st a.key
  if acct.lamports == new then return st
  if !a.isWritable then throw "ReadonlyLamportChange"
  if acct.executable then throw "ExecutableLamportChange"
  if new < acct.lamports && !bytesEq acct.owner prog then throw "ExternalAccountLamportSpend"
  return st.put a.key { acct with lamports := new }

/-- BorrowedAccount::set_data_length (resize) checks: writable, owned by the program, not executable. -/
def setDataLength (st : State) (prog : ByteArray) (a : CalleeAcct) (len : Nat) : CalleeM State := do
  let acct ← getA st a.key
  if acct.data.size == len then return st
  if !a.isWritable then throw "ReadonlyDataModified"
  if acct.executable then throw "ExecutableDataModified"
  if !bytesEq acct.owner prog then throw "ExternalAccountDataModified"
  let d := if len ≤ acct.data.size then acct.data.extract 0 len
           else acct.data ++ ByteArray.mk (Array.replicate (len - acct.data.size) 0)
  return st.put a.key { acct with data := d }

/-- BorrowedAccount::set_owner checks: owned by the program, writable, not executable, data zeroed. -/
def setOwner (st : State) (prog : ByteArray) (a : CalleeAcct) (owner : ByteArray) : CalleeM State := do
  let acct ← getA st a.key
  if bytesEq acct.owner owner then return st
  if !bytesEq acct.owner prog then throw "ModifiedProgramId"
  if !a.isWritable then throw "ModifiedProgramId"
  if acct.executable then throw "ModifiedProgramId"
  if !isZeroed acct.data then throw "ModifiedProgramId"
  return st.put a.key { acct with owner := owner }

def setData (st : State) (prog : ByteArray) (a : CalleeAcct) (d : ByteArray) : CalleeM State := do
  let acct ← getA st a.key
  if bytesEq acct.data d then return st
  if !a.isWritable then throw "ReadonlyDataModified"
  if acct.executable then throw "ExecutableDataModified"
  if !bytesEq acct.owner prog then throw "ExternalAccountDataModified"
  if acct.data.size != d.size then throw "AccountDataSizeChanged"
  return st.put a.key { acct with data := d }

/-! ### System program (solana-system-program 4.2.1) -/

structure SysAddr where
  address : ByteArray
  base : Option ByteArray

def SysAddr.isSigner (x : SysAddr) (signers : List ByteArray) : Bool :=
  match x.base with
  | some b => signers.any (bytesEq · b)
  | none => signers.any (bytesEq · x.address)

def sysAddress (address : ByteArray) (withSeed : Option (ByteArray × ByteArray × ByteArray)) : CalleeM SysAddr :=
  match withSeed with
  | none => pure { address, base := none }
  | some (base, seed, owner) =>
    match createWithSeed base seed owner with
    | .error .maxSeedLengthExceeded => throw "Custom(0)"
    | .error .invalidSeeds => throw "Custom(1)"
    | .error .illegalOwner => throw "Custom(2)"
    | .ok derived =>
      if !bytesEq derived address then throw "Custom(5)" -- SystemError::AddressWithSeedMismatch
      else pure { address, base := some base }

def sysAllocate (st : State) (a : CalleeAcct) (addr : SysAddr) (space : Nat) (signers : List ByteArray) : CalleeM State := do
  if !addr.isSigner signers then throw "MissingRequiredSignature"
  let acct ← getA st a.key
  if acct.data.size != 0 || !bytesEq acct.owner systemId then throw "Custom(0)" -- AccountAlreadyInUse
  if space > 10 * 1024 * 1024 then throw "Custom(3)" -- InvalidAccountDataLength
  setDataLength st systemId a space

def sysAssign (st : State) (a : CalleeAcct) (addr : SysAddr) (owner : ByteArray) (signers : List ByteArray) : CalleeM State := do
  let acct ← getA st a.key
  if bytesEq acct.owner owner then return st
  if !addr.isSigner signers then throw "MissingRequiredSignature"
  setOwner st systemId a owner

def sysTransferVerified (st : State) (src dst : CalleeAcct) (lamports : Nat) : CalleeM State := do
  let f ← getA st src.key
  if f.data.size != 0 then throw "InvalidArgument"
  if lamports > f.lamports then throw "Custom(1)" -- ResultWithNegativeLamports
  let st ← setLamports st systemId src (f.lamports - lamports)
  let t ← getA st dst.key
  if t.lamports + lamports ≥ 2 ^ 64 then throw "ArithmeticOverflow"
  setLamports st systemId dst (t.lamports + lamports)

def sysTransfer (st : State) (src dst : CalleeAcct) (lamports : Nat) : CalleeM State := do
  if !src.isSigner then throw "MissingRequiredSignature"
  sysTransferVerified st src dst lamports

def sysCreateAccount (st : State) (src dst : CalleeAcct) (addr : SysAddr) (lamports space : Nat) (owner : ByteArray)
    (signers : List ByteArray) : CalleeM State := do
  let t ← getA st dst.key
  if t.lamports > 0 then throw "Custom(0)" -- AccountAlreadyInUse
  let st ← sysAllocate st dst addr space signers
  let st ← sysAssign st dst addr owner signers
  sysTransfer st src dst lamports

/-- little-endian reader over the instruction data -/
def rdU (d : ByteArray) (off k : Nat) : CalleeM Nat :=
  if off + k ≤ d.size then pure (leNat (d.extract off (off + k))) else throw "InvalidInstructionData"

def rdBytes (d : ByteArray) (off k : Nat) : CalleeM ByteArray :=
  if off + k ≤ d.size then pure (d.extract off (off + k)) else throw "InvalidInstructionData"

/-- bincode `String`: u64 length, then the bytes -/
def rdString (d : ByteArray) (off : Nat) : CalleeM (ByteArray × Nat) := do
  let n ← rdU d off 8
  let s ← rdBytes d (off + 8) n
  if !validUtf8 s.toList then throw "InvalidInstructionData"
  pure (s, off + 8 + n)

def needAccounts (accs : Array CalleeAcct) (n : Nat) : CalleeM Unit :=
  if accs.size < n then throw "NotEnoughAccountKeys" else pure ()

def systemProgram (st : State) (accs : Array CalleeAcct) (d : ByteArray) : CalleeM State := do
  let signers := (accs.toList.filter (·.isSigner)).map (·.key)
  let tag ← rdU d 0 4
  match tag with
  | 0 => -- CreateAccount { lamports, space, owner }
    let lamports ← rdU d 4 8
    let space ← rdU d 12 8
    let owner ← rdBytes d 20 32
    needAccounts accs 2
    let addr ← sysAddress accs[1]!.key none
    sysCreateAccount st accs[0]! accs[1]! addr lamports space owner signers
  | 1 => -- Assign { owner }
    let owner ← rdBytes d 4 32
    needAccounts accs 1
    let addr ← sysAddress accs[0]!.key none
    sysAssign st accs[0]! addr owner signers
  | 2 => -- Transfer { lamports }
    let lamports ← rdU d 4 8
    needAccounts accs 2
    sysTransfer st accs[0]! accs[1]! lamports
  | 3 => -- CreateAccountWithSeed { base, seed, lamports, space, owner }
    let base ← rdBytes d 4 32
    let (seed, o) ← rdString d 36
    let lamports ← rdU d o 8
    let space ← rdU d (o + 8) 8
    let owner ← rdBytes d (o + 16) 32
    needAccounts accs 2
    let addr ← sysAddress accs[1]!.key (some (base, seed, owner))
    sysCreateAccount st accs[0]! accs[1]! addr lamports space owner signers
  | 8 => -- Allocate { space }
    let space ← rdU d 4 8
    needAccounts accs 1
    let addr ← sysAddress accs[0]!.key none
    sysAllocate st accs[0]! addr space signers
  | 9 => -- AllocateWithSeed { base, seed, space, owner }
    let base ← rdBytes d 4 32
    let (seed, o) ← rdString d 36
    let space ← rdU d o 8
    let owner ← rdBytes d (o + 8) 32
    needAccounts accs 1
    let addr ← sysAddress accs[0]!.key (some (base, seed, owner))
    let st ← sysAllocate st accs[0]! addr space signers
    sysAssign st accs[0]! addr owner signers
  | 10 => -- AssignWithSeed { base, seed, owner }
    let base ← rdBytes d 4 32
    let (seed, o) ← rdString d 36
    let owner ← rdBytes d o 32
    needAccounts accs 1
    let addr ← sysAddress accs[0]!.key (some (base, seed, owner))
    sysAssign st accs[0]! addr owner signers
  | _ => throw "InvalidInstructionData"

/-! ### SPL Token (spl-token 3.5.0 processor, the subset the Pool calls) -/

def tokenAcctState (d : ByteArray) : Nat := if d.size == 165 then d[108]!.toNat else 0

def tokenInitializeAccount3 (st : State) (fx : Fixture) (accs : Array CalleeAcct) (owner : ByteArray) : CalleeM State := do
  needAccounts accs 2
  let acct ← getA st accs[0]!.key
  if acct.data.size != 165 then throw "InvalidAccountData"
  if tokenAcctState acct.data != 0 then throw "Custom(6)" -- AlreadyInUse
  if acct.lamports < fixtureMinimumBalance fx 165 then throw "Custom(0)" -- NotRentExempt
  let mint ← getA st accs[1]!.key
  let nativeMint := (b58Decode "So11111111111111111111111111111111111111112" 32).getD ByteArray.empty
  let isNative := bytesEq accs[1]!.key nativeMint
  if !isNative && !bytesEq mint.owner tokenId then throw "IncorrectProgramId"
  if !isNative && (mint.data.size != 82 || mint.data[45]! == 0) then throw "Custom(2)" -- InvalidMint
  let reserve := fixtureMinimumBalance fx 165
  let amount := if isNative then acct.lamports - reserve else 0
  let isNativeField := if isNative then ByteArray.mk #[1, 0, 0, 0] ++ natLE reserve 8 else ByteArray.mk (Array.replicate 12 0)
  let data := accs[1]!.key ++ owner ++ natLE amount 8 ++ ByteArray.mk (Array.replicate 36 0) ++ ByteArray.mk #[1] ++
    isNativeField ++ natLE 0 8 ++ ByteArray.mk (Array.replicate 36 0)
  setData st tokenId accs[0]! data

def tokenTransfer (st : State) (accs : Array CalleeAcct) (amount : Nat) (checked : Option Nat) : CalleeM State := do
  let (srcI, mintI, dstI, authI) := if checked.isSome then (0, some 1, 2, 3) else (0, none, 1, 2)
  needAccounts accs (authI + 1)
  let src ← getA st accs[srcI]!.key
  let dst ← getA st accs[dstI]!.key
  if src.data.size != 165 || dst.data.size != 165 then throw "InvalidAccountData"
  if tokenAcctState src.data == 0 || tokenAcctState dst.data == 0 then throw "UninitializedAccount"
  if tokenAcctState src.data == 2 || tokenAcctState dst.data == 2 then throw "Custom(17)" -- AccountFrozen
  let srcAmount := leNat (src.data.extract 64 72)
  if srcAmount < amount then throw "Custom(1)" -- InsufficientFunds
  if !bytesEq (src.data.extract 0 32) (dst.data.extract 0 32) then throw "Custom(3)" -- MintMismatch
  match mintI, checked with
  | some mi, some decimals =>
    if !bytesEq accs[mi]!.key (src.data.extract 0 32) then throw "Custom(3)"
    let mint ← getA st accs[mi]!.key
    if mint.data.size != 82 || mint.data[45]! == 0 then throw "InvalidAccountData"
    if mint.data[44]!.toNat != decimals then throw "Custom(18)" -- MintDecimalsMismatch
  | _, _ => pure ()
  -- authority: a delegate is not modelled (no recorded source has one); the owner must sign
  if src.data[72]! != 0 then throw "F2: token delegate not modelled"
  if !bytesEq (src.data.extract 32 64) accs[authI]!.key then throw "Custom(4)" -- OwnerMismatch
  if !accs[authI]!.isSigner then throw "MissingRequiredSignature"
  if bytesEq accs[srcI]!.key accs[dstI]!.key then return st
  if src.data[109]! != 0 then throw "F2: native token account not modelled"
  let dstAmount := leNat (dst.data.extract 64 72)
  if dstAmount + amount ≥ 2 ^ 64 then throw "Custom(14)" -- Overflow
  let srcData := src.data.extract 0 64 ++ natLE (srcAmount - amount) 8 ++ src.data.extract 72 165
  let st ← setData st tokenId accs[srcI]! srcData
  let dst ← getA st accs[dstI]!.key
  let dstData := dst.data.extract 0 64 ++ natLE (dstAmount + amount) 8 ++ dst.data.extract 72 165
  setData st tokenId accs[dstI]! dstData

def tokenProgram (st : State) (fx : Fixture) (accs : Array CalleeAcct) (d : ByteArray) : CalleeM State := do
  if d.size == 0 then throw "Custom(12)"
  match d[0]!.toNat with
  | 18 => -- InitializeAccount3 { owner }
    let owner ← rdBytes d 1 32
    tokenInitializeAccount3 st fx accs owner
  | 12 => -- TransferChecked { amount, decimals }
    let amount ← rdU d 1 8
    let decimals ← rdU d 9 1
    tokenTransfer st accs amount (some decimals)
  | 3 => -- Transfer { amount }
    let amount ← rdU d 1 8
    tokenTransfer st accs amount none
  | _ => throw "F2: token instruction not modelled"

/-! ### one cross-program call -/

structure Cpi where
  programId : ByteArray
  metas : List (ByteArray × Bool × Bool) -- key, signer, writable
  data : ByteArray
  infoKeys : List ByteArray

/-- The runtime's checks, then the callee. `pdaSigners` are the addresses of the signer seed sets. -/
def runCpi (st : State) (fx : Fixture) (c : Cpi) (pdaSigners : List ByteArray) : CalleeM State := do
  -- the callee program must be an account of the caller's instruction, and executable
  let some _ := callerAcct? fx c.programId | throw "MissingAccount"
  let prog ← getA st c.programId
  if !prog.executable then throw "AccountNotExecutable"
  let mut accs : Array CalleeAcct := #[]
  for (k, s, w) in c.metas do
    let some ca := callerAcct? fx k | throw "MissingAccount"
    if !c.infoKeys.any (bytesEq · k) then throw "MissingAccount"
    if w && !ca.isWritable then throw "PrivilegeEscalation"
    if s && !ca.isSigner && !pdaSigners.any (bytesEq · k) then throw "PrivilegeEscalation"
    accs := accs.push { key := k, isSigner := s, isWritable := w }
  if bytesEq c.programId systemId then systemProgram st accs c.data
  else if bytesEq c.programId tokenId then tokenProgram st fx accs c.data
  else if fx.verifierProgram.size == 32 && bytesEq c.programId fx.verifierProgram then
    if fx.verifierResult == "ok" then
      match fx.returnDataOracle with
      | some (p, d) => pure { st with returnData := (p, d) }
      | none => pure st
    else throw fx.verifierResult
  else throw "UnsupportedProgramId"

/-! ### the account write boundary (section 5 contract) -/

/-- `none`: the write is outside the account's data or the lengths differ (the Rust text panics);
otherwise the new state (data spliced; a write to an account the Pool does not own or that is not writable is
recorded as the runtime error it causes when the instruction ends). -/
def boundaryWrite (st : State) (fx : Fixture) (k : ByteArray) (start stop : Nat) (bytes : ByteArray) : Option State := do
  let acct ← st.get? k
  if !(start ≤ stop ∧ stop ≤ acct.data.size) then none
  if stop - start != bytes.size then none
  let d := acct.data.extract 0 start ++ bytes ++ acct.data.extract stop acct.data.size
  let st := st.put k { acct with data := d }
  let st := st.log s!"write {hex k} {start}..{stop} {bytes.size} bytes"
  let w := match callerAcct? fx k with | some a => a.isWritable | none => false
  let st := if !w && st.runtimeError.isNone then { st with runtimeError := some "ReadonlyDataModified" }
            else if !bytesEq acct.owner fx.programId && st.runtimeError.isNone then { st with runtimeError := some "ExternalAccountDataModified" }
            else st
  pure st

def boundaryTransferLamports (st : State) (fx : Fixture) (src dst : ByteArray) (amount : Nat) :
    Except String State := do
  if bytesEq src dst then
    throw "AccountBorrowFailed"
  let some aSrc := st.get? src | throw "AccountBorrowFailed"
  let some aDst := st.get? dst | throw "AccountBorrowFailed"
  if aSrc.lamports < amount then
    throw "Custom(1095966769)"
  let u64Max : Nat := 18446744073709551615
  if aDst.lamports + amount > u64Max then
    throw "Custom(1095966728)"
  let st := st.put src { aSrc with lamports := aSrc.lamports - amount }
  let st := st.put dst { aDst with lamports := aDst.lamports + amount }
  let st := st.log s!"transfer_lamports {hex src} -> {hex dst} {amount}"
  let wSrc := match callerAcct? fx src with | some a => a.isWritable | none => false
  let wDst := match callerAcct? fx dst with | some a => a.isWritable | none => false
  let st := if (!wSrc || !wDst) && st.runtimeError.isNone then { st with runtimeError := some "ReadonlyLamportChange" }
            else if amount > 0 && !bytesEq aSrc.owner fx.programId && st.runtimeError.isNone then { st with runtimeError := some "ExternalAccountLamportSpend" }
            else st
  pure st

end F2
