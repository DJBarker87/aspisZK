-- F2 fidelity harness (test-only, not a proof): executable realisations of the 65 external FUNCTIONS of the
-- round 2f fix's Pool emission (43f80fd9d67; template W/r2f/x7/runs/r2f-43f80fd9d67/pool/aeneas/raw/AspisX2/
-- FunsExternal_Template.lean, sha256 8f60e8a1841a127098d10260e20ac080d3b3532e9a6a92c85c400aa384be1afc): the 60 of
-- the 4dceeaab48e template and the five CPI read boundaries of account_write.rs at 43f80fd9d67. Same names, same namespace (root, with
-- `open AspisX2`) and the template's signature text, `axiom` replaced by `def`; the only deviation is
-- `{T : Type}` for the two functions over the realised type constructors `core.cell.Ref` and
-- `core.slice.iter.Chunks` (see TypesExternal.lean). f2_sigcheck.py checks this mechanically.
-- (Inside `def core.result.Result.ok` and later definitions of that namespace, a bare `ok` names the definition
-- itself, so those bodies write `Aeneas.Std.Result.ok`.)
--
-- Each definition cites the Rust it realises. Nine externals have effects on the run's state (F2/Runtime.lean):
-- `invoke`, `invoke_signed`, `set_return_data`, the write boundary `account_write.write_account_data_v1` and the
-- five CPI read boundaries (the call as `invoke`/`invoke_signed`, then copies from the state after it).
-- They are `@[implemented_by]` an unsafe function that updates the state cell in call order; their logical
-- bodies are `fail .undef` and are never executed. Five are constants of the run read from the fixture:
-- the Clock and Rent sysvars, `get_return_data`, `runtime_stack_height_v1` (and the stack-height constant 1).
-- Every other definition is a pure function of its arguments. In particular every read of an account
-- (`lamports`, `data_len`, `data_is_empty`, `try_borrow_data`) is a function of the `AccountInfo` value the
-- emitted code passes, as the emitted signatures require.
module
public import Aeneas
public import AspisX2.Types
public import F2.Runtime
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
open AspisX2

namespace F2X

def u8v (x : Std.U8) : UInt8 := UInt8.ofNat x.val
def mkU8 (n : Nat) : Std.U8 := ⟨BitVec.ofNat _ n⟩
def mkU64 (n : Nat) : Std.U64 := ⟨BitVec.ofNat _ n⟩
def mkUsize (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩
def mkI64 (i : Int) : Std.I64 := ⟨BitVec.ofInt _ i⟩

def bytesOfList (l : List Std.U8) : ByteArray := ByteArray.mk (l.map u8v).toArray
def bytesOfSlice (s : Aeneas.Std.Slice Std.U8) : ByteArray := bytesOfList s.val
def bytesOfArray {n : Std.Usize} (a : Aeneas.Std.Array Std.U8 n) : ByteArray := bytesOfList a.val
def bytesOfVec (v : alloc.vec.Vec Std.U8) : ByteArray := bytesOfList v.val

def sliceOfList {α : Type} (l : List α) : Result (Aeneas.Std.Slice α) :=
  if h : l.length ≤ Usize.max then ok (Aeneas.Std.Slice.from l h) else fail .maximumSizeExceeded
def arrayOfList {α : Type} {n : Std.Usize} (l : List α) : Result (Aeneas.Std.Array α n) :=
  if h : l.length = n.val then ok (Aeneas.Std.Array.from l h) else fail .panic
def sliceOfBytes (b : ByteArray) : Result (Aeneas.Std.Slice Std.U8) := sliceOfList (b.toList.map (fun x => mkU8 x.toNat))
def arrayOfBytes {n : Std.Usize} (b : ByteArray) : Result (Aeneas.Std.Array Std.U8 n) := arrayOfList (b.toList.map (fun x => mkU8 x.toNat))
def vecOfList {α : Type} (l : List α) : Result (alloc.vec.Vec α) := do
  let s ← sliceOfList l
  ok { slice := s }
def vecOfBytes (b : ByteArray) : Result (alloc.vec.Vec Std.U8) := vecOfList (b.toList.map (fun x => mkU8 x.toNat))
def key (b : ByteArray) : solana_pubkey.Pubkey := ⟨b⟩
def keyOfB58 (s : String) : solana_pubkey.Pubkey := ⟨(F2.b58Decode s 32).getD ByteArray.empty⟩

/-- element-wise equality with early exit (core `SlicePartialEq::equal`: lengths, then `all` over the zip) -/
def listEq {T U : Type _} (inst : core.cmp.PartialEq T U) : List T → List U → Result Bool
  | [], [] => ok true
  | x :: xs, y :: ys => do
    let b ← inst.eq x y
    if b then listEq inst xs ys else ok false
  | _, _ => ok false

def mapList {T F U : Type _} (inst : core.ops.function.FnMut F T U) : List T → F → Result (List U × F)
  | [], f => ok ([], f)
  | x :: xs, f => do
    let (y, f1) ← inst.call_mut f x
    let (ys, f2) ← mapList inst xs f1
    ok (y :: ys, f2)

def pubkeyErr : F2.PubkeyErr → solana_pubkey.PubkeyError
  | .maxSeedLengthExceeded => .MaxSeedLengthExceeded
  | .invalidSeeds => .InvalidSeeds
  | .illegalOwner => .IllegalOwner

def mkInstruction (prog : solana_pubkey.Pubkey) (metas : List solana_instruction.account_meta.AccountMeta)
    (data : ByteArray) : Result solana_instruction.Instruction := do
  let accounts ← vecOfList metas
  let d ← vecOfBytes data
  ok { program_id := prog, accounts := accounts, data := d }

def mkMeta (k : solana_pubkey.Pubkey) (signer writable : Bool) : solana_instruction.account_meta.AccountMeta :=
  { pubkey := k, is_signer := signer, is_writable := writable }

def le32 (n : Nat) : ByteArray := F2.natLE n 4
def le64 (n : Nat) : ByteArray := F2.natLE n 8
/-- bincode `String`: u64 little-endian length, then the UTF-8 bytes -/
def bincodeStr (s : ByteArray) : ByteArray := le64 s.size ++ s

def minimumBalance (r : solana_rent.Rent) (n : Nat) : Nat :=
  let prod := ((128 + n) * r.lamports_per_byte_year) % 2 ^ 64
  ((Float.ofNat prod) * r.exemption_threshold).toUInt64.toNat

/-! effects (see F2/Runtime.lean) -/

/-- the cross-program call on the run's state: the runtime's checks, then the callee; `true` on success.
On a failure the state records the abort (the runtime ends the instruction with the callee's error). -/
@[noinline] unsafe def cpiRun (ix : solana_instruction.Instruction) (infos : Aeneas.Std.Slice solana_account_info.AccountInfo)
    (seedSets : List (List ByteArray)) : BaseIO Bool := do
  let fx := F2.theFixture
  let st ← F2.stateRef.get
  let mut pdas : List ByteArray := []
  let mut bad := false
  for seeds in seedSets do
    match F2.createProgramAddress seeds fx.programId with
    | .ok k => pdas := pdas ++ [k]
    | .error _ => bad := true
  let c : F2.Cpi := {
    programId := ix.program_id.bytes
    metas := ix.accounts.val.map (fun m => (m.pubkey.bytes, m.is_signer, m.is_writable))
    data := bytesOfVec ix.data
    infoKeys := infos.val.map (fun a => a.key.bytes) }
  let metaText := " ".intercalate (c.metas.map (fun (k, s, w) => s!"{F2.hex k}:{if s then 1 else 0}{if w then 1 else 0}"))
  let st := st.log s!"cpi program {F2.hex c.programId} data {F2.hex c.data} accounts {metaText} signer_seed_sets {seedSets.length}"
  if bad then
    F2.stateRef.set { (st.log "cpi error BadSeeds") with abort := some "BadSeeds" }
    return false
  match F2.runCpi st fx c pdas with
  | .ok st' =>
    F2.stateRef.set st'
    return true
  | .error e =>
    F2.stateRef.set { (st.log s!"cpi error {e}") with abort := some e }
    return false

@[noinline] unsafe def cpiImpl (ix : solana_instruction.Instruction) (infos : Aeneas.Std.Slice solana_account_info.AccountInfo)
    (seedSets : List (List ByteArray)) : Result (core.result.Result Unit solana_program_error.ProgramError) :=
  unsafeBaseIO do
    let success ← cpiRun ix infos seedSets
    return (if success then ok (core.result.Result.Ok ()) else fail .panic)

/-- the copy a CPI read boundary returns: the owner, lamports and complete data, in the run's state after the
call, of the account whose key is `infos[i].key` (account_write.rs 51-137, contract in its doc comment). An index
outside `infos` is the Rust index panic. -/
def copyOf (st : F2.State) (infos : Aeneas.Std.Slice solana_account_info.AccountInfo) (i : Nat) :
    Option (Result account_write.AccountCopyV1) :=
  match infos.val[i]? with
  | none => none
  | some a =>
    match st.get? a.key.bytes with
    | none => none
    | some acct => some (do
        let d ← vecOfBytes acct.data
        ok { copied_owner := key acct.owner, copied_lamports := mkU64 acct.lamports, copied_data := d })

@[noinline] unsafe def copyOneImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo) (seedSets : List (List ByteArray)) (i : Nat) :
    Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError) :=
  unsafeBaseIO do
    let success ← cpiRun ix infos seedSets
    if !success then return fail .panic
    let st ← F2.stateRef.get
    F2.stateRef.set (st.log s!"copy {i}")
    match copyOf st infos i with
    | some r => return (do let c ← r; ok (core.result.Result.Ok c))
    | none => return fail .panic

@[noinline] unsafe def copyTwoImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo) (seedSets : List (List ByteArray)) (i j : Nat) :
    Result (core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
      solana_program_error.ProgramError) :=
  unsafeBaseIO do
    let success ← cpiRun ix infos seedSets
    if !success then return fail .panic
    let st ← F2.stateRef.get
    F2.stateRef.set (st.log s!"copy {i} {j}")
    match copyOf st infos i, copyOf st infos j with
    | some r1, some r2 => return (do let c1 ← r1; let c2 ← r2; ok (core.result.Result.Ok (c1, c2)))
    | _, _ => return fail .panic

def programErrorOf (s : String) : Option solana_program_error.ProgramError :=
  if s.startsWith "Custom(" then
    (s.drop 7 |>.toString.dropEnd 1 |>.toString.toNat?).map (fun n => .Custom ⟨BitVec.ofNat _ n⟩)
  else match s with
  | "InvalidArgument" => some .InvalidArgument
  | "InvalidInstructionData" => some .InvalidInstructionData
  | "InvalidAccountData" => some .InvalidAccountData
  | "AccountDataTooSmall" => some .AccountDataTooSmall
  | "InsufficientFunds" => some .InsufficientFunds
  | "IncorrectProgramId" => some .IncorrectProgramId
  | "MissingRequiredSignature" => some .MissingRequiredSignature
  | "AccountAlreadyInitialized" => some .AccountAlreadyInitialized
  | "UninitializedAccount" => some .UninitializedAccount
  | "NotEnoughAccountKeys" => some .NotEnoughAccountKeys
  | "AccountBorrowFailed" => some .AccountBorrowFailed
  | "MaxSeedLengthExceeded" => some .MaxSeedLengthExceeded
  | "InvalidSeeds" => some .InvalidSeeds
  | "AccountNotRentExempt" => some .AccountNotRentExempt
  | "UnsupportedSysvar" => some .UnsupportedSysvar
  | "IllegalOwner" => some .IllegalOwner
  | "MaxAccountsDataAllocationsExceeded" => some .MaxAccountsDataAllocationsExceeded
  | "InvalidRealloc" => some .InvalidRealloc
  | "MaxInstructionTraceLengthExceeded" => some .MaxInstructionTraceLengthExceeded
  | "BuiltinProgramsMustConsumeComputeUnits" => some .BuiltinProgramsMustConsumeComputeUnits
  | "InvalidAccountOwner" => some .InvalidAccountOwner
  | "ArithmeticOverflow" => some .ArithmeticOverflow
  | "Immutable" => some .Immutable
  | "IncorrectAuthority" => some .IncorrectAuthority
  | _ => none

/-- Status: target not yet established. Form 6 test realisation; no proof. -/
@[noinline] unsafe def invokeReturnImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo) :
    Result (core.result.Result (Option (solana_pubkey.Pubkey × alloc.vec.Vec Std.U8)) solana_program_error.ProgramError) :=
  unsafeBaseIO do
    let st ← F2.stateRef.get
    F2.stateRef.set { (st.log "set_return_data ") with returnData := (F2.theFixture.programId, ByteArray.empty) }
    let success ← cpiRun ix infos []
    let st ← F2.stateRef.get
    if !success then
      match st.abort.bind programErrorOf with
      | some e => return ok (.Err e)
      | none => return fail .panic
    let (p, d) := st.returnData
    if d.size == 0 then return ok (.Ok none)
    return (do let v ← vecOfBytes d; ok (.Ok (some (key p, v))))

@[noinline] unsafe def invokeImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo) :
    Result (core.result.Result Unit solana_program_error.ProgramError) :=
  cpiImpl ix infos []

@[noinline] unsafe def invokeSignedImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo)
    (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Std.U8))) :
    Result (core.result.Result Unit solana_program_error.ProgramError) :=
  cpiImpl ix infos (seeds.val.map (fun ss => ss.val.map bytesOfSlice))

@[noinline] unsafe def setReturnDataImpl (s : Aeneas.Std.Slice Std.U8) : Result Unit :=
  unsafeBaseIO do
    let b := bytesOfSlice s
    let st ← F2.stateRef.get
    if b.size > 1024 then
      F2.stateRef.set { (st.log "set_return_data too large") with abort := some "ReturnDataTooLarge" }
      return fail .panic
    F2.stateRef.set { (st.log s!"set_return_data {F2.hex b}") with returnData := (F2.theFixture.programId, b) }
    return ok ()

@[noinline] unsafe def writeImpl (a : solana_account_info.AccountInfo) (start stop : Std.Usize)
    (bytes : Aeneas.Std.Slice Std.U8) : Result (core.result.Result Unit solana_program_error.ProgramError) :=
  unsafeBaseIO do
    let st ← F2.stateRef.get
    match F2.boundaryWrite st F2.theFixture a.key.bytes start.val stop.val (bytesOfSlice bytes) with
    | some st' =>
      F2.stateRef.set st'
      return ok (core.result.Result.Ok ())
    | none =>
      F2.stateRef.set (st.log s!"write {F2.hex a.key.bytes} {start.val}..{stop.val} outside the data or of another length: panic")
      return fail .panic

@[noinline] unsafe def invokeCopyImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo) (index : Std.Usize) :
    Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError) :=
  copyOneImpl ix infos [] index.val

@[noinline] unsafe def invokeCopyTwoImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo) (first second : Std.Usize) :
    Result (core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
      solana_program_error.ProgramError) :=
  copyTwoImpl ix infos [] first.val second.val

@[noinline] unsafe def invokeSignedCopyTwoImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo)
    (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Std.U8))) (first second : Std.Usize) :
    Result (core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1)
      solana_program_error.ProgramError) :=
  copyTwoImpl ix infos (seeds.val.map (fun ss => ss.val.map bytesOfSlice)) first.val second.val

/-- the owner, in the run's state after the call, of the account whose key is `infos[i].key` -/
def ownerOf (st : F2.State) (infos : Aeneas.Std.Slice solana_account_info.AccountInfo) (i : Nat) :
    Option solana_pubkey.Pubkey :=
  match infos.val[i]? with
  | none => none
  | some a => (st.get? a.key.bytes).map (fun acct => key acct.owner)

@[noinline] unsafe def invokeSignedCopyImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo)
    (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Std.U8))) (index : Std.Usize) :
    Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError) :=
  copyOneImpl ix infos (seeds.val.map (fun ss => ss.val.map bytesOfSlice)) index.val

@[noinline] unsafe def invokeSignedCopyOwnerAndAccountImpl (ix : solana_instruction.Instruction)
    (infos : Aeneas.Std.Slice solana_account_info.AccountInfo)
    (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Std.U8))) (ownerIndex index : Std.Usize) :
    Result (core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
      solana_program_error.ProgramError) :=
  unsafeBaseIO do
    let success ← cpiRun ix infos (seeds.val.map (fun ss => ss.val.map bytesOfSlice))
    if !success then return fail .panic
    let st ← F2.stateRef.get
    F2.stateRef.set (st.log s!"copy owner {ownerIndex.val} account {index.val}")
    match copyOf st infos index.val, ownerOf st infos ownerIndex.val with
    | some r, some o => return (do let c ← r; ok (core.result.Result.Ok (o, c)))
    | _, _ => return fail .panic

@[noinline] unsafe def transferLamportsImpl (src dst : solana_account_info.AccountInfo) (amount : Std.U64) :
    Result (core.result.Result Unit solana_program_error.ProgramError) :=
  unsafeBaseIO do
    let st ← F2.stateRef.get
    match F2.boundaryTransferLamports st F2.theFixture src.key.bytes dst.key.bytes amount.val with
    | .ok st' =>
      F2.stateRef.set st'
      return ok (core.result.Result.Ok ())
    | .error "AccountBorrowFailed" =>
      return ok (core.result.Result.Err .AccountBorrowFailed)
    | .error "Custom(1095966769)" =>
      return ok (core.result.Result.Err (.Custom 1095966769#u32))
    | .error _ =>
      return ok (core.result.Result.Err (.Custom 1095966728#u32))

end F2X

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::ne] (core/src/array/equality.rs 55:
`as_array::<N>()` then `!=`, `true` when the length is not N) -/
def Slice.Insts.CoreCmpPartialEqArray.ne
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a => do
    let e ← F2X.listEq cmpPartialEqInst s.val a.val
    ok (!e)

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::eq] (equality.rs 48) -/
def Slice.Insts.CoreCmpPartialEqArray.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a => F2X.listEq cmpPartialEqInst s.val a.val

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for &'_0 [T]}::eq] (equality.rs 86) -/
def Shared0Slice.Insts.CoreCmpPartialEqArray.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a => F2X.listEq cmpPartialEqInst s.val a.val

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for &'_0 [T]}::ne] (equality.rs 90) -/
def Shared0Slice.Insts.CoreCmpPartialEqArray.ne
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a => do
    let e ← F2X.listEq cmpPartialEqInst s.val a.val
    ok (!e)

/-- [core::array::{[T; N]}::map] (core/src/array/mod.rs 609: `f` applied to each element in order) -/
def core.array.Array.map
  {T : Type _} {F : Type _} {U : Type _} {N : Std.Usize}
  (opsfunctionFnMutFTupleTUInst : core.ops.function.FnMut F T U) :
  Array T N → F → Result (Array U N) :=
  fun a f => do
    let (l, _) ← F2X.mapList opsfunctionFnMutFTupleTUInst a.val f
    if h : l.length = N.val then ok (Aeneas.Std.Array.from l h) else fail .panic

/-- [core::array::{[T; N]}::each_ref] (mod.rs 705: references to the elements; references are values here) -/
def core.array.Array.each_ref
  {T : Type _} {N : Std.Usize} : Array T N → Result (Array T N) :=
  fun a => ok a

/-- [core::bool::{bool}::then_some] (core/src/bool.rs 36) -/
def core.bool.Bool.then_some {T : Type _} : Bool → T → Result (Option T) :=
  fun b t => ok (if b then some t else none)

/-- [core::cell::{impl Deref for core::cell::Ref<'_0, T>}::deref] (core/src/cell.rs 1631) -/
def core.cell.Ref.Insts.CoreOpsDerefDeref.deref
  {T : Type} : core.cell.Ref T → Result T :=
  fun r => ok r

/-- [core::option::{core::option::Option<T>}::as_ref] (core/src/option.rs 743) -/
def core.option.Option.as_ref {T : Type _} : Option T → Result (Option T) :=
  fun o => ok o

/-- [core::option::{core::option::Option<T>}::unwrap_or_default] (option.rs 1093) -/
def core.option.Option.unwrap_or_default
  {T : Type _} (defaultDefaultInst : core.default.Default T) :
  Option T → Result T :=
  fun o => match o with
    | some x => ok x
    | none => defaultDefaultInst.default

/-- [core::option::{impl PartialEq<Option<T>> for Option<T>}::eq] (option.rs 2441: Some/Some compares the
values, None/None is true, otherwise false) -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Option T → Option T → Result Bool :=
  fun a b => match a, b with
    | some x, some y => cmpPartialEqInst.eq x y
    | none, none => ok true
    | _, _ => ok false

/-- [core::result::{core::result::Result<T, E>}::is_ok_and] (core/src/result.rs 620) -/
def core.result.Result.is_ok_and
  {T : Type _} {E : Type _} {F : Type _} (opsfunctionFnOnceFTupleTBoolInst :
  core.ops.function.FnOnce F T Bool) :
  core.result.Result T E → F → Result Bool :=
  fun r f => match r with
    | .Ok t => opsfunctionFnOnceFTupleTBoolInst.call_once f t
    | .Err _ => ok false

/-- [core::result::{core::result::Result<T, E>}::is_err] (result.rs 647) -/
def core.result.Result.is_err
  {T : Type _} {E : Type _} : core.result.Result T E → Result Bool :=
  fun r => match r with
    | .Ok _ => ok false
    | .Err _ => ok true

/-- [core::result::{core::result::Result<T, E>}::ok] (result.rs 709) -/
def core.result.Result.ok
  {T : Type _} {E : Type _} : core.result.Result T E → Result (Option T) :=
  fun r => match r with
    | .Ok t => Aeneas.Std.Result.ok (some t)
    | .Err _ => Aeneas.Std.Result.ok none

/-- [core::result::{core::result::Result<T, E>}::and_then] (result.rs 1485) -/
def core.result.Result.and_then
  {T : Type _} {E : Type _} {U : Type _} {F : Type _}
  (opsfunctionFnOnceFTupleTResultInst : core.ops.function.FnOnce F T
  (core.result.Result U E)) :
  core.result.Result T E → F → Result (core.result.Result U E) :=
  fun r f => match r with
    | .Ok t => opsfunctionFnOnceFTupleTResultInst.call_once f t
    | .Err e => Aeneas.Std.Result.ok (.Err e)

/-- [core::slice::iter::{impl Iterator for core::slice::iter::Chunks<'a, T>}::next] (core/src/slice/iter.rs
1503: None when empty, otherwise the first min(len, chunk_size) elements) -/
def
  core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
  {T : Type} :
  core.slice.iter.Chunks T → Result ((Option (Slice T)) ×
    (core.slice.iter.Chunks T)) :=
  fun c => match c.rest with
    | [] => ok (none, c)
    | _ => do
      let k := min c.size c.rest.length
      let s ← F2X.sliceOfList (c.rest.take k)
      ok (some s, { c with rest := c.rest.drop k })

/-- [core::slice::{[T]}::chunks] (core/src/slice/mod.rs 1156: panics when the chunk size is 0) -/
def core.slice.Slice.chunks
  {T : Type} : Slice T → Std.Usize → Result (core.slice.iter.Chunks T) :=
  fun s n => if n.val == 0 then fail .panic else ok { rest := s.val, size := n.val }

/-- [core::str::converts::from_utf8] (core/src/str/converts.rs 89: Ok when the bytes are UTF-8; the error's
fields are not read by the emission) -/
def core.str.converts.from_utf8
  : Slice Std.U8 → Result (core.result.Result Str core.str.error.Utf8Error) :=
  fun s => if F2.validUtf8 (F2X.bytesOfSlice s).toList then ok (.Ok s) else ok (.Err { valid_up_to := 0 })

/-- [alloc::boxed::convert::{impl TryFrom<Box<[T]>> for Box<[T; N]>}::try_from] (alloc/src/boxed/convert.rs
272: Ok when the length is N, otherwise the box back) -/
def BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from
  {T : Type _} (N : Std.Usize) :
  Slice T → Result (core.result.Result (Array T N) (Slice T)) :=
  fun s => if h : s.val.length = N.val then ok (.Ok (Aeneas.Std.Array.from s.val h)) else ok (.Err s)

/-- [alloc::vec::{alloc::vec::Vec<T>}::into_boxed_slice] (alloc/src/vec/mod.rs 1731) -/
def alloc.vec.Vec.into_boxed_slice
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result (Slice T) :=
  fun v => ok v.slice

/-- [solana_account_info::{impl Clone for AccountInfo<'a>}::clone] (solana-account-info 2.3.0 lib.rs 20: a
field-wise copy; the `Rc` fields share their cell, which the value model does not distinguish) -/
def solana_account_info.AccountInfo.Insts.CoreCloneClone.clone
  :
  solana_account_info.AccountInfo → Result (solana_account_info.AccountInfo
    × (solana_account_info.AccountInfo → Unit)) :=
  fun a => ok (a, fun _ => ())

/-- [solana_account_info::{AccountInfo<'a>}::lamports] (lib.rs 72: `**self.lamports.borrow()`) -/
def solana_account_info.AccountInfo.impl.lamports
  : solana_account_info.AccountInfo → Result Std.U64 :=
  fun a => ok a.lamports

/-- [solana_account_info::{AccountInfo<'a>}::data_len] (lib.rs 93) -/
def solana_account_info.AccountInfo.data_len
  : solana_account_info.AccountInfo → Result Std.Usize :=
  fun a => ok (F2X.mkUsize a.data.leng)

/-- [solana_account_info::{AccountInfo<'a>}::data_is_empty] (lib.rs 101) -/
def solana_account_info.AccountInfo.data_is_empty
  : solana_account_info.AccountInfo → Result Bool :=
  fun a => ok (a.data.leng == 0)

/-- [solana_account_info::{AccountInfo<'a>}::try_borrow_data] (lib.rs 121: Err(AccountBorrowFailed) only
while a mutable borrow is live; the value model has none) -/
def solana_account_info.AccountInfo.try_borrow_data
  :
  solana_account_info.AccountInfo → Result ((core.result.Result
    (core.cell.Ref (Slice Std.U8)) solana_program_error.ProgramError) ×
    (core.result.Result (core.cell.Ref (Slice Std.U8))
    solana_program_error.ProgramError → Unit)) :=
  fun a => ok (.Ok a.data, fun _ => ())

/-- [solana_hash::{Hash}::to_bytes] (solana-hash 2.3.0 lib.rs 148) -/
def solana_hash.Hash.to_bytes
  : solana_hash.Hash → Result (Array Std.U8 32#usize) :=
  fun h => F2X.arrayOfBytes h.bytes

/-- [solana_instruction::account_meta::{AccountMeta}::new] (solana-instruction 2.3.3 account_meta.rs 61) -/
def solana_instruction.account_meta.AccountMeta.new
  :
  solana_pubkey.Pubkey → Bool → Result
    solana_instruction.account_meta.AccountMeta :=
  fun k s => ok (F2X.mkMeta k s true)

/-- [solana_instruction::account_meta::{AccountMeta}::new_readonly] (account_meta.rs 97) -/
def solana_instruction.account_meta.AccountMeta.new_readonly
  :
  solana_pubkey.Pubkey → Bool → Result
    solana_instruction.account_meta.AccountMeta :=
  fun k s => ok (F2X.mkMeta k s false)

/-- [solana_instruction::TRANSACTION_LEVEL_STACK_HEIGHT] (solana-instruction 2.3.3 lib.rs 290: 1) -/
def solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT : Result Std.Usize := ok (F2X.mkUsize 1)

/-- [solana_program::program::invoke] (solana-program 2.3.0 program.rs 26: the cross-program call; a failing
callee aborts the caller, see F2/Runtime.lean) -/
@[never_extract, implemented_by F2X.invokeImpl]
def solana_program.program.invoke
  :
  solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
    Result (core.result.Result Unit solana_program_error.ProgramError) :=
  fun _ _ => fail .undef

/-- [solana_program::program::invoke_signed] (program.rs 51) -/
@[never_extract, implemented_by F2X.invokeSignedImpl]
def solana_program.program.invoke_signed
  :
  solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
    Slice (Slice (Slice Std.U8)) → Result (core.result.Result Unit
    solana_program_error.ProgramError) :=
  fun _ _ _ => fail .undef

/-- [solana_program::program::set_return_data] (program.rs 106; the syscall rejects more than 1024 bytes) -/
@[never_extract, implemented_by F2X.setReturnDataImpl]
def solana_program.program.set_return_data : Slice Std.U8 → Result Unit :=
  fun _ => fail .undef

/-- [solana_pubkey::{impl PartialEq for Pubkey}::eq] (solana-pubkey 2.4.0 lib.rs 164: derived, byte equality) -/
def solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Result Bool :=
  fun a b => ok (F2.bytesEq a.bytes b.bytes)

/-- [solana_pubkey::{Pubkey}::new_from_array] (lib.rs 471) -/
def solana_pubkey.Pubkey.new_from_array
  : Array Std.U8 32#usize → Result solana_pubkey.Pubkey :=
  fun a => ok (F2X.key (F2X.bytesOfArray a))

/-- [solana_pubkey::{Pubkey}::from_str_const] (lib.rs 476: base58 to 32 bytes, panics otherwise) -/
def solana_pubkey.Pubkey.from_str_const : Str → Result solana_pubkey.Pubkey :=
  fun s =>
    let b := F2X.bytesOfSlice s
    match (String.fromUTF8? b) with
    | some str => match F2.b58Decode str 32 with
      | some k => ok (F2X.key k)
      | none => fail .panic
    | none => fail .panic

/-- [solana_pubkey::{Pubkey}::create_with_seed] (lib.rs 522-540) -/
def solana_pubkey.Pubkey.create_with_seed
  :
  solana_pubkey.Pubkey → Str → solana_pubkey.Pubkey → Result
    (core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError) :=
  fun base seed owner =>
    match F2.createWithSeed base.bytes (F2X.bytesOfSlice seed) owner.bytes with
    | .ok k => ok (.Ok (F2X.key k))
    | .error e => ok (.Err (F2X.pubkeyErr e))

/-- [solana_pubkey::{Pubkey}::find_program_address] (lib.rs 800: panics when no bump gives an address) -/
def solana_pubkey.Pubkey.find_program_address
  :
  Slice (Slice Std.U8) → solana_pubkey.Pubkey → Result
    (solana_pubkey.Pubkey × Std.U8) :=
  fun seeds pid =>
    match F2.findProgramAddress (seeds.val.map F2X.bytesOfSlice) pid.bytes with
    | some (k, b) => ok (F2X.key k, F2X.mkU8 b)
    | none => fail .panic

/-- [solana_pubkey::{Pubkey}::create_program_address] (lib.rs 911-958) -/
def solana_pubkey.Pubkey.create_program_address
  :
  Slice (Slice Std.U8) → solana_pubkey.Pubkey → Result (core.result.Result
    solana_pubkey.Pubkey solana_pubkey.PubkeyError) :=
  fun seeds pid =>
    match F2.createProgramAddress (seeds.val.map F2X.bytesOfSlice) pid.bytes with
    | .ok k => ok (.Ok (F2X.key k))
    | .error e => ok (.Err (F2X.pubkeyErr e))

/-- [solana_pubkey::{Pubkey}::to_bytes] (lib.rs 960) -/
def solana_pubkey.Pubkey.to_bytes
  : solana_pubkey.Pubkey → Result (Array Std.U8 32#usize) :=
  fun k => F2X.arrayOfBytes k.bytes

/-- [solana_pubkey::{impl AsRef<[u8]> for Pubkey}::as_ref] (lib.rs 991) -/
def solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref
  : solana_pubkey.Pubkey → Result (Slice Std.U8) :=
  fun k => F2X.sliceOfBytes k.bytes

/-- [solana_rent::{Rent}::minimum_balance] (solana-rent 2.2.1 lib.rs 93-97:
`(((128 + n) * lamports_per_byte_year) as f64 * exemption_threshold) as u64`, u64 arithmetic wrapping as built) -/
def solana_rent.Rent.minimum_balance
  : solana_rent.Rent → Std.Usize → Result Std.U64 :=
  fun r n => ok (F2X.mkU64 (F2X.minimumBalance r n.val))

/-- [solana_rent::{Rent}::is_exempt] (lib.rs 100) -/
def solana_rent.Rent.is_exempt
  : solana_rent.Rent → Std.U64 → Std.Usize → Result Bool :=
  fun r b n => ok (decide (b.val ≥ F2X.minimumBalance r n.val))

/-- [solana_sdk_ids::bpf_loader::id] (solana-sdk-ids 2.2.1 lib.rs 8) -/
def solana_sdk_ids.bpf_loader.id : Result solana_pubkey.Pubkey :=
  ok (F2X.keyOfB58 "BPFLoader2111111111111111111111111111111111")

/-- [solana_sdk_ids::bpf_loader_upgradeable::id] (lib.rs 16) -/
def solana_sdk_ids.bpf_loader_upgradeable.id : Result solana_pubkey.Pubkey :=
  ok (F2X.keyOfB58 "BPFLoaderUpgradeab1e11111111111111111111111")

/-- [solana_sdk_ids::loader_v4::id] (lib.rs 44) -/
def solana_sdk_ids.loader_v4.id : Result solana_pubkey.Pubkey :=
  ok (F2X.keyOfB58 "LoaderV411111111111111111111111111111111111")

/-- [solana_sdk_ids::native_loader::id] (lib.rs 48) -/
def solana_sdk_ids.native_loader.id : Result solana_pubkey.Pubkey :=
  ok (F2X.keyOfB58 "NativeLoader1111111111111111111111111111111")

/-- [solana_sdk_ids::system_program::id] (lib.rs 67) -/
def solana_sdk_ids.system_program.id : Result solana_pubkey.Pubkey :=
  ok (F2X.key F2.systemId)

/-- [solana_sha256_hasher::hashv] (solana-sha256-hasher 2.3.0 lib.rs 32: SHA-256 of the concatenation) -/
def solana_sha256_hasher.hashv
  : Slice (Slice Std.U8) → Result solana_hash.Hash :=
  fun parts => ok ⟨F2.sha256 (F2.concatAll (parts.val.map F2X.bytesOfSlice))⟩

/-- [solana_system_interface::instruction::create_account] (solana-system-interface 1.0.0 instruction.rs
406-426: metas [from w s, to w s]; bincode of CreateAccount = u32 0, lamports, space, owner) -/
def solana_system_interface.instruction.create_account
  :
  solana_pubkey.Pubkey → solana_pubkey.Pubkey → Std.U64 → Std.U64 →
    solana_pubkey.Pubkey → Result solana_instruction.Instruction :=
  fun src dst lamports space owner =>
    F2X.mkInstruction (F2X.key F2.systemId) [F2X.mkMeta src true true, F2X.mkMeta dst true true]
      (F2X.le32 0 ++ F2X.le64 lamports.val ++ F2X.le64 space.val ++ owner.bytes)

/-- [solana_system_interface::instruction::create_account_with_seed] (instruction.rs 431-457: metas [from w s,
to w, base r s]; bincode of CreateAccountWithSeed = u32 3, base, seed string, lamports, space, owner) -/
def solana_system_interface.instruction.create_account_with_seed
  :
  solana_pubkey.Pubkey → solana_pubkey.Pubkey → solana_pubkey.Pubkey →
    Str → Std.U64 → Std.U64 → solana_pubkey.Pubkey → Result
    solana_instruction.Instruction :=
  fun src dst base seed lamports space owner =>
    F2X.mkInstruction (F2X.key F2.systemId)
      [F2X.mkMeta src true true, F2X.mkMeta dst false true, F2X.mkMeta base true false]
      (F2X.le32 3 ++ base.bytes ++ F2X.bincodeStr (F2X.bytesOfSlice seed) ++ F2X.le64 lamports.val ++
        F2X.le64 space.val ++ owner.bytes)

/-- [solana_system_interface::instruction::assign] (instruction.rs 621-628: metas [account w s]; u32 1, owner) -/
def solana_system_interface.instruction.assign
  :
  solana_pubkey.Pubkey → solana_pubkey.Pubkey → Result
    solana_instruction.Instruction :=
  fun k owner =>
    F2X.mkInstruction (F2X.key F2.systemId) [F2X.mkMeta k true true] (F2X.le32 1 ++ owner.bytes)

/-- [solana_system_interface::instruction::assign_with_seed] (instruction.rs 631-650: metas [address w,
base r s]; u32 10, base, seed string, owner) -/
def solana_system_interface.instruction.assign_with_seed
  :
  solana_pubkey.Pubkey → solana_pubkey.Pubkey → Str →
    solana_pubkey.Pubkey → Result solana_instruction.Instruction :=
  fun address base seed owner =>
    F2X.mkInstruction (F2X.key F2.systemId) [F2X.mkMeta address false true, F2X.mkMeta base true false]
      (F2X.le32 10 ++ base.bytes ++ F2X.bincodeStr (F2X.bytesOfSlice seed) ++ owner.bytes)

/-- [solana_system_interface::instruction::transfer] (instruction.rs 815-821: metas [from w s, to w]; u32 2,
lamports) -/
def solana_system_interface.instruction.transfer
  :
  solana_pubkey.Pubkey → solana_pubkey.Pubkey → Std.U64 → Result
    solana_instruction.Instruction :=
  fun src dst lamports =>
    F2X.mkInstruction (F2X.key F2.systemId) [F2X.mkMeta src true true, F2X.mkMeta dst false true]
      (F2X.le32 2 ++ F2X.le64 lamports.val)

/-- [solana_system_interface::instruction::allocate] (instruction.rs 1013-1016: metas [account w s]; u32 8,
space) -/
def solana_system_interface.instruction.allocate
  : solana_pubkey.Pubkey → Std.U64 → Result solana_instruction.Instruction :=
  fun k space =>
    F2X.mkInstruction (F2X.key F2.systemId) [F2X.mkMeta k true true] (F2X.le32 8 ++ F2X.le64 space.val)

/-- [solana_system_interface::instruction::allocate_with_seed] (instruction.rs 1019-1040: metas [address w,
base r s]; u32 9, base, seed string, space, owner) -/
def solana_system_interface.instruction.allocate_with_seed
  :
  solana_pubkey.Pubkey → solana_pubkey.Pubkey → Str → Std.U64 →
    solana_pubkey.Pubkey → Result solana_instruction.Instruction :=
  fun address base seed space owner =>
    F2X.mkInstruction (F2X.key F2.systemId) [F2X.mkMeta address false true, F2X.mkMeta base true false]
      (F2X.le32 9 ++ base.bytes ++ F2X.bincodeStr (F2X.bytesOfSlice seed) ++ F2X.le64 space.val ++ owner.bytes)

/-- [solana_sysvar::clock::{impl Sysvar for Clock}::get] (solana-sysvar 2.3.0 lib.rs 197, the syscall
sol_get_clock_sysvar; the value of the run, from the fixture) -/
def solana_clock.Clock.Insts.Solana_sysvarSysvar.get
  :
  Result (core.result.Result solana_clock.Clock
    solana_program_error.ProgramError) :=
  let fx := F2.theFixture
  ok (.Ok { slot := F2X.mkU64 fx.clockSlot, epoch_start_timestamp := F2X.mkI64 fx.clockEpochStart,
            epoch := F2X.mkU64 fx.clockEpoch, leader_schedule_epoch := F2X.mkU64 fx.clockLeaderEpoch,
            unix_timestamp := F2X.mkI64 fx.clockUnix })

/-- [solana_sysvar::rent::{impl Sysvar for Rent}::get] (lib.rs 197, the syscall sol_get_rent_sysvar; from the
fixture) -/
def solana_rent.Rent.Insts.Solana_sysvarSysvar.get
  :
  Result (core.result.Result solana_rent.Rent
    solana_program_error.ProgramError) :=
  let fx := F2.theFixture
  ok (.Ok { lamports_per_byte_year := fx.rentLpby, exemption_threshold := Float.ofBits fx.rentThresholdBits,
            burn_percent := fx.rentBurn })

/-- [aspis_pool::account_write::write_account_data_v1] (programs/aspis-pool/src/account_write.rs 19-26), the
write boundary of ASPIS-PIN-RULES section 5, executed by its byte contract (F2/Runtime.lean `boundaryWrite`) -/
@[never_extract, implemented_by F2X.writeImpl]
def account_write.write_account_data_v1
  :
  solana_account_info.AccountInfo → Std.Usize → Std.Usize → Slice Std.U8
    → Result (core.result.Result Unit solana_program_error.ProgramError) :=
  fun _ _ _ _ => fail .undef

/-- [aspis_pool::account_write::invoke_copy_v1] (account_write.rs 51-70 at 17ac974ab2e): the call as `invoke`,
then the copy of `account_infos[index]` after it -/
@[never_extract, implemented_by F2X.invokeCopyImpl]
def account_write.invoke_copy_v1
  :
  solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
    Std.Usize → Result (core.result.Result account_write.AccountCopyV1
    solana_program_error.ProgramError) :=
  fun _ _ _ => fail .undef

/-- [aspis_pool::account_write::invoke_copy_two_v1] (account_write.rs 72-103): the call as `invoke`, then the
copies of `account_infos[first]` and `account_infos[second]` -/
@[never_extract, implemented_by F2X.invokeCopyTwoImpl]
def account_write.invoke_copy_two_v1
  :
  solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
    Std.Usize → Std.Usize → Result (core.result.Result
    (account_write.AccountCopyV1 × account_write.AccountCopyV1)
    solana_program_error.ProgramError) :=
  fun _ _ _ _ => fail .undef

/-- [aspis_pool::account_write::invoke_signed_copy_v1] (account_write.rs 110-130 at 43f80fd9d67): the call as
`invoke_signed`, then the copy of `account_infos[index]` after it -/
@[never_extract, implemented_by F2X.invokeSignedCopyImpl]
def account_write.invoke_signed_copy_v1
  :
  solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
    Slice (Slice (Slice Std.U8)) → Std.Usize → Result (core.result.Result
    account_write.AccountCopyV1 solana_program_error.ProgramError) :=
  fun _ _ _ _ => fail .undef

/-- [aspis_pool::account_write::invoke_signed_copy_owner_and_account_v1] (account_write.rs 132-156): the call as
`invoke_signed`, then the owner of `account_infos[owner_index]` and the copy of `account_infos[index]` after it -/
@[never_extract, implemented_by F2X.invokeSignedCopyOwnerAndAccountImpl]
def account_write.invoke_signed_copy_owner_and_account_v1
  :
  solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
    Slice (Slice (Slice Std.U8)) → Std.Usize → Std.Usize → Result
    (core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
    solana_program_error.ProgramError) :=
  fun _ _ _ _ _ => fail .undef

/-- [aspis_pool::account_write::invoke_signed_copy_two_v1] (account_write.rs 105-137): the call as
`invoke_signed`, then the two copies -/
@[never_extract, implemented_by F2X.invokeSignedCopyTwoImpl]
def account_write.invoke_signed_copy_two_v1
  :
  solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
    Slice (Slice (Slice Std.U8)) → Std.Usize → Std.Usize → Result
    (core.result.Result (account_write.AccountCopyV1 ×
    account_write.AccountCopyV1) solana_program_error.ProgramError) :=
  fun _ _ _ _ _ => fail .undef

/-- [aspis_pool::processor::runtime_stack_height_v1] (processor.rs 786-795: the sol_get_stack_height syscall
on Solana; the fixture's value, 1 for a transaction-level instruction) -/
def processor.runtime_stack_height_v1 : Result Std.Usize := ok (F2X.mkUsize F2.theFixture.stackHeight)

/-- Status: target not yet established. account_write.rs form 6. -/
@[never_extract, implemented_by F2X.invokeReturnImpl]
def account_write.invoke_for_return_data_v1
  :
  solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
    Result (core.result.Result (Option (solana_pubkey.Pubkey × (alloc.vec.Vec
    Std.U8))) solana_program_error.ProgramError) :=
  fun _ _ => fail .undef

/-- [core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch] -/
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} :
  Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  fun o =>
    match o with
    | some v => ok (.Continue v)
    | none => ok (.Break none)

/-- [core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual] -/
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) : Option Never → Result (Option T) :=
  fun _ => ok none

/-- [solana_sdk_ids::sysvar::instructions::ID] -/
def solana_sdk_ids.sysvar.instructions.ID : Result solana_pubkey.Pubkey :=
  ok (F2X.keyOfB58 "Sysvar1nstructions1111111111111111111111111")

/-- [aspis_pool::account_write::transfer_lamports_v1] -/
@[never_extract, implemented_by F2X.transferLamportsImpl]
def account_write.transfer_lamports_v1
  :
  solana_account_info.AccountInfo → solana_account_info.AccountInfo →
    Std.U64 → Result (core.result.Result Unit
    solana_program_error.ProgramError) :=
  fun _ _ _ => fail .undef
