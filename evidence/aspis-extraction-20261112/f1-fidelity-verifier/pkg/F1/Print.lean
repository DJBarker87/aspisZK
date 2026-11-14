/-
F1 (fidelity run, test only). Printing of results in the same text the Rust harness prints: a Rust error value
by its `Debug` name, an Aeneas `Result` by its outcome. Never imported by a proof.
-/
module
public import Aeneas
public import AspisX1.Types
public import F1.Sha256
@[expose] public section
open Aeneas Aeneas.Std AspisX1

namespace F1.Pr

def programError : solana_program_error.ProgramError → String
  | .Custom n => s!"Custom({n.val})"
  | .InvalidArgument => "InvalidArgument"
  | .InvalidInstructionData => "InvalidInstructionData"
  | .InvalidAccountData => "InvalidAccountData"
  | .AccountDataTooSmall => "AccountDataTooSmall"
  | .InsufficientFunds => "InsufficientFunds"
  | .IncorrectProgramId => "IncorrectProgramId"
  | .MissingRequiredSignature => "MissingRequiredSignature"
  | .AccountAlreadyInitialized => "AccountAlreadyInitialized"
  | .UninitializedAccount => "UninitializedAccount"
  | .NotEnoughAccountKeys => "NotEnoughAccountKeys"
  | .AccountBorrowFailed => "AccountBorrowFailed"
  | .MaxSeedLengthExceeded => "MaxSeedLengthExceeded"
  | .InvalidSeeds => "InvalidSeeds"
  | .BorshIoError s => s!"BorshIoError({s})"
  | .AccountNotRentExempt => "AccountNotRentExempt"
  | .UnsupportedSysvar => "UnsupportedSysvar"
  | .IllegalOwner => "IllegalOwner"
  | .MaxAccountsDataAllocationsExceeded => "MaxAccountsDataAllocationsExceeded"
  | .InvalidRealloc => "InvalidRealloc"
  | .MaxInstructionTraceLengthExceeded => "MaxInstructionTraceLengthExceeded"
  | .BuiltinProgramsMustConsumeComputeUnits => "BuiltinProgramsMustConsumeComputeUnits"
  | .InvalidAccountOwner => "InvalidAccountOwner"
  | .ArithmeticOverflow => "ArithmeticOverflow"
  | .Immutable => "Immutable"
  | .IncorrectAuthority => "IncorrectAuthority"

def verifierError : aspis_r1_cost_probe.verifier.Error → String
  | .Parse => "Parse"
  | .Semantic => "Semantic"
  | .Transcript => "Transcript"
  | .Relation => "Relation"
  | .Merkle => "Merkle"
  | .Query => "Query"
  | .Checkpoint => "Checkpoint"
  | .Allocation => "Allocation"

def aeneasError : Aeneas.Std.Error → String
  | .assertionFailure => "assertionFailure"
  | .integerOverflow => "integerOverflow"
  | .divisionByZero => "divisionByZero"
  | .arrayOutOfBounds => "arrayOutOfBounds"
  | .maximumSizeExceeded => "maximumSizeExceeded"
  | .panic => "panic"
  | .undef => "undef"

/-- The outcome of an emitted function: `ok:<value>`, `fail:<Aeneas error>` (a Rust panic or a failed
    checked operation), or `div` (non-termination, never expected here). -/
def outcome {α} (r : Result α) (show : α → String) : String :=
  match r.match with
  | .ok a => show a
  | .div => "div"
  | .vis (.fail e) _ => s!"fail:{aeneasError e}"

def rustResult {T E} (r : core.result.Result T E) (okShow : T → String) (errShow : E → String) : String :=
  match r with
  | .Ok t => s!"Ok({okShow t})"
  | .Err e => s!"Err({errShow e})"

def jsonString (s : String) : String :=
  "\"" ++ (s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c.toNat < 32 then acc.push '?' else acc.push c) "") ++ "\""

def hex := F1.Sha256.hex

end F1.Pr
