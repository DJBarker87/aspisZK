-- F2 fidelity harness (test-only, not a proof): executable realisations of the nine external TYPES of the
-- Pool emission (W/x7/runs/4dceeaab48e/pool/aeneas/raw/AspisX2/TypesExternal_Template.lean, sha256
-- cc468c968a4196ad6cb03695ca11e41ef5bdef38d3229bf83263ad2badba4e8c). Same names as the template, in the same
-- (root) namespace; `axiom` replaced by a definition. Deviation from the template's signatures, all of the
-- same kind: the five type constructors take `(T : Type)` instead of `(T : Type _)`, because a realisation that
-- holds a value of `T` must live in `Type` when `T` does; the emission uses each of them only at `Type`.
-- Value model: an `Rc<RefCell<T>>` field of `AccountInfo` is the value it holds (no sharing, no mutation),
-- which is how every read of the emitted code treats it.
module
public import Aeneas
public import F2.Base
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

namespace F2
/-- `core::slice::iter::Chunks`: the remaining elements and the chunk size (core/src/slice/iter.rs 1478). -/
structure ChunksV (T : Type) where
  rest : List T
  size : Nat
/-- `core::str::error::Utf8Error` (core/src/str/error.rs 47): `valid_up_to` and `error_len`; the emission never
reads its fields. -/
structure Utf8ErrorV where
  valid_up_to : Nat
/-- a 32-byte value: `solana_pubkey::Pubkey` (solana-pubkey 2.4.0 lib.rs 166, `[u8; 32]`) and
`solana_hash::Hash` (solana-hash 2.3.0 lib.rs 53, `[u8; 32]`). -/
structure Bytes32 where
  bytes : ByteArray
/-- `solana_rent::Rent` (solana-rent 2.2.1 lib.rs 32-40): lamports per byte-year (u64), exemption threshold
(f64), burn percent (u8). -/
structure RentV where
  lamports_per_byte_year : Nat
  exemption_threshold : Float
  burn_percent : Nat
end F2

/-- [core::cell::RefCell]: the value held (value model of the account fields). -/
abbrev core.cell.RefCell (T : Type) : Type := T

/-- [core::cell::Ref]: the value borrowed. -/
abbrev core.cell.Ref (T : Type) : Type := T

/-- [core::mem::maybe_uninit::MaybeUninit]: not reached from the Pool entry point; the value. -/
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type) : Type := T

/-- [core::slice::iter::Chunks] -/
abbrev core.slice.iter.Chunks (T : Type) : Type := F2.ChunksV T

/-- [core::str::error::Utf8Error] -/
abbrev core.str.error.Utf8Error : Type := F2.Utf8ErrorV

/-- [alloc::rc::Rc]: the value (value model). -/
abbrev alloc.rc.Rc (T : Type) : Type := T

/-- [solana_pubkey::Pubkey] -/
abbrev solana_pubkey.Pubkey : Type := F2.Bytes32

/-- [solana_hash::Hash] -/
abbrev solana_hash.Hash : Type := F2.Bytes32

/-- [solana_rent::Rent] -/
abbrev solana_rent.Rent : Type := F2.RentV
