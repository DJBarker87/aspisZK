-- F1 (fidelity run of ASPIS-PIN-RULES section 3, verifier program), TEST ONLY.
-- Executable realisation of the eight external types of the verifier emission
-- W/x7/runs/4dceeaab48e/verifier/aeneas/raw/AspisX1/TypesExternal_Template.lean
-- (sha256 0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910). The emitted `Types.lean` imports
-- this module by name; it is compiled unedited against it. Same names, arities and namespaces as the
-- template's axioms; each type holds the data the Rust value carries, as the fidelity driver needs it.
-- Never imported by a proof; not part of the emission.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/-- [core::array::iter::IntoIter] (core/src/array/iter.rs:20): `data: [MaybeUninit<T>; N]` and
    `alive: IndexRange`. Realised as the array and the alive range `[start, stop)`. -/
structure core.array.iter.IntoIter (T : Type u) (N : Std.Usize) where
  data : Array T N
  start : Nat
  stop : Nat

/-- [core::cell::RefCell] (core/src/cell.rs:852): the value and the borrow flag (`BorrowFlag`, isize):
    0 unused, positive the number of shared borrows, negative a mutable borrow. -/
structure core.cell.RefCell (T : Type u) where
  value : T
  borrow : Int

/-- [core::cell::Ref] (core/src/cell.rs:1617): a shared borrow; realised as the borrowed value. -/
structure core.cell.Ref (T : Type u) where
  value : T

/-- [core::str::error::Utf8Error] (core/src/str/error.rs:47): `valid_up_to: usize`, `error_len: Option<u8>`. -/
structure core.str.error.Utf8Error where
  valid_up_to : Std.Usize
  error_len : Option Std.U8

/-- [alloc::collections::TryReserveError] (alloc/src/collections/mod.rs:71): the kind
    `CapacityOverflow` or `AllocError` (the layout of the failed request is not kept). -/
inductive alloc.collections.TryReserveError where
  | CapacityOverflow
  | AllocError

/-- [alloc::rc::Rc] (alloc/src/rc.rs:324): realised as the shared value (no reference count). -/
structure alloc.rc.Rc (T : Type u) where
  value : T

/-- [solana_pubkey::Pubkey] (solana-pubkey 2.4.0 src/lib.rs:166): `pub struct Pubkey([u8; 32])`. -/
structure solana_pubkey.Pubkey where
  bytes : Array Std.U8 32#usize

/-- [solana_hash::Hash] (solana-hash 2.3.0 src/lib.rs:53): `pub struct Hash([u8; 32])`. -/
structure solana_hash.Hash where
  bytes : Array Std.U8 32#usize
