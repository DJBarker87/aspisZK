-- F1 (fidelity run of ASPIS-PIN-RULES section 3, verifier program), TEST ONLY.
-- Executable realisation of the 42 external functions of the verifier emission
-- W/x7/runs/4dceeaab48e/verifier/aeneas/raw/AspisX1/FunsExternal_Template.lean
-- (sha256 9326c13fda5d8d61123ce219527b1d2cc1a04381c983c163f2afef91047137bd): every `axiom` of the template is a
-- `def` here with the same name, the same binders and the same type, and a body that implements the Rust
-- semantics of the item at the source cited in its doc comment (Rust 1.94.1 library sources and the cargo
-- registry crates of the host build). The emitted `Funs.lean` imports this module by name and is compiled
-- unedited against it. Each realisation is tested against the Rust item (F1.SelfTest and the Rust harness
-- f1_host). Runtime items record what they observe through `F1.Env` (log, return data, writes, digests).
-- Where the Solana build and the host build of an item differ, the doc comment says which one is realised.
-- Never imported by a proof; not part of the emission.
module
public import Aeneas
public import AspisX1.Types
public import F1.Bytes
public import F1.Sha256
public import F1.Ed25519
public import F1.Env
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
set_option maxRecDepth 4096
open AspisX1

namespace F1.Ext

/-- `true` iff no position has `ne x y` (the generic `SlicePartialEq::equal`, core/src/slice/cmp.rs:112-126:
    lengths first, then `self[idx] != other[idx]` in index order, stopping at the first unequal pair). -/
def sliceEqByNe {T U : Type _} (ne : T → U → Result Bool) : List T → List U → Result Bool
  | [], [] => ok true
  | x :: xs, y :: ys => do
    let b ← ne x y
    if b then ok false else sliceEqByNe ne xs ys
  | _, _ => ok false

def lowBytes (b : ByteArray) : List Nat := b.toList.map (·.toNat)

/-- `run_utf8_validation` (core/src/str/validations.rs:126-215, Rust 1.94.1): `none` if valid, otherwise
    `(valid_up_to, error_len)`. The ASCII block fast path of the Rust code skips only bytes below 0x80 and
    does not change the result. -/
def utf8Error (v : Array Nat) : Option (Nat × Option Nat) := Id.run do
  let len := v.size
  let isCont := fun (b : Nat) => 0x80 ≤ b && b ≤ 0xBF
  let mut index := 0
  while index < len do
    let old := index
    let first := v[index]!
    if first >= 128 then
      let w := if 0xC2 ≤ first && first ≤ 0xDF then 2
        else if 0xE0 ≤ first && first ≤ 0xEF then 3
        else if 0xF0 ≤ first && first ≤ 0xF4 then 4 else 0
      if w == 2 then
        index := index + 1
        if index >= len then return some (old, none)
        if !isCont v[index]! then return some (old, some 1)
      else if w == 3 then
        index := index + 1
        if index >= len then return some (old, none)
        let s := v[index]!
        let pairOk := (first == 0xE0 && 0xA0 ≤ s && s ≤ 0xBF) || (0xE1 ≤ first && first ≤ 0xEC && isCont s)
          || (first == 0xED && 0x80 ≤ s && s ≤ 0x9F) || (0xEE ≤ first && first ≤ 0xEF && isCont s)
        if !pairOk then return some (old, some 1)
        index := index + 1
        if index >= len then return some (old, none)
        if !isCont v[index]! then return some (old, some 2)
      else if w == 4 then
        index := index + 1
        if index >= len then return some (old, none)
        let s := v[index]!
        let pairOk := (first == 0xF0 && 0x90 ≤ s && s ≤ 0xBF) || (0xF1 ≤ first && first ≤ 0xF3 && isCont s)
          || (first == 0xF4 && 0x80 ≤ s && s ≤ 0x8F)
        if !pairOk then return some (old, some 1)
        index := index + 1
        if index >= len then return some (old, none)
        if !isCont v[index]! then return some (old, some 2)
        index := index + 1
        if index >= len then return some (old, none)
        if !isCont v[index]! then return some (old, some 3)
      else
        return some (old, some 1)
    index := index + 1
  return none

def pdaMarker : ByteArray := "ProgramDerivedAddress".toUTF8

/-- The 32 bytes of `bpf_loader_upgradeable::ID` = `BPFLoaderUpgradeab1e11111111111111111111111`
    (solana-sdk-ids 2.2.1 src/lib.rs:16), as decoded by the X7 constants check
    (02a8f6914e88a1b0e210153ef763ae2b00c2b93d16c124d2c0537a1004800000). -/
def bpfLoaderUpgradeable : List Nat :=
  [0x02, 0xa8, 0xf6, 0x91, 0x4e, 0x88, 0xa1, 0xb0, 0xe2, 0x10, 0x15, 0x3e, 0xf7, 0x63, 0xae, 0x2b,
   0x00, 0xc2, 0xb9, 0x3d, 0x16, 0xc1, 0x24, 0xd2, 0xc0, 0x53, 0x7a, 0x10, 0x04, 0x80, 0x00, 0x00]

def keyBytes (k : solana_pubkey.Pubkey) : ByteArray := F1.bytesOfArray k.bytes

/-- The byte contract of `write_lamports` (PIN-RULES section 5): the result and the write it makes (none when
    the lamports handle is borrowed). -/
def writeLamportsContract (a : solana_account_info.AccountInfo) (v : Std.U64) :
    core.result.Result Unit solana_program_error.ProgramError × F1.WriteEvent :=
  let failed := a.lamports.value.borrow != 0
  ((if failed then .Err .AccountBorrowFailed else .Ok ()),
   { key := keyBytes a.key, kind := "lamports", value := v.val, ok := !failed })

/-- The byte contract of `write_zero_data`: the result and the write it makes (every data byte 0; none when the
    data handle is borrowed). -/
def writeZeroContract (a : solana_account_info.AccountInfo) :
    core.result.Result Unit solana_program_error.ProgramError × F1.WriteEvent :=
  let failed := a.data.value.borrow != 0
  ((if failed then .Err .AccountBorrowFailed else .Ok ()),
   { key := keyBytes a.key, kind := "zero-data", value := a.data.value.value.val.length, ok := !failed })

end F1.Ext

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::ne]:
    Source: '/rustc/library/core/src/array/equality.rs', lines 55:4-55:40
    Rust 1.94.1 core/src/array/equality.rs:55-60: `match self.as_array::<N>() { Some(b) => *b != *other,
    None => true }`; `[T; N] != [U; N]` is `spec_ne` (lines 146-148, 159-161) = `a[..] != b[..]` = not
    `SlicePartialEq::equal` (core/src/slice/cmp.rs:112-126). -/
@[rust_fun "core::array::equality::{core::cmp::PartialEq<[@T], [@U; @N]>}::ne"]
def Slice.Insts.CoreCmpPartialEqArray.ne
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a =>
    if s.val.length != N.val then ok true
    else do
      let e ← F1.Ext.sliceEqByNe cmpPartialEqInst.ne s.val a.val
      ok (!e)

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::eq]:
    Source: '/rustc/library/core/src/array/equality.rs', lines 48:4-48:40
    Rust 1.94.1 core/src/array/equality.rs:48-53: `match self.as_array::<N>() { Some(b) => *b == *other,
    None => false }`; `[T; N] == [U; N]` is `spec_eq` = `a[..] == b[..]` = `SlicePartialEq::equal`. -/
@[rust_fun "core::array::equality::{core::cmp::PartialEq<[@T], [@U; @N]>}::eq"]
def Slice.Insts.CoreCmpPartialEqArray.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a =>
    if s.val.length != N.val then ok false
    else F1.Ext.sliceEqByNe cmpPartialEqInst.ne s.val a.val

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for &'_0 [T]}::eq]:
    Source: '/rustc/library/core/src/array/equality.rs', lines 86:4-86:40
    Rust 1.94.1 core/src/array/equality.rs:86-88: `**self == *other`, the impl for `[T]` above. -/
@[rust_fun
  "core::array::equality::{core::cmp::PartialEq<&'0 [@T], [@U; @N]>}::eq"]
def Shared0Slice.Insts.CoreCmpPartialEqArray.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a => Slice.Insts.CoreCmpPartialEqArray.eq cmpPartialEqInst s a

/-- [core::array::iter::{impl core::iter::traits::collect::IntoIterator<T, core::array::iter::IntoIter<T, N>> for [T; N]}::into_iter]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 59:4-59:40
    Rust: the iterator owns the array with every index alive (`alive: IndexRange::zero_to(N)`). -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type _} {N : Std.Usize} :
  Array T N → Result (core.array.iter.IntoIter T N) :=
  fun a => ok { data := a, start := 0, stop := N.val }

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::next]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 245:4-245:44
    Rust: `self.alive.next().map(|idx| unsafe { self.data.get_unchecked(idx).assume_init_read() })`: the
    element at the front of the alive range, which then starts one later. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type _} {N : Std.Usize} :
  core.array.iter.IntoIter T N → Result ((Option T) ×
    (core.array.iter.IntoIter T N)) :=
  fun it =>
    if it.start < it.stop then
      match it.data.val[it.start]? with
      | some x => ok (some x, { it with start := it.start + 1 })
      | none => fail .arrayOutOfBounds
    else ok (none, it)

/-- [core::array::{[T; N]}::map]:
    Source: '/rustc/library/core/src/array/mod.rs', lines 609:4-613:28
    Rust: `f` (an `FnMut`) is called once per element, in index order, and the results form the new array. -/
@[rust_fun "core::array::{[@T; @N]}::map"]
def core.array.Array.map
  {T : Type _} {F : Type _} {U : Type _} {N : Std.Usize}
  (opsfunctionFnMutFTupleTUInst : core.ops.function.FnMut F T U) :
  Array T N → F → Result (Array U N) :=
  fun a f => do
    let (ys, _) ← a.val.foldlM (fun (acc : List U × F) x => do
      let (y, f') ← opsfunctionFnMutFTupleTUInst.call_mut acc.2 x
      ok (y :: acc.1, f')) ([], f)
    let l := ys.reverse
    if h : l.length = N.val then ok (Array.from l h) else fail .panic

/-- [core::cell::{impl core::ops::deref::Deref<T> for core::cell::Ref<'_0, T>}::deref]:
    Source: '/rustc/library/core/src/cell.rs', lines 1631:4-1631:25
    Rust: the borrowed value. -/
@[rust_fun
  "core::cell::{core::ops::deref::Deref<core::cell::Ref<'0, @T>, @T>}::deref"]
def core.cell.Ref.Insts.CoreOpsDerefDeref.deref
  {T : Type _} : core.cell.Ref T → Result T :=
  fun r => ok r.value

/-- [core::hint::black_box]:
    Source: '/rustc/library/core/src/hint.rs', lines 490:0-490:40
    Rust: the identity (an optimisation barrier only). -/
@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type _} : T → Result T := fun x => ok x

/-- [core::iter::traits::iterator::Iterator::any]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2897:4-2900:37
    Rust: `self.try_fold((), check(f)) == ControlFlow::Break(())`: `next` until it gives `None` (false) or an
    item for which `f` returns true (true); the iterator is left after that item. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::any"]
def core.iter.traits.iterator.Iterator.any.default
  {Self : Type _} {F : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  Self → F → Result (Bool × Self) :=
  fun self f => loop (fun (st : Self × F) => do
      let (o, it) ← IteratorInst.next st.1
      match o with
      | none => ok (Aeneas.Std.ControlFlow.done (false, it))
      | some x =>
        let (b, f') ← opsfunctionFnMutFTupleClause0_ItemBoolInst.call_mut st.2 x
        if b then ok (Aeneas.Std.ControlFlow.done (true, it))
        else ok (Aeneas.Std.ControlFlow.cont (it, f'))) (self, f)

/-- [core::ops::range::{impl core::clone::Clone for core::ops::range::Range<Idx>}::clone]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 84:15-84:20
    Rust: `#[derive(Clone)]`: `Range { start: self.start.clone(), end: self.end.clone() }`. -/
@[rust_fun
  "core::ops::range::{core::clone::Clone<core::ops::range::Range<@Idx>>}::clone"]
def core.ops.range.Range.Insts.CoreCloneClone.clone
  {Idx : Type _} (cloneCloneInst : core.clone.Clone Idx) :
  core.ops.range.Range Idx → Result (core.ops.range.Range Idx) :=
  fun r => do
    let s ← cloneCloneInst.clone r.start
    let e ← cloneCloneInst.clone r.end
    ok { start := s, «end» := e }

/-- [core::option::{core::option::Option<&'_0 T>}::copied]:
    Source: '/rustc/library/core/src/option.rs', lines 2135:4-2137:16
    Rust: `match self { Some(&v) => Some(v), None => None }` (a bitwise copy). -/
@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied
  {T : Type _} (markerCopyInst : core.marker.Copy T) :
  Option T → Result (Option T) := fun o => ok o

/-- [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq]:
    Source: '/rustc/library/core/src/option.rs', lines 2441:4-2441:38
    Rust: `(Some(l), Some(r)) => *l == *r, (None, None) => true, _ => false`. -/
@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Option T → Option T → Result Bool :=
  fun a b => match a, b with
    | some l, some r => cmpPartialEqInst.eq l r
    | none, none => ok true
    | _, _ => ok false

/-- [core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch]:
    Source: '/rustc/library/core/src/option.rs', lines 2875:4-2875:64
    Rust: `Some(v) => ControlFlow::Continue(v), None => ControlFlow::Break(None)`. -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} :
  Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  fun o => match o with
    | some v => ok (core.ops.control_flow.ControlFlow.Continue v)
    | none => ok (core.ops.control_flow.ControlFlow.Break none)

/-- [core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual]:
    Source: '/rustc/library/core/src/option.rs', lines 2889:4-2889:49
    Rust: `match residual { None => None }`. -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) : Option Never → Result (Option T) :=
  fun _ => ok none

/-- [core::result::{core::result::Result<T, E>}::unwrap_or_else]:
    Source: '/rustc/library/core/src/result.rs', lines 1613:4-1615:53
    Rust: `match self { Ok(t) => t, Err(e) => op(e) }`. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or_else"]
def core.result.Result.unwrap_or_else
  {T : Type _} {E : Type _} {F : Type _} (opsfunctionFnOnceFTupleETInst :
  core.ops.function.FnOnce F E T) :
  core.result.Result T E → F → Result T :=
  fun r f => match r with
    | .Ok t => ok t
    | .Err e => opsfunctionFnOnceFTupleETInst.call_once f e

/-- [core::result::{impl core::clone::Clone for core::result::Result<T, E>}::clone]:
    Source: '/rustc/library/core/src/result.rs', lines 1896:4-1896:27
    Rust: `Ok(x) => Ok(x.clone()), Err(x) => Err(x.clone())`. -/
@[rust_fun
  "core::result::{core::clone::Clone<core::result::Result<@T, @E>>}::clone"]
def core.result.Result.Insts.CoreCloneClone.clone
  {T : Type _} {E : Type _} (cloneCloneInst : core.clone.Clone T)
  (cloneCloneInst1 : core.clone.Clone E) :
  core.result.Result T E → Result (core.result.Result T E) :=
  fun r => match r with
    | .Ok x => do let y ← cloneCloneInst.clone x; ok (.Ok y)
    | .Err x => do let y ← cloneCloneInst1.clone x; ok (.Err y)

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 321:12-324:45; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Rust: `while let Some(x) = self.next() { if f(x) { return true; } } false`. -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  {T : Type _} {F : Type _} (opsfunctionFnMutFTupleSharedATBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.slice.iter.Iter T → F → Result (Bool × (core.slice.iter.Iter T)) :=
  fun self f => loop (fun (st : core.slice.iter.Iter T × F) => do
      let (o, it) ← core.slice.iter.IteratorSliceIter.next st.1
      match o with
      | none => ok (Aeneas.Std.ControlFlow.done (false, it))
      | some x =>
        let (b, f') ← opsfunctionFnMutFTupleSharedATBoolInst.call_mut st.2 x
        if b then ok (Aeneas.Std.ControlFlow.done (true, it))
        else ok (Aeneas.Std.ControlFlow.cont (it, f'))) (self, f)

/-- [core::slice::{[T]}::first]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 157:4-157:43
    Rust: `if let [first, ..] = self { Some(first) } else { None }`. -/
@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type _} : Slice T → Result (Option T) :=
  fun s => ok s.val.head?

/-- [core::slice::{[T]}::starts_with]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 2632:4-2634:21
    Rust 1.94.1 core/src/slice/mod.rs:2619-2625: `let n = needle.len(); self.len() >= n && needle == &self[..n]`
    (`SlicePartialEq::equal(needle, &self[..n])`, element `!=` with the needle on the left). -/
@[rust_fun "core::slice::{[@T]}::starts_with"]
def core.slice.Slice.starts_with
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Slice T → Slice T → Result Bool :=
  fun s needle =>
    let n := needle.val.length
    if s.val.length >= n then F1.Ext.sliceEqByNe cmpPartialEqInst.ne needle.val (s.val.take n)
    else ok false

/-- [core::str::converts::from_utf8]:
    Source: '/rustc/library/core/src/str/converts.rs', lines 89:0-89:59
    Rust: `match run_utf8_validation(v) { Ok(_) => Ok(unsafe { from_utf8_unchecked(v) }), Err(err) => Err(err) }`
    (validation as `F1.Ext.utf8Error`). A `str` is its bytes. -/
@[rust_fun "core::str::converts::from_utf8"]
def core.str.converts.from_utf8
  : Slice Std.U8 → Result (core.result.Result Str core.str.error.Utf8Error) :=
  fun s =>
    match F1.Ext.utf8Error (s.val.map (·.val)).toArray with
    | none => ok (.Ok s)
    | some (upTo, len) =>
      ok (.Err { valid_up_to := F1.usize upTo, error_len := len.map F1.u8 })

/-- [core::str::{str}::as_bytes]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 514:4-514:41
    Rust: the same bytes. -/
@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes : Str → Result (Slice Std.U8) := fun s => ok s

/-- [alloc::boxed::convert::{impl core::convert::TryFrom<alloc::boxed::Box<[T]>, alloc::boxed::Box<[T]>> for alloc::boxed::Box<[T; N]>}::try_from]:
    Source: '/rustc/library/alloc/src/boxed/convert.rs', lines 272:4-272:67
    Rust: `if boxed_slice.len() == N { Ok(unsafe { boxed_slice_as_array_unchecked(boxed_slice) }) } else { Err(boxed_slice) }`. -/
@[rust_fun
  "alloc::boxed::convert::{core::convert::TryFrom<Box<[@T; @N]>, Box<[@T]>, Box<[@T]>>}::try_from"]
def BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from
  {T : Type _} (N : Std.Usize) :
  Slice T → Result (core.result.Result (Array T N) (Slice T)) :=
  fun s => if h : s.val.length = N.val then ok (.Ok (Array.from s.val h)) else ok (.Err s)

/-- [alloc::vec::{alloc::vec::Vec<T>}::try_reserve_exact]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1578:4-1578:89
    Rust (alloc/src/raw_vec): `Err(CapacityOverflow)` if `len + additional` overflows `usize` or the byte size
    of the new capacity exceeds `isize::MAX`, `Err(AllocError)` if the allocator fails, otherwise `Ok(())`; the
    contents are unchanged. Realised: `CapacityOverflow` when `len + additional` exceeds `isize::MAX` (exact for
    one-byte elements; for larger elements Rust's bound is lower by the element size). Allocator failure is
    not modelled. The one caller (`aspis_core::r0::heap::filled`) asks for compile-time constant counts (three
    `[QM31; 29]` values and `LOGICAL_SEMANTIC + LOGICAL_Y1` bytes). -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::try_reserve_exact"]
def alloc.vec.Vec.try_reserve_exact
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Std.Usize → Result ((core.result.Result Unit
    alloc.collections.TryReserveError) × (alloc.vec.Vec T)) :=
  fun v n =>
    if v.slice.val.length + n.val > Usize.max / 2 then ok (.Err .CapacityOverflow, v)
    else ok (.Ok (), v)

/-- [alloc::vec::{alloc::vec::Vec<T>}::into_boxed_slice]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1731:4-1731:52
    Rust: the same elements (spare capacity dropped). -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::into_boxed_slice"]
def alloc.vec.Vec.into_boxed_slice
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result (Slice T) := fun v => ok v.slice

/-- [solana_account_info::{solana_account_info::AccountInfo<'a>}::try_lamports]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-account-info-2.3.0/src/lib.rs', lines 76:4-76:59
    Rust (lines 76-78, 109-113): `Ok(**self.try_borrow_lamports()?)`, the borrow failing with
    `AccountBorrowFailed` while the lamports are mutably borrowed. -/
@[rust_fun
  "solana_account_info::{solana_account_info::AccountInfo<'a>}::try_lamports"]
def solana_account_info.AccountInfo.try_lamports
  :
  solana_account_info.AccountInfo → Result (core.result.Result Std.U64
    solana_program_error.ProgramError) :=
  fun a => if a.lamports.value.borrow < 0 then ok (.Err .AccountBorrowFailed)
    else ok (.Ok a.lamports.value.value)

/-- [solana_account_info::{solana_account_info::AccountInfo<'a>}::try_borrow_data]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-account-info-2.3.0/src/lib.rs', lines 121:4-121:73
    Rust (lines 121-125): `self.data.try_borrow().map_err(|_| ProgramError::AccountBorrowFailed)`; fails
    while the data is mutably borrowed. The second component is the emitted backward function (nothing to
    give back: the borrow is shared). -/
@[rust_fun
  "solana_account_info::{solana_account_info::AccountInfo<'a>}::try_borrow_data"]
def solana_account_info.AccountInfo.try_borrow_data
  :
  solana_account_info.AccountInfo → Result ((core.result.Result
    (core.cell.Ref (Slice Std.U8)) solana_program_error.ProgramError) ×
    (core.result.Result (core.cell.Ref (Slice Std.U8))
    solana_program_error.ProgramError → Unit)) :=
  fun a =>
    if a.data.value.borrow < 0 then ok (.Err .AccountBorrowFailed, fun _ => ())
    else ok (.Ok { value := a.data.value.value }, fun _ => ())

/-- [solana_hash::{solana_hash::Hash}::to_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-hash-2.3.0/src/lib.rs', lines 148:4-148:45
    Rust: `self.0`. -/
@[rust_fun "solana_hash::{solana_hash::Hash}::to_bytes"]
def solana_hash.Hash.to_bytes
  : solana_hash.Hash → Result (Array Std.U8 32#usize) := fun h => ok h.bytes

/-- [solana_msg::sol_log]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-msg-2.2.1/src/lib.rs', lines 41:0-41:29
    Rust (lines 41-49): the `sol_log_` syscall on Solana (a "Program log: <message>" line), `println!` on the
    host. Realised: the message is recorded (`F1.recordLog`, an `F1REC log` line); returns `()`. -/
@[rust_fun "solana_msg::sol_log"]
def solana_msg.sol_log : Str → Result Unit :=
  fun s => if F1.recordLog (F1.textOfBytes (F1.bytesOfSlice s)) then ok () else fail .panic

/-- [solana_program::program::set_return_data]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-program-2.3.0/src/program.rs', lines 106:0-106:35
    Rust (lines 106-114): `solana_cpi::set_return_data` (the `sol_set_return_data` syscall) on Solana, the
    syscall stub on the host. Realised: the bytes are recorded (`F1.recordReturn`; the last one is the
    instruction's return data; the runtime's 1024-byte limit is checked by the comparator). -/
@[rust_fun "solana_program::program::set_return_data"]
def solana_program.program.set_return_data : Slice Std.U8 → Result Unit :=
  fun s => if F1.recordReturn (F1.bytesOfSlice s) then ok () else fail .panic

/-- [solana_program_error::{impl core::clone::Clone for solana_program_error::ProgramError}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-program-error-2.2.2/src/lib.rs', lines 32:9-32:14
    Rust: `#[derive(Clone)]`, the same variant and payload. -/
@[rust_fun
  "solana_program_error::{core::clone::Clone<solana_program_error::ProgramError>}::clone"]
def solana_program_error.ProgramError.Insts.CoreCloneClone.clone
  :
  solana_program_error.ProgramError → Result
    solana_program_error.ProgramError := fun e => ok e

/-- [solana_program_error::{impl core::convert::From<solana_pubkey::PubkeyError> for solana_program_error::ProgramError}::from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-program-error-2.2.2/src/lib.rs', lines 367:4-367:39
    Rust (lines 366-374): the variant of the same name. -/
@[rust_fun
  "solana_program_error::{core::convert::From<solana_program_error::ProgramError, solana_pubkey::PubkeyError>}::from"]
def solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from
  : solana_pubkey.PubkeyError → Result solana_program_error.ProgramError :=
  fun e => match e with
    | .MaxSeedLengthExceeded => ok .MaxSeedLengthExceeded
    | .InvalidSeeds => ok .InvalidSeeds
    | .IllegalOwner => ok .IllegalOwner

/-- [solana_pubkey::{impl core::cmp::PartialEq<solana_pubkey::Pubkey> for solana_pubkey::Pubkey}::eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs', lines 164:40-164:49
    Rust: `#[derive(PartialEq)]` on `Pubkey([u8; 32])`: byte equality. -/
@[rust_fun
  "solana_pubkey::{core::cmp::PartialEq<solana_pubkey::Pubkey, solana_pubkey::Pubkey>}::eq"]
def solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Result Bool :=
  fun a b => ok (F1.Ext.lowBytes (F1.Ext.keyBytes a) == F1.Ext.lowBytes (F1.Ext.keyBytes b))

/-- [solana_pubkey::{solana_pubkey::Pubkey}::new_from_array]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs', lines 471:4-471:63
    Rust: `Self(pubkey_array)`. -/
@[rust_fun "solana_pubkey::{solana_pubkey::Pubkey}::new_from_array"]
def solana_pubkey.Pubkey.new_from_array
  : Array Std.U8 32#usize → Result solana_pubkey.Pubkey := fun a => ok { bytes := a }

/-- [solana_pubkey::{solana_pubkey::Pubkey}::create_with_seed]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs', lines 522:4-526:36
    Rust (lines 522-539, both targets): seed longer than 32 bytes: `MaxSeedLengthExceeded`; owner ending in
    "ProgramDerivedAddress": `IllegalOwner`; otherwise `hashv(&[base, seed, owner])` (SHA-256). -/
@[rust_fun "solana_pubkey::{solana_pubkey::Pubkey}::create_with_seed"]
def solana_pubkey.Pubkey.create_with_seed
  :
  solana_pubkey.Pubkey → Str → solana_pubkey.Pubkey → Result
    (core.result.Result solana_pubkey.Pubkey solana_pubkey.PubkeyError) :=
  fun base seed owner =>
    let sb := F1.bytesOfSlice seed
    let ob := F1.Ext.keyBytes owner
    if sb.size > 32 then ok (.Err .MaxSeedLengthExceeded)
    else if ob.size >= F1.Ext.pdaMarker.size &&
        F1.Ext.lowBytes (ob.extract (ob.size - F1.Ext.pdaMarker.size) ob.size) == F1.Ext.lowBytes F1.Ext.pdaMarker then
      ok (.Err .IllegalOwner)
    else
      ok (.Ok { bytes := F1.array32OfBytes (F1.Sha256.hash (F1.Ext.keyBytes base ++ sb ++ ob)) })

/-- [solana_pubkey::{solana_pubkey::Pubkey}::create_program_address]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs', lines 911:4-914:36
    Rust (lines 911-957): more than 16 seeds or a seed longer than 32 bytes: `MaxSeedLengthExceeded`; then the
    SHA-256 of the seeds, the program id and "ProgramDerivedAddress"; `InvalidSeeds` if those 32 bytes are a
    point of the ed25519 curve (`bytes_are_curve_point`, realised by `F1.Ed25519.isCurvePoint`). Host build
    realised; on Solana the `sol_create_program_address` syscall makes the same derivation and test. The
    verifier passes at most five seeds of at most 32 bytes. -/
@[rust_fun "solana_pubkey::{solana_pubkey::Pubkey}::create_program_address"]
def solana_pubkey.Pubkey.create_program_address
  :
  Slice (Slice Std.U8) → solana_pubkey.Pubkey → Result (core.result.Result
    solana_pubkey.Pubkey solana_pubkey.PubkeyError) :=
  fun seeds pid =>
    let ss := seeds.val.map F1.bytesOfSlice
    if ss.length > 16 then ok (.Err .MaxSeedLengthExceeded)
    else if ss.any (·.size > 32) then ok (.Err .MaxSeedLengthExceeded)
    else
      let h := F1.Sha256.hash (ss.foldl (· ++ ·) ByteArray.empty ++ F1.Ext.keyBytes pid ++ F1.Ext.pdaMarker)
      if F1.Ed25519.isCurvePoint h then ok (.Err .InvalidSeeds)
      else ok (.Ok { bytes := F1.array32OfBytes h })

/-- [solana_pubkey::{solana_pubkey::Pubkey}::to_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs', lines 960:4-960:43
    Rust: `self.0`. -/
@[rust_fun "solana_pubkey::{solana_pubkey::Pubkey}::to_bytes"]
def solana_pubkey.Pubkey.to_bytes
  : solana_pubkey.Pubkey → Result (Array Std.U8 32#usize) := fun k => ok k.bytes

/-- [solana_pubkey::{impl core::convert::AsRef<[u8]> for solana_pubkey::Pubkey}::as_ref]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs', lines 991:4-991:29
    Rust: `&self.0[..]`. -/
@[rust_fun
  "solana_pubkey::{core::convert::AsRef<solana_pubkey::Pubkey, [u8]>}::as_ref"]
def solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref
  : solana_pubkey.Pubkey → Result (Slice Std.U8) := fun k => ok (F1.sliceOfList k.bytes.val)

/-- [solana_sdk_ids::bpf_loader_upgradeable::id]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs', lines 1247:8-1247:43; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-sdk-ids-2.2.1/src/lib.rs', lines 16:4-16:77
    Rust: the constant `ID` of `declare_id!("BPFLoaderUpgradeab1e11111111111111111111111")`. -/
@[rust_fun "solana_sdk_ids::bpf_loader_upgradeable::id"]
def solana_sdk_ids.bpf_loader_upgradeable.id : Result solana_pubkey.Pubkey :=
  ok { bytes := F1.arrayOfList 32#usize (F1.Ext.bpfLoaderUpgradeable.map F1.u8) (F1.u8 0) }

/-- [solana_sha256_hasher::hashv]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-sha256-hasher-2.3.0/src/lib.rs', lines 32:0-32:36
    Rust (lines 32-50): SHA-256 of the concatenation of `vals`: the `sha2` crate on the host, the `sol_sha256`
    syscall on Solana. Realised by `F1.Sha256.hash`; with `F1_DIGESTS` set the parts and the digest are recorded
    (`F1.recordDigest`, the intermediate-value run). -/
@[rust_fun "solana_sha256_hasher::hashv"]
def solana_sha256_hasher.hashv
  : Slice (Slice Std.U8) → Result solana_hash.Hash :=
  fun parts =>
    let ps := (parts.val.map F1.bytesOfSlice).toArray
    let h := F1.Sha256.hash (ps.foldl (· ++ ·) ByteArray.empty)
    if F1.recordDigest ps h then ok { bytes := F1.array32OfBytes h } else fail .panic

/-- [solana_sysvar::clock::{impl solana_sysvar::Sysvar for solana_clock::Clock}::get]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-sysvar-2.3.0/src/lib.rs', lines 197:8-197:65; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-sysvar-2.3.0/src/clock.rs', lines 134:4-134:42
    Rust (lines 193-212): the `sol_get_clock_sysvar` syscall on Solana (the bank's clock), the syscall stub on
    the host (`UnsupportedSysvar` unless a stub is installed). Realised: the clock in `F1_CLOCK` when it is set
    (the recorded transaction's clock, as the host harness's stub returns it), `UnsupportedSysvar` otherwise. -/
@[rust_fun
  "solana_sysvar::clock::{solana_sysvar::Sysvar<solana_clock::Clock>}::get"]
def solana_clock.Clock.Insts.Solana_sysvarSysvar.get
  :
  Result (core.result.Result solana_clock.Clock
    solana_program_error.ProgramError) :=
  match F1.clock () with
  | some c =>
    ok (.Ok { slot := F1.u64 (c[0]!).toNat, epoch_start_timestamp := F1.i64 c[1]!, epoch := F1.u64 (c[2]!).toNat,
              leader_schedule_epoch := F1.u64 (c[3]!).toNat, unix_timestamp := F1.i64 c[4]! })
  | none => ok (.Err .UnsupportedSysvar)

/-- [aspis_r1_cost_probe_program::r1_pool_adapter::write_lamports]:
    Source: 'programs/r1-cost-probe/src/r1_pool_adapter.rs', lines 1102:0-1106:1
    Account write boundary (ASPIS-PIN-RULES section 5), executed by its byte contract: if the lamports
    handle is borrowed, `AccountBorrowFailed` and nothing changes; otherwise the account's lamports become
    `lamports` and nothing else changes. Realised: `F1.Ext.writeLamportsContract` and the write recorded
    (`F1.recordWrite`; the emitted signature returns no account). -/
def r1_pool_adapter.write_lamports
  :
  solana_account_info.AccountInfo → Std.U64 → Result (core.result.Result
    Unit solana_program_error.ProgramError) :=
  fun a v =>
    let (r, e) := F1.Ext.writeLamportsContract a v
    if F1.recordWrite e then ok r else fail .panic

/-- [aspis_r1_cost_probe_program::r1_pool_adapter::write_zero_data]:
    Source: 'programs/r1-cost-probe/src/r1_pool_adapter.rs', lines 1093:0-1097:1
    Account write boundary (ASPIS-PIN-RULES section 5), executed by its byte contract: if the data handle is
    borrowed, `AccountBorrowFailed` and nothing changes; otherwise every data byte becomes 0 and nothing else
    changes. Realised: `F1.Ext.writeZeroContract` and the write recorded (`F1.recordWrite`). -/
def r1_pool_adapter.write_zero_data
  :
  solana_account_info.AccountInfo → Result (core.result.Result Unit
    solana_program_error.ProgramError) :=
  fun a =>
    let (r, e) := F1.Ext.writeZeroContract a
    if F1.recordWrite e then ok r else fail .panic
