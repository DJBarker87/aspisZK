-- Hand-wired external functions for AspisV2Wrap (mirroring V1 WrapD/FunsExternal.lean).
-- Every declaration lives in `namespace AspisV2Wrap` so it never collides with root-namespace
-- symbols in `AspisV2` or `AspisV2Prover`. Shared functions forward directly to pinned V2-PIN-5
-- `AspisV2` (323ccaad) and `AspisV2Prover` (6dd16b61); only Poseidon2-24 functions absent from
-- those two emissions and `hash_to_digest24` (sha2 0.11.0 GAT) remain explicit axioms.
module
public import Aeneas
public import AspisV2Wrap.Types
public import AspisV2.Funs
public import AspisV2Prover.Funs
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

namespace AspisV2Wrap

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::ne] — forwarded to AspisV2. -/
def Slice.Insts.CoreCmpPartialEqArray.ne
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  _root_.Slice.Insts.CoreCmpPartialEqArray.ne cmpPartialEqInst s a

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::eq] — forwarded to AspisV2. -/
def Slice.Insts.CoreCmpPartialEqArray.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  _root_.Slice.Insts.CoreCmpPartialEqArray.eq cmpPartialEqInst s a

/-- [aspis_statement::poseidon24::POSEIDON24_DIGEST_BYTES] — forwarded to pinned AspisV2Prover. -/
def aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES : Result Std.Usize :=
  ok _root_.AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES

/-- [aspis_statement::poseidon24::encode_digest24_canonical] — forwarded to pinned AspisV2Prover. -/
def aspis_statement.poseidon24.encode_digest24_canonical
  (d : Array aspis_core.field.M31 10#usize) : Result (Array Std.U8 40#usize) :=
  _root_.AspisV2Prover.aspis_statement.poseidon24.encode_digest24_canonical d

/-- [aspis_statement::poseidon24::digest24_canonical] — forwarded to pinned AspisV2Prover. -/
def aspis_statement.poseidon24.digest24_canonical
  (d : Array aspis_core.field.M31 10#usize) : Result Bool :=
  _root_.AspisV2Prover.aspis_statement.poseidon24.digest24_canonical d

/-- [aspis_statement::poseidon24::decode_digest24_canonical] — forwarded to pinned AspisV2. -/
def aspis_statement.poseidon24.decode_digest24_canonical
  (bytes : Array Std.U8 40#usize) :
  Result (core.result.Result (Array aspis_core.field.M31 10#usize) Unit) :=
  _root_.AspisV2.aspis_statement.poseidon24.decode_digest24_canonical bytes

/-- [aspis_statement::poseidon24::pair_leaf_compress_24] — explicit boundary (permute_24 opaque). -/
@[rust_fun "aspis_statement::poseidon24::pair_leaf_compress_24"]
axiom aspis_statement.poseidon24.pair_leaf_compress_24
  :
  Array aspis_core.field.M31 10#usize → Array aspis_core.field.M31 10#usize
    → Bool → Result (Array aspis_core.field.M31 10#usize)

/-- [aspis_statement::poseidon24::derive_owner_key_24] — explicit boundary (permute_24 opaque). -/
@[rust_fun "aspis_statement::poseidon24::derive_owner_key_24"]
axiom aspis_statement.poseidon24.derive_owner_key_24
  :
  Array aspis_core.field.M31 10#usize → Result (Array aspis_core.field.M31
    10#usize)

/-- [aspis_statement::poseidon24::derive_nullifier_24] — explicit boundary (permute_24 opaque). -/
@[rust_fun "aspis_statement::poseidon24::derive_nullifier_24"]
axiom aspis_statement.poseidon24.derive_nullifier_24
  :
  Array aspis_core.field.M31 10#usize → Array aspis_core.field.M31 10#usize
    → Result (Array aspis_core.field.M31 10#usize)

/-- [aspis_statement::poseidon24::derive_output_salts_24] — explicit boundary (permute_24 opaque). -/
@[rust_fun "aspis_statement::poseidon24::derive_output_salts_24"]
axiom aspis_statement.poseidon24.derive_output_salts_24
  :
  Array aspis_core.field.M31 10#usize → Array aspis_core.field.M31 10#usize
    → Result ((Array aspis_core.field.M31 10#usize) × (Array
    aspis_core.field.M31 10#usize))

/-- [aspis_statement::poseidon24::is_valid_deposit_position_24] — explicit boundary. -/
@[rust_fun "aspis_statement::poseidon24::is_valid_deposit_position_24"]
axiom aspis_statement.poseidon24.is_valid_deposit_position_24
  : Std.U8 → Std.U64 → Result Bool

/-- [aspis_statement::poseidon24::derive_deposit_salt_24] — explicit boundary (permute_24 opaque). -/
@[rust_fun "aspis_statement::poseidon24::derive_deposit_salt_24"]
axiom aspis_statement.poseidon24.derive_deposit_salt_24
  : Std.U8 → Std.U64 → Result (Array aspis_core.field.M31 10#usize)

/-- [aspis_statement::poseidon24::note_commitment_24] — explicit boundary (permute_24 opaque). -/
@[rust_fun "aspis_statement::poseidon24::note_commitment_24"]
axiom aspis_statement.poseidon24.note_commitment_24
  :
  Array aspis_core.field.M31 10#usize → Std.U32 → aspis_core.field.M31 →
    Array aspis_core.field.M31 10#usize → Result (Array aspis_core.field.M31
    10#usize)

/-- [getrandom#2::fill] — forwarded to pinned AspisV2Prover getrandom::fill. -/
noncomputable def getrandom_2.fill (dest : Slice Std.U8) :
  Result ((core.result.Result Unit getrandom_2.error.Error) × (Slice Std.U8)) :=
  _root_.getrandom.fill dest

/-- [zeroize::{impl zeroize::Zeroize for Z}::zeroize] — forwarded to pinned AspisV2Prover. -/
noncomputable def zeroize.Zeroize.Blanket.zeroize
  {Z : Type _} (DefaultIsZeroesInst : zeroize.DefaultIsZeroes Z) (x : Z) : Result Z :=
  _root_.zeroize.Zeroize.Blanket.zeroize
    { coremarkerCopyInst := DefaultIsZeroesInst.coremarkerCopyInst
      coredefaultDefaultInst := DefaultIsZeroesInst.coredefaultDefaultInst } x

/-- [zeroize::{impl zeroize::Zeroize for [Z; N]}::zeroize] — forwarded to pinned AspisV2Prover. -/
noncomputable def Array.Insts.ZeroizeZeroize.zeroize
  {Z : Type _} {N : Std.Usize} (ZeroizeInst : zeroize.Zeroize Z) (x : Array Z N) :
  Result (Array Z N) :=
  _root_.Array.Insts.ZeroizeZeroize.zeroize
    { zeroize := ZeroizeInst.zeroize } x

/-- [v2_browser_wallet::note_format_v2::hash_to_digest24] — explicit boundary (sha2 0.11.0 GAT). -/
axiom note_format_v2.hash_to_digest24
  :
  Slice Std.U8 → Slice (Slice Std.U8) → Result (Array aspis_core.field.M31
    10#usize)

end AspisV2Wrap
