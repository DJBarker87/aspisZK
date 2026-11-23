import AspisX2.Funs

/-! CoreArraySliceOps / core::array::each_ref, Pool declaration. DRAFT contract projection, NOT adopted as a Lean contract file; hypothesis only, never an axiom.

Trust-map text: ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv lists `core::array::{[T; N]}::each_ref` (used by `plan_pair_forest_checkpoint_accounts_v1`, pair_forest.rs:885)
under the row CoreArraySliceOps with the member note "members incl. new: array each_ref".
Plain words: "Taking a reference to every element of an array returns, without failing, the references to those elements in the same order."
In the emission shared references are the values themselves, so the contract is that the call returns its argument. Rust source (rustc library/core/src/array/mod.rs:705): `pub fn each_ref(&self) -> [&T; N]`. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreArraySliceOps.arrayEachRef59 : Prop :=
  ∀ {T : Type} {N : Usize} (a : Array T N), core.array.Array.each_ref a = .ok a

end AspisX2
