import AspisV2Client.Funs
import AspisV2Prover.Funs

/-! # Unified `AspisV2Client` / `AspisV2Prover` Externals Verification (V2-PIN-5R5)

Under `docs/v2-128/pin5/joint_externals_pin5.py --mode client`, the client
translation `AspisV2Client/Funs.lean` (`dd53cea7`) and `AspisV2Client/Types.lean`
(`c599b506`) remain byte-identical to `docs/v2-128/xclient/raw/AspisV2Client/`,
while all 5 shared opaque external types and all 39 shared external functions
(including all 6 `zeroize-1.8.1` declarations, `core::sync::atomic::compiler_fence`,
`BTreeSet.insert`, `BTreeSet.default`, `aspis_prover::host_hashv`,
`speed_kernels::sha256_fast::sha256`, `getrandom::fill`, and
`aspis_prover::state_only_hiding::volatile_store`) are defined from the single
`_root_.*` declarations in `AspisV2.FunsExternal` and `AspisV2Prover.FunsExternal`.

This closes the duplicated `zeroize.Zeroizing.new` obstruction documented in
`docs/v2-128/clientproof5/ExternalResults.lean` and `docs/v2-128/CLIENTPROOF5.md`
by construction: `wrapC b = wrapP b` holds definitionally (`rfl`), with zero
duplicated `AspisV2Client.*` axioms.
-/

noncomputable section
set_option autoImplicit false

namespace V2.Pin5.JointClient
open Aeneas Aeneas.Std

abbrev Seed := Array U8 32#usize

/-- Client-side `Zeroizing::new` call on 32-byte secret seeds (matching
`V2.ClientProof.Seeded.wrapC` in `clientproof5/ExternalResults.lean`). -/
def wrapC (b : Seed) :=
  AspisV2Client.zeroize.Zeroizing.new (AspisV2Client.Array.Insts.ZeroizeZeroize 32#usize
    (AspisV2Client.zeroize.Zeroize.Blanket AspisV2Client.U8.Insts.ZeroizeDefaultIsZeroes)) b

/-- Prover-side `Zeroizing::new` call on 32-byte secret seeds (matching
`V2.ClientProof.Seeded.wrapP` in `clientproof5/ExternalResults.lean`). -/
def wrapP (b : Seed) :=
  _root_.zeroize.Zeroizing.new (AspisV2Prover.Array.Insts.ZeroizeZeroize 32#usize
    (AspisV2Prover.zeroize.Zeroize.Blanket AspisV2Prover.U8.Insts.ZeroizeDefaultIsZeroes)) b

/-- `wrapC` and `wrapP` are definitionally equal by construction (`rfl`). -/
theorem wrapC_eq_wrapP (b : Seed) : wrapC b = wrapP b := rfl

/-- The mismatched-exit premise `(c : wrapC b = .div) (p : wrapP b = .fail .assertionFailure)`
used in `clientproof5/ExternalResults.lean` (`mismatch`) and `SecretExit.lean`
(`separateResults`) is vacuous (`False`) under the unified externals. -/
theorem wrapC_cannot_diverge_while_wrapP_fails (b : Seed)
    (c : wrapC b = .div) (p : wrapP b = .fail .assertionFailure) : False := by
  rw [wrapC_eq_wrapP] at c
  rw [c] at p
  change Result.div = Result.fail _ at p
  simp [Result.fail] at p

/-- Any exit (`.div` or `.fail e`) of `wrapC` is definitionally identical to `wrapP`. -/
theorem wrapC_eq_iff_wrapP_eq (b : Seed) (r : Result (_root_.zeroize.Zeroizing Seed)) :
    wrapC b = r ↔ wrapP b = r := by
  rw [wrapC_eq_wrapP]

/-- Client and prover `Zeroize` blanket instances on `U8` have definitionally equal methods. -/
theorem client_zeroize_blanket_eq :
    (AspisV2Client.zeroize.Zeroize.Blanket AspisV2Client.U8.Insts.ZeroizeDefaultIsZeroes).zeroize =
    (AspisV2Prover.zeroize.Zeroize.Blanket AspisV2Prover.U8.Insts.ZeroizeDefaultIsZeroes).zeroize :=
  rfl

/-- Client and prover `host_hashv` are definitionally equal. -/
theorem client_host_hashv_eq :
    AspisV2Client.aspis_prover.host_hashv = _root_.aspis_prover.host_hashv := rfl

/-- Client and prover `sha256_fast::sha256` are definitionally equal. -/
theorem client_sha256_eq :
    AspisV2Client.speed_kernels.sha256_fast.sha256 = _root_.speed_kernels.sha256_fast.sha256 := rfl

/-- Client and prover `getrandom::fill` are definitionally equal. -/
theorem client_getrandom_eq :
    AspisV2Client.getrandom.fill = _root_.getrandom.fill := rfl

/-- Client and prover `volatile_store` are definitionally equal. -/
theorem client_volatile_store_eq {T : Type} :
    @AspisV2Client.aspis_prover.state_only_hiding.volatile_store T =
    @_root_.aspis_prover.state_only_hiding.volatile_store T := rfl

/-- Client and prover `BTreeSet::default` are definitionally equal. -/
theorem client_btreeset_default_eq {T : Type} :
    @AspisV2Client.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default T =
    @_root_.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default T := rfl

/-- Client and prover `BTreeSet::insert` agree definitionally under the global allocator. -/
theorem client_btreeset_insert_eq {T : Type} (ord : core.cmp.Ord T)
    (s : _root_.alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) (x : T) :
    AspisV2Client.alloc.collections.btree.set.BTreeSet.insert
      AspisV2Client.alloc.alloc.Global.Insts.CoreAllocAllocatorClone ord s x =
    _root_.alloc.collections.btree.set.BTreeSet.insert
      AspisV2Prover.alloc.alloc.Global.Insts.CoreAllocAllocatorClone ord s x := rfl

#print axioms wrapC_eq_wrapP
#print axioms wrapC_cannot_diverge_while_wrapP_fails
#print axioms wrapC_eq_iff_wrapP_eq
#print axioms client_zeroize_blanket_eq
#print axioms client_host_hashv_eq
#print axioms client_sha256_eq
#print axioms client_getrandom_eq
#print axioms client_volatile_store_eq
#print axioms client_btreeset_default_eq
#print axioms client_btreeset_insert_eq

end V2.Pin5.JointClient
