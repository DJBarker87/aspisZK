import nkrefine.VerifierLeafNK
import funds11.Poseidon24Ref
import funds11.RuntimeLinks
import pin10pool.As2lFrame
import SettlementExpiry6

/-!
# V2-PIN-10 RC Cross-Crate Verifier–Pool Bridge Check (`Pin10RcBridgeCheck`)

Focused single-file check combining the new FOLDPIN verifier translation (`AspisV2Pin8`,
`d87e2bd6` / `cc494884`) with the new V2-PIN-10 Pool translation (`AspisV2Pool`, `6c308b5a` /
`9fed2740`, `solmath-fields` `edaf8ef` + `AS2L` deposit limits):

1. `cross_crate_binding_24_pin10rc_eq`: proves `AspisV2Pin8.r1_pool_adapter_w24.binding_24`
   equals `AspisV2Pool.pair_forest_w24.binding_24` directly across the two candidate translations.
2. Re-checks `V2.Funds11.Poseidon24Ref.permute24_pool_spec`,
   `V2.Pin10Pool.As2lFrame.as2l_preserves_protected_accounts`, and
   `V2.Funds11.processAtPhysicalW24_preserves_invariant` in the same environment.
-/

namespace V2.Pin10Rc.BridgeCheck
open Aeneas Aeneas.Std

theorem cross_crate_binding_24_pin10rc_eq
    (profile release pool domain : Array U8 32#usize)
    (lane : U8) (seq live : U64) (pay : Array U8 316#usize) :
    AspisV2Pin8.r1_pool_adapter_w24.binding_24 profile release pool domain lane seq live pay =
      AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain lane seq live
        (Array.to_slice pay) := by
  unfold AspisV2Pin8.r1_pool_adapter_w24.binding_24
    AspisV2Pin8.r1_pool_adapter_w24.sol_hash
    AspisV2Pool.pair_forest_w24.binding_24
  simp only [lift, bind_ok]

#print axioms cross_crate_binding_24_pin10rc_eq
#print axioms V2.Funds11.Poseidon24Ref.permute24_pool_spec
#print axioms V2.Pin10Pool.As2lFrame.as2l_preserves_protected_accounts
#print axioms V2.Funds11.processAtPhysicalW24_preserves_invariant

end V2.Pin10Rc.BridgeCheck
