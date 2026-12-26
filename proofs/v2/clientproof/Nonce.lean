import Encoding
namespace V2.ClientProof.Nonce
open Aeneas Aeneas.Std AspisV2Client f5w24_prover wallet_driver
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Block := Array U8 32#usize
abbrev blank : Block := Array.repeat 32#usize 0#u8
variable {C : Type} (pack : client_nonce.Pack C) (s : CPublic) (tr : CTrace)
  (variant : transport.Variant) (c : C)

theorem filled (master : Block) (callbacks : Callbacks)
    (fill : AspisV2Client.getrandom.fill blank.to_slice = .ok (.Ok (),master.to_slice))
    (box : pack.pack c = .ok callbacks) :
    client_nonce.prove_f5w24_with_nonce_store pack s tr variant c =
      run_callbacks s tr variant master callbacks := by
  have exactBytes : blank.from_slice master.to_slice = master := by
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_slice_val _ _ (by simp [Array.to_slice,master.property])]
    simp [Array.to_slice]
  unfold blank at fill exactBytes
  simp only [client_nonce.prove_f5w24_with_nonce_store,lift,bind_ok,uncurry,Array.to_slice_mut,
    fill,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,box,exactBytes]

theorem failed (e : AspisV2Client.getrandom.error.Error) (bytes : Slice U8)
    (fill : AspisV2Client.getrandom.fill blank.to_slice = .ok (.Err e,bytes)) :
    client_nonce.prove_f5w24_with_nonce_store pack s tr variant c =
      .ok (.Err verifier.Error.Entropy) := by
  unfold blank at fill
  simp only [client_nonce.prove_f5w24_with_nonce_store,lift,bind_ok,uncurry,Array.to_slice_mut,
    fill,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_ok,
    client_nonce.prove_f5w24_with_nonce_store.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem installed (master digest : Block) (callbacks : Callbacks)
    (bytes : alloc.vec.Vec U8) (guard : Reset)
    (enc : (statement s).encode_public_bytes = .ok (.Ok bytes))
    (hash : AspisV2Client.aspis_prover.host_hashv (Array.make 1#usize [bytes.deref]).to_slice = .ok digest)
    (request : install digest callbacks = .ok (.Ok guard))
    (clear : release guard = .ok ()) :
    run_callbacks s tr variant master callbacks =
      wallet_driver.prove_f5w24_with_master_seed s tr variant master := by
  rw [encode] at enc
  simp only [run_callbacks,enc,lift,bind_ok,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,Host.Insts.Aspis_coreDigestDigest32.digest,
    hash,request,clear,Std.bind_pure]

#print axioms filled
#print axioms failed
#print axioms installed
end V2.ClientProof.Nonce
