import nkwallet.join.SessionsNK
import nkwallet.join.ProverParityNK
import nkwallet.join.ClientParityNK
import ClientPrefix

noncomputable section
namespace V2.ClientProof.Seeded.NK
open Aeneas Aeneas.Std Coupling Sound.RO Sound.RO.Exchange ProverRefine2
open V2.ClientProof.Seeded (Inputs)
open V2.NKWallet.ProverParityNK V2.NKWallet.ClientParityNK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (H : MultiRho3.Hash)
open AspisV2ClientPin8 in
def fromClientNK (val : alloc.vec.Vec U8) (seed : Block) : Result Inputs := do
    let digest := ClientHashNK.AspisV2ClientPin8.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 (host H) (fast H)
    let s := alloc.vec.Vec.deref val
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let a ← digest.digest () s1
    let s2 ← lift (Array.to_slice seed)
    let s3 := alloc.vec.Vec.deref val
    let s4 ←
      lift (Array.to_slice
        (Array.make 36#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 102#u8,
          105#u8, 120#u8, 116#u8, 117#u8, 114#u8, 101#u8, 45#u8, 109#u8, 97#u8,
          115#u8, 107#u8, 45#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8
          ]))
    let a1 ←
      f5w24_prover.ProverSessionC1.start_attempt.fixture_secret
        digest () s2 s3 s4
    let context ←
      aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1
        a a1
    let ctx_bytes ←
      aspis_core.state_only_hiding.StateOnlyHidingContext.encode context
    let s5 ←
      lift (Array.to_slice
        (Array.make 33#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 80#u8, 82#u8,
          73#u8, 86#u8, 65#u8, 84#u8, 69#u8, 45#u8, 65#u8, 84#u8, 84#u8, 69#u8,
          77#u8, 80#u8, 84#u8
          ]))
    let s6 := alloc.vec.Vec.deref val
    let i ← transport.Variant.tag AspisV2Client.transport.Variant.S2
    let s7 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let s8 ← lift (Array.to_slice ctx_bytes)
    let s9 ← lift (Array.to_slice (Array.make 4#usize [ s5, s6, s7, s8 ]))
    let binding ←
      digest.digest () s9
    let s10 ← lift (Array.to_slice seed)
    let s11 := alloc.vec.Vec.deref val
    let s12 ←
      lift (Array.to_slice
        (Array.make 39#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 102#u8,
          105#u8, 120#u8, 116#u8, 117#u8, 114#u8, 101#u8, 45#u8, 102#u8,
          105#u8, 101#u8, 108#u8, 100#u8, 45#u8, 101#u8, 110#u8, 116#u8,
          114#u8, 111#u8, 112#u8, 121#u8
          ]))
    let a2 ←
      f5w24_prover.ProverSessionC1.start_attempt.fixture_secret
        digest () s10 s11 s12
    let s13 ← lift (Array.to_slice seed)
    let s14 := alloc.vec.Vec.deref val
    let s15 ←
      lift (Array.to_slice
        (Array.make 35#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 102#u8,
          105#u8, 120#u8, 116#u8, 117#u8, 114#u8, 101#u8, 45#u8, 108#u8,
          101#u8, 97#u8, 102#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
          ]))
    let a3 ←
      f5w24_prover.ProverSessionC1.start_attempt.fixture_secret
        digest () s13 s14 s15
    Result.ok (a, a1, ctx_bytes, binding, a2, a3)

open AspisV2ProverPin8 in
def fromProverNK (val : alloc.vec.Vec U8) (seed : Block) : Result Inputs := do
    let aspis_coredigestDigest32Inst := pureDigest32 (block ∘ H)
    let hash := ()
    let s := alloc.vec.Vec.deref val
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let a ← aspis_coredigestDigest32Inst.digest hash s1
    let s2 ← lift (Array.to_slice seed)
    let s3 := alloc.vec.Vec.deref val
    let s4 ←
      lift (Array.to_slice
        (Array.make 36#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 102#u8,
          105#u8, 120#u8, 116#u8, 117#u8, 114#u8, 101#u8, 45#u8, 109#u8, 97#u8,
          115#u8, 107#u8, 45#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8
          ]))
    let a1 ←
      f5w24_prover.prove_f5w24_attempt.fixture_secret
        aspis_coredigestDigest32Inst hash s2 s3 s4
    let context ←
      aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1
        a a1
    let ctx_bytes ←
      aspis_core.state_only_hiding.StateOnlyHidingContext.encode context
    let s5 ←
      lift (Array.to_slice
        (Array.make 33#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 80#u8, 82#u8,
          73#u8, 86#u8, 65#u8, 84#u8, 69#u8, 45#u8, 65#u8, 84#u8, 84#u8, 69#u8,
          77#u8, 80#u8, 84#u8
          ]))
    let s6 := alloc.vec.Vec.deref val
    let i ← transport.Variant.tag AspisV2Prover.transport.Variant.S2
    let s7 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let s8 ← lift (Array.to_slice ctx_bytes)
    let s9 ← lift (Array.to_slice (Array.make 4#usize [ s5, s6, s7, s8 ]))
    let binding ← aspis_coredigestDigest32Inst.digest hash s9
    let s10 ← lift (Array.to_slice seed)
    let s11 := alloc.vec.Vec.deref val
    let s12 ←
      lift (Array.to_slice
        (Array.make 39#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 102#u8,
          105#u8, 120#u8, 116#u8, 117#u8, 114#u8, 101#u8, 45#u8, 102#u8,
          105#u8, 101#u8, 108#u8, 100#u8, 45#u8, 101#u8, 110#u8, 116#u8,
          114#u8, 111#u8, 112#u8, 121#u8
          ]))
    let a2 ←
      f5w24_prover.prove_f5w24_attempt.fixture_secret
        aspis_coredigestDigest32Inst hash s10 s11 s12
    let s13 ← lift (Array.to_slice seed)
    let s14 := alloc.vec.Vec.deref val
    let s15 ←
      lift (Array.to_slice
        (Array.make 35#usize [
          85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 86#u8,
          50#u8, 58#u8, 70#u8, 53#u8, 87#u8, 50#u8, 52#u8, 58#u8, 102#u8,
          105#u8, 120#u8, 116#u8, 117#u8, 114#u8, 101#u8, 45#u8, 108#u8,
          101#u8, 97#u8, 102#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
          ]))
    let a3 ←
      f5w24_prover.prove_f5w24_attempt.fixture_secret
        aspis_coredigestDigest32Inst hash s13 s14 s15
    Result.ok (a, a1, ctx_bytes, binding, a2, a3)

theorem samePrefixNK (val : alloc.vec.Vec U8) (seed : Block) :
    fromClientNK H val seed = fromProverNK H val seed := by
  simp only [fromClientNK, fromProverNK, lift, bind_ok,
    AspisV2ClientPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1]
  with_unfolding_all rfl

#print axioms samePrefixNK
end V2.ClientProof.Seeded.NK
