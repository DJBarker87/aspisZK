import nkwallet.join.ClientAttemptNK
import SecretPair7

noncomputable section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.proofs false
set_option pp.maxSteps 150

namespace AspisV2ClientPin8
open AspisV2Client
def f5w24_prover.withSecrets
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs)
  (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) :
  Result (core.result.Result (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 32#usize)) verifier.Error)
  := do
  let (a, a1, ctx_bytes, binding, a2, a3) := inputs
  let context ← aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 a a1
  let nonce_store ←
    aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default
  let (r2, _) ←
    aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      attempt () binding context nonce_store
  let r3 ←
    core.result.Result.map_err
      f5w24_prover.ProverSessionC1.start_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      r2 ()
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let (reserved, _) := val1
    let r4 ←
      aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
        f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 reserved () context
        126#u8 0#u32
    let r5 ←
      core.result.Result.map_err
        f5w24_prover.ProverSessionC1.start_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
        r4 ()
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let r6 ←
        aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
          f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 reserved ()
          context 127#u8 0#u32
      let r7 ←
        core.result.Result.map_err
          f5w24_prover.ProverSessionC1.start_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
          r6 ()
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let t ←
          aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone
            trace
        let noised ←
          aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24
            f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 t () val2
        let s16 ← lift (Array.to_slice ctx_bytes)
        let r8 ←
          f5w24_prover.derive_balanced_d
            f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () val3 s16
            aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let s17 ←
            lift (Array.to_slice
              (Array.make 22#usize [
                85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8,
                58#u8, 86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 72#u8, 58#u8,
                72#u8, 49#u8, 45#u8, 80#u8, 65#u8, 68#u8
                ]))
          let s18 ← lift (Array.to_slice ctx_bytes)
          let r9 ←
            f5w24_prover.derive_balanced_h_padding
              f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () s17 val3
              s18 aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
          let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf5 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            let s19 ←
              lift (Array.to_slice
                (Array.make 22#usize [
                  85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8,
                  58#u8, 86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 72#u8, 58#u8,
                  72#u8, 50#u8, 45#u8, 80#u8, 65#u8, 68#u8
                  ]))
            let s20 ← lift (Array.to_slice ctx_bytes)
            let r10 ←
              f5w24_prover.derive_balanced_h_padding
                f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () s19 val3
                s20 aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
            let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf6 with
            | core.ops.control_flow.ControlFlow.Continue val6 =>
              let a4 := Array.repeat 1024#usize aspis_core.field.M31.ZERO
              let v ←
                alloc.vec.from_elem (core.clone.CloneArray 1024#usize
                  aspis_core.field.M31.Insts.CoreCloneClone) a4 27#usize
              let s21 ← alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v
              let r11 ←
                BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from
                  27#usize s21
              let base_rows ←
                core.result.Result.unwrap (Box.Insts.CoreFmtDebug
                  alloc.alloc.Global (Slice.Insts.CoreFmtDebug
                  (Array.Insts.CoreFmtDebug 1024#usize
                  aspis_core.field.M31.Insts.CoreFmtDebug))) r11
              let a5 := Array.repeat 1024#usize aspis_core.field.M31.ZERO
              let v1 ←
                alloc.vec.from_elem (core.clone.CloneArray 1024#usize
                  aspis_core.field.M31.Insts.CoreCloneClone) a5 27#usize
              let s22 ←
                alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v1
              let r12 ←
                BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from
                  27#usize s22
              let base_coeffs ←
                core.result.Result.unwrap (Box.Insts.CoreFmtDebug
                  alloc.alloc.Global (Slice.Insts.CoreFmtDebug
                  (Array.Insts.CoreFmtDebug 1024#usize
                  aspis_core.field.M31.Insts.CoreFmtDebug))) r12
              let (base_rows1, base_coeffs1) ←
                f5w24_prover.ProverSessionC1.start_attempt_loop
                  { start := 0#usize, «end» := 27#usize } noised base_rows
                  base_coeffs
              let a6 ←
                transport.Variant.coefficients
                  aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                  transport.Variant.S2 val4
              let r13 ←
                aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
                  f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 reserved
                  () context 125#u8 0#u32
              let r14 ←
                core.result.Result.map_err
                  f5w24_prover.ProverSessionC1.start_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                  r13 ()
              let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r14
              match cf7 with
              | core.ops.control_flow.ControlFlow.Continue val7 =>
                let s23 ← lift (Array.to_slice ctx_bytes)
                let c1_salt_seed ←
                  f5w24_prover.derive_salt_seed
                    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () val7
                    s23 aspis_core.r0.merkle.C1_TAG
                let s24 ← lift (Array.to_slice ctx_bytes)
                let c2_salt_seed ←
                  f5w24_prover.derive_salt_seed
                    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () val7
                    s24 aspis_core.r0.merkle.C2_TAG
                let s25 ← lift (Array.to_slice ctx_bytes)
                let folded_salt_seed ←
                  f5w24_prover.derive_salt_seed
                    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () val7
                    s25 114#u8
                let c1_packed ←
                  f5w24_prover.serialize_c1_packed base_coeffs1 a6
                ok (core.result.Result.Ok
                  ({
                     «public»,
                     public_bytes := val,
                     c1_salt_seed,
                     c2_salt_seed,
                     folded_salt_seed,
                     noised,
                     base_rows := base_rows1,
                     base_coeffs := base_coeffs1,
                     d_rows := val4,
                     d_coeffs := a6,
                     h1_pad_rows := val5,
                     h2_pad_rows := val6
                   }, c1_packed, c1_salt_seed))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec Std.U8) ×
                  (Array Std.U8 32#usize)) (core.convert.FromSame
                  verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec Std.U8) ×
                (Array Std.U8 32#usize)) (core.convert.FromSame
                verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec Std.U8) ×
              (Array Std.U8 32#usize)) (core.convert.FromSame verifier.Error)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec Std.U8) × (Array
            Std.U8 32#usize)) (core.convert.FromSame verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec Std.U8) × (Array
          Std.U8 32#usize)) (core.convert.FromSame verifier.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec Std.U8) × (Array
        Std.U8 32#usize)) (core.convert.FromSame verifier.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec Std.U8) × (Array
      Std.U8 32#usize)) (core.convert.FromSame verifier.Error) residual
end AspisV2ClientPin8
namespace V2.NKWallet.ResumeGen
open Lean
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← (V2.ClientProof.Shared.NK.abstractHashNK ``AspisV2ClientPin8.f5w24_prover.withSecrets
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.NKWallet.ResumeGen
namespace V2.ClientProof.Seeded.NK
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2Client AspisV2ClientPin8

theorem resumeClientNK (H : MultiRho3.Hash) (s : CPublic) (t : CTrace)
     (v : alloc.vec.Vec U8) (x : V2.ClientProof.Seeded.Inputs) (a : V2.ClientProof.Seeded.CSecrets)
    (ok : clientSecretNK x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok a) :
    ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume (host H) (fast H) s t v x =
    ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecrets (host H) (fast H) s t v x a := by
  obtain ⟨d, m, c, b, f, l⟩ := x
  change clientSecretNK m f l = .ok a at ok
  unfold clientSecretNK at ok
  delta ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecrets
  simp only [AspisV2ClientPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1, bind_ok]
  have takeOk {A B : Type} {z : Result A} {a : A} (e : z = .ok a) (k : A → Result B) :
      Std.bind z k = k a := by rw [e, bind_ok]
  apply takeOk ok

end V2.ClientProof.Seeded.NK

namespace AspisV2ProverPin8
open AspisV2Prover
def f5w24_prover.withSecrets
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints) (hash : H)
  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs)
  (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (Array Std.Usize
    4#usize)) verifier.Error)
  := do
  let (a, a1, ctx_bytes, binding, a2, a3) := inputs
  let context ← aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 a a1
  let nonce_store ←
    aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default
  let (r2, _) ←
    aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      aspis_coredigestDigest32Inst
      aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      attempt hash binding context nonce_store
  let r3 ←
    core.result.Result.map_err
      (f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      aspis_coredigestDigest32Inst) r2 ()
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let (reserved, _) := val1
    let r4 ←
      aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
        aspis_coredigestDigest32Inst reserved hash context 126#u8 0#u32
    let r5 ←
      core.result.Result.map_err
        (f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
        aspis_coredigestDigest32Inst) r4 ()
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let r6 ←
        aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
          aspis_coredigestDigest32Inst reserved hash context 127#u8 0#u32
      let r7 ←
        core.result.Result.map_err
          (f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
          aspis_coredigestDigest32Inst) r6 ()
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let t ←
          aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone
            trace
        let noised ←
          aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24
            aspis_coredigestDigest32Inst t hash val2
        let s16 ← lift (Array.to_slice ctx_bytes)
        let r8 ←
          f5w24_prover.derive_balanced_d aspis_coredigestDigest32Inst hash
            val3 s16 aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let s17 ←
            lift (Array.to_slice
              (Array.make 22#usize [
                85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8,
                58#u8, 86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 72#u8, 58#u8,
                72#u8, 49#u8, 45#u8, 80#u8, 65#u8, 68#u8
                ]))
          let s18 ← lift (Array.to_slice ctx_bytes)
          let r9 ←
            f5w24_prover.derive_balanced_h_padding
              aspis_coredigestDigest32Inst hash s17 val3 s18
              aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
          let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf5 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            let s19 ←
              lift (Array.to_slice
                (Array.make 22#usize [
                  85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8,
                  58#u8, 86#u8, 50#u8, 58#u8, 70#u8, 53#u8, 72#u8, 58#u8,
                  72#u8, 50#u8, 45#u8, 80#u8, 65#u8, 68#u8
                  ]))
            let s20 ← lift (Array.to_slice ctx_bytes)
            let r10 ←
              f5w24_prover.derive_balanced_h_padding
                aspis_coredigestDigest32Inst hash s19 val3 s20
                aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
            let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf6 with
            | core.ops.control_flow.ControlFlow.Continue val6 =>
              let a4 := Array.repeat 1024#usize aspis_core.field.M31.ZERO
              let v ←
                alloc.vec.from_elem (core.clone.CloneArray 1024#usize
                  aspis_core.field.M31.Insts.CoreCloneClone) a4 27#usize
              let s21 ← alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v
              let r11 ←
                BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from
                  27#usize s21
              let base_rows ←
                core.result.Result.unwrap (Box.Insts.CoreFmtDebug
                  alloc.alloc.Global (Slice.Insts.CoreFmtDebug
                  (Array.Insts.CoreFmtDebug 1024#usize
                  aspis_core.field.M31.Insts.CoreFmtDebug))) r11
              let a5 := Array.repeat 1024#usize aspis_core.field.M31.ZERO
              let v1 ←
                alloc.vec.from_elem (core.clone.CloneArray 1024#usize
                  aspis_core.field.M31.Insts.CoreCloneClone) a5 27#usize
              let s22 ←
                alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v1
              let r12 ←
                BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from
                  27#usize s22
              let base_coeffs ←
                core.result.Result.unwrap (Box.Insts.CoreFmtDebug
                  alloc.alloc.Global (Slice.Insts.CoreFmtDebug
                  (Array.Insts.CoreFmtDebug 1024#usize
                  aspis_core.field.M31.Insts.CoreFmtDebug))) r12
              let (base_rows1, base_coeffs1) ←
                f5w24_prover.prove_f5w24_attempt_loop
                  { start := 0#usize, «end» := 27#usize } noised base_rows
                  base_coeffs
              let a6 ←
                transport.Variant.coefficients
                  aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                  transport.Variant.S2 val4
              let r13 ←
                aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
                  aspis_coredigestDigest32Inst reserved hash context 125#u8
                  0#u32
              let r14 ←
                core.result.Result.map_err
                  (f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                  aspis_coredigestDigest32Inst) r13 ()
              let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r14
              match cf7 with
              | core.ops.control_flow.ControlFlow.Continue val7 =>
                let s23 ← lift (Array.to_slice ctx_bytes)
                let c1_salt_seed ←
                  f5w24_prover.derive_salt_seed aspis_coredigestDigest32Inst
                    hash val7 s23 aspis_core.r0.merkle.C1_TAG
                let s24 ← lift (Array.to_slice ctx_bytes)
                let c2_salt_seed ←
                  f5w24_prover.derive_salt_seed aspis_coredigestDigest32Inst
                    hash val7 s24 aspis_core.r0.merkle.C2_TAG
                let s25 ← lift (Array.to_slice ctx_bytes)
                let folded_salt_seed ←
                  f5w24_prover.derive_salt_seed aspis_coredigestDigest32Inst
                    hash val7 s25 114#u8
                let r15 ←
                  f5w24_prover.commit_c1_f5 aspis_coredigestDigest32Inst hash
                    true shared1024 base_coeffs1 a6 c1_salt_seed
                let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r15
                match cf8 with
                | core.ops.control_flow.ControlFlow.Continue val8 =>
                  f5w24_prover.commit_helpers aspis_coredigestDigest32Inst
                    «public» hash true shared1024 shared256 c1_salt_seed
                    c2_salt_seed folded_salt_seed val8 base_coeffs1 a6 val
                    noised base_rows1 val4 val5 val6
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
                    (core.convert.FromSame verifier.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
                  (core.convert.FromSame verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
                (core.convert.FromSame verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
              (core.convert.FromSame verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
            (core.convert.FromSame verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
          (core.convert.FromSame verifier.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
        (core.convert.FromSame verifier.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
      (core.convert.FromSame verifier.Error) residual
end AspisV2ProverPin8
namespace V2.NKWallet.ResumeGen
open Lean
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← (V2.Coupling.NK.abstractHash ``AspisV2ProverPin8.f5w24_prover.withSecrets
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.NKWallet.ResumeGen
namespace V2.ClientProof.Seeded.NK
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2Prover AspisV2ProverPin8

theorem resumeProverNK (H : MultiRho3.Hash) (s : CPublic) (t : CTrace)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints) (v : alloc.vec.Vec U8) (x : V2.ClientProof.Seeded.Inputs) (a : V2.ClientProof.Seeded.PSecrets)
    (ok : proverSecretNK x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok a) :
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume (host H) (fast H) (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x =
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.withSecrets (host H) (fast H) (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x a := by
  obtain ⟨d, m, c, b, f, l⟩ := x
  change proverSecretNK m f l = .ok a at ok
  unfold proverSecretNK at ok
  delta OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume OpenHashPin8.AspisV2ProverPin8.f5w24_prover.withSecrets
  simp only [AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1, bind_ok]
  have takeOk {A B : Type} {z : Result A} {a : A} (e : z = .ok a) (k : A → Result B) :
      Std.bind z k = k a := by rw [e, bind_ok]
  apply takeOk ok

end V2.ClientProof.Seeded.NK
namespace V2.ClientProof.Seeded.NK
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2Client f5w24_prover
open V2.ClientProof.Seeded (Inputs nonzero jointStop exactSecrets constructedPair7
  CSecrets PSecrets)
variable (H : MultiRho3.Hash) (w : WorkerScratch24)
variable (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

def reservedSuffix7NK (seed : Interval.Seed) :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClientNK H v seed = .ok x →
    nonzero x → ∀ c p, exactSecrets x c p →
    clientSecretNK x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok c →
    proverSecretNK x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok p →
    remainingNK H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecrets (host H) (fast H) s t v x c) =
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.withSecrets (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x p

theorem resumeBoth7NK (seed : Interval.Seed)
    (rest : reservedSuffix7NK H w s t lo hi seed) : continuingNK H w s t lo hi seed := by
  intro v hv x hx ok noStop
  obtain ⟨c, p, hc, hp, exact⟩ := constructedPair7 x ok noStop
  rw [← eq_clientSecretNK] at hc
  rw [← eq_proverSecretNK] at hp
  rw [resumeClientNK H s t v x c hc, resumeProverNK H s t lo hi v x p hp]
  exact rest v hv x hx ok c p exact hc hp

#print axioms resumeBoth7NK
end V2.ClientProof.Seeded.NK
