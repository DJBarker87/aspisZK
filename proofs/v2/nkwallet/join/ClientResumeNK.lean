import nkwallet.join.ClientPrefixNK
import ClientReady

noncomputable section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.proofs false
set_option pp.maxSteps 150

namespace AspisV2ClientPin8
open AspisV2Client
def f5w24_prover.resume
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs) :
  Result (core.result.Result (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 32#usize)) verifier.Error)
  := do
  let (a, a1, ctx_bytes, binding, a2, a3) := inputs
  let context ← aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 a a1
  let attempt ←
    aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
      context.mask_nonce a2 a3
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
    let _ ← (V2.ClientProof.Shared.NK.abstractHashNK ``AspisV2ClientPin8.f5w24_prover.resume
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.NKWallet.ResumeGen
namespace V2.ClientProof.Seeded.NK
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2Client AspisV2ClientPin8

theorem factorClientNK (H : MultiRho3.Hash) (s : CPublic) (t : CTrace)
     (seed : Block) (v : alloc.vec.Vec U8)
    (enc : s.encode_public_bytes = .ok (.Ok v)) :
    ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt (host H) (fast H) s t seed =
      Std.bind (fromClientNK H v seed) (ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume (host H) (fast H) s t v) := by
  have enc8 : AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes s = .ok (.Ok v) := by
    rw [V2.NKWallet.ClientParityNK.eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes]; exact enc
  unfold ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt
  rw [enc8, bind_ok]
  conv =>
    rhs
    simp only [fromClientNK, lift, bind_ok, Std.bind_assoc]
  delta ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    AspisV2ClientPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    lift, bind_ok, uncurry]
  rfl

#print axioms factorClientNK
end V2.ClientProof.Seeded.NK

namespace AspisV2ProverPin8
open AspisV2Prover
def f5w24_prover.resume
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints) (hash : H)
  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (Array Std.Usize
    4#usize)) verifier.Error)
  := do
  let (a, a1, ctx_bytes, binding, a2, a3) := inputs
  let context ← aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 a a1
  let attempt ←
    aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
      context.mask_nonce a2 a3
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
    let _ ← (V2.Coupling.NK.abstractHash ``AspisV2ProverPin8.f5w24_prover.resume
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.NKWallet.ResumeGen
namespace V2.ClientProof.Seeded.NK
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2Prover AspisV2ProverPin8

theorem factorProverNK (H : MultiRho3.Hash) (s : CPublic) (t : CTrace)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints) (seed : Block) (v : alloc.vec.Vec U8)
    (enc : (statement s).encode_public_bytes = .ok (.Ok v)) :
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt (host H) (fast H) (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () seed =
      Std.bind (fromProverNK H v seed) (OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume (host H) (fast H) (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v) := by
  have enc8 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes (statement s) = .ok (.Ok v) := by
    rw [V2.NKWallet.ProverParityNK.eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes]; exact enc
  unfold OpenHashPin8.AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt
  rw [enc8, bind_ok]
  conv =>
    rhs
    simp only [fromProverNK, lift, bind_ok, Std.bind_assoc]
  delta OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    lift, bind_ok, uncurry]
  rfl

#print axioms factorProverNK
end V2.ClientProof.Seeded.NK
