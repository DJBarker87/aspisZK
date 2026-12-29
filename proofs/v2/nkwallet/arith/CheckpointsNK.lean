import AspisV2ProverPin8.Funs
import Checkpoints6
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace AspisV2ProverPin8
open AspisV2Prover
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic AspisV2Prover.aspis_core.field.decic

def beforeHelpersNK
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (trace : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints) (hash : H)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result HelpersIn verifier.Error)
  := do
  let r ←
    aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes
      «public»
  let r1 ←
    core.result.Result.map_err
      (f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
      aspis_coredigestDigest32Inst) r ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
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
    let i ← transport.Variant.tag transport.Variant.S2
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
                    ok (core.result.Result.Ok ⟨val8, base_coeffs1, a6, val, noised, base_rows1, val4, val5, val6, c1_salt_seed, c2_salt_seed, folded_salt_seed⟩)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      HelpersIn
                      (core.convert.FromSame verifier.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    HelpersIn
                    (core.convert.FromSame verifier.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  HelpersIn
                  (core.convert.FromSame verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                HelpersIn
                (core.convert.FromSame verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              HelpersIn
              (core.convert.FromSame verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            HelpersIn
            (core.convert.FromSame verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          HelpersIn
          (core.convert.FromSame verifier.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        HelpersIn
        (core.convert.FromSame verifier.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      HelpersIn
      (core.convert.FromSame verifier.Error) residual

def beforeSumNK
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (hash : H) (fast_sha : Bool) (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints)
  (c1_salt_seed : Array Std.U8 32#usize) (c2_salt_seed : Array Std.U8 32#usize)
  (folded_salt_seed : Array Std.U8 32#usize)
  (c1_tree : f5w24_prover.PrunedArityTree)
  (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
  (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (public_bytes : alloc.vec.Vec Std.U8)
  (noised : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (base_rows : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
  (d_rows : Array aspis_core.field.quintic.Quintic 1024#usize)
  (h1_pad_rows : Array aspis_core.field.quintic.Quintic 1024#usize)
  (h2_pad_rows : Array aspis_core.field.quintic.Quintic 1024#usize) :
  Result (core.result.Result SumIn verifier.Error)
  := do
  let c1_root ← f5w24_prover.PrunedArityTree.root c1_tree
  let i ← f5w24_format.SEMANTIC_BYTES
  let sem_bytes := alloc.vec.Vec.with_capacity Std.U8 i
  let s ← lift (Array.to_slice c1_root)
  let sem_bytes1 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sem_bytes s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
  let i1 := alloc.vec.Vec.len public_bytes
  let i2 ← lift (UScalar.cast .U32 i1)
  let a ← lift (core.num.U32.to_le_bytes i2)
  let s2 ← lift (Array.to_slice a)
  let s3 := alloc.vec.Vec.deref public_bytes
  let s4 ← lift (Array.to_slice c1_root)
  let s5 ←
    lift (Array.to_slice
      (Array.make 6#usize [
        r1_wire.DOMAIN, f5w24_format.DOMAIN_TAG, s1, s2, s3, s4
        ]))
  let state ← aspis_coredigestDigest32Inst.digest hash s5
  let wide := Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO
  let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let (r, state1, sem_bytes2) ←
    f5w24_prover.commit_helpers.absorb_sample aspis_coredigestDigest32Inst hash
      0#u8 s6 state sem_bytes1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, index_mut_back) ← Array.index_mut_usize wide 13#usize
    let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let (r1, state2, sem_bytes3) ←
      f5w24_prover.commit_helpers.absorb_sample aspis_coredigestDigest32Inst
        hash 1#u8 s7 state1 sem_bytes2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let wide1 := index_mut_back val
      let (_, index_mut_back1) ← Array.index_mut_usize wide1 14#usize
      let s8 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let (r2, state3, sem_bytes4) ←
        f5w24_prover.commit_helpers.absorb_sample aspis_coredigestDigest32Inst
          hash 2#u8 s8 state2 sem_bytes3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let wide2 := index_mut_back1 val1
        let (_, index_mut_back2) ← Array.index_mut_usize wide2 15#usize
        let s9 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let (r3, state4, sem_bytes5) ←
          f5w24_prover.commit_helpers.absorb_sample
            aspis_coredigestDigest32Inst hash 3#u8 s9 state3 sem_bytes4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let wide3 := index_mut_back2 val2
          let (_, index_mut_back3) ← Array.index_mut_usize wide3 16#usize
          match «public».payment with
          | aspis_statement.pool_v1.f5w24_types.PaymentPublic24.PrivateTransfer
            _ =>
            let wide4 := index_mut_back3 val3
            let q ← Array.index_usize wide4 13#usize
            let q1 ← Array.index_usize wide4 14#usize
            let h1_active ←
              aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
                noised.state
                «public».transition.live_snapshot.next_pair_index
                aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer q
                q1
            let h1_rows ← f5w24_prover.add_padding h1_active h1_pad_rows
            core.mem.drop h1_pad_rows
            let q2 ← Array.index_usize wide4 15#usize
            let q3 ← Array.index_usize wide4 16#usize
            let h2_active ←
              aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
                noised.state
                «public».transition.live_snapshot.next_pair_index
                aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer q2
                q3
            let h2_rows ← f5w24_prover.add_padding h2_active h2_pad_rows
            core.mem.drop h2_pad_rows
            core.mem.drop noised
            let a1 ←
              transport.Variant.coefficients
                aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                transport.Variant.S2 h1_rows
            let a2 ←
              transport.Variant.coefficients
                aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                transport.Variant.S2 h2_rows
            let r4 ←
              f5w24_prover.commit_c2_f5 aspis_coredigestDigest32Inst hash
                fast_sha shared1024 a1 a2 c2_salt_seed
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let c2_root ← f5w24_prover.PrunedArityTree.root val4
              let s10 ← lift (Array.to_slice c2_root)
              let (r5, state5, sem_bytes6) ←
                f5w24_prover.commit_helpers.absorb_sample
                  aspis_coredigestDigest32Inst hash 4#u8 s10 state4 sem_bytes5
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let wide5 ← Array.update wide4 12#usize val5
                let (r6, state6, sem_bytes7, wide6) ←
                  f5w24_prover.commit_helpers.empty_rows
                    aspis_coredigestDigest32Inst hash state5 sem_bytes6 wide5
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let mask_sum ← f5w24_prover.cube_sum_f d_coeffs
                  let a3 ←
                    aspis_core.field.quintic.Quintic.to_le_bytes mask_sum
                  let s11 ← lift (Array.to_slice a3)
                  let (r7, state7, sem_bytes8) ←
                    f5w24_prover.commit_helpers.absorb_sample
                      aspis_coredigestDigest32Inst hash 16#u8 s11 state6
                      sem_bytes7
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let wide7 ← Array.update wide6 11#usize val6
                    ok (core.result.Result.Ok ⟨{ base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows }, d_coeffs, wide7⟩)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      SumIn
                      (core.convert.FromSame verifier.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    SumIn
                    (core.convert.FromSame verifier.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  SumIn
                  (core.convert.FromSame verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                SumIn
                (core.convert.FromSame verifier.Error) residual
          | aspis_statement.pool_v1.f5w24_types.PaymentPublic24.Withdrawal _ =>
            let wide4 := index_mut_back3 val3
            let q ← Array.index_usize wide4 13#usize
            let q1 ← Array.index_usize wide4 14#usize
            let h1_active ←
              aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
                noised.state
                «public».transition.live_snapshot.next_pair_index
                aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal q q1
            let h1_rows ← f5w24_prover.add_padding h1_active h1_pad_rows
            core.mem.drop h1_pad_rows
            let q2 ← Array.index_usize wide4 15#usize
            let q3 ← Array.index_usize wide4 16#usize
            let h2_active ←
              aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
                noised.state
                «public».transition.live_snapshot.next_pair_index
                aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal q2 q3
            let h2_rows ← f5w24_prover.add_padding h2_active h2_pad_rows
            core.mem.drop h2_pad_rows
            core.mem.drop noised
            let a1 ←
              transport.Variant.coefficients
                aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                transport.Variant.S2 h1_rows
            let a2 ←
              transport.Variant.coefficients
                aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                transport.Variant.S2 h2_rows
            let r4 ←
              f5w24_prover.commit_c2_f5 aspis_coredigestDigest32Inst hash
                fast_sha shared1024 a1 a2 c2_salt_seed
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let c2_root ← f5w24_prover.PrunedArityTree.root val4
              let s10 ← lift (Array.to_slice c2_root)
              let (r5, state5, sem_bytes6) ←
                f5w24_prover.commit_helpers.absorb_sample
                  aspis_coredigestDigest32Inst hash 4#u8 s10 state4 sem_bytes5
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let wide5 ← Array.update wide4 12#usize val5
                let (r6, state6, sem_bytes7, wide6) ←
                  f5w24_prover.commit_helpers.empty_rows
                    aspis_coredigestDigest32Inst hash state5 sem_bytes6 wide5
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let mask_sum ← f5w24_prover.cube_sum_f d_coeffs
                  let a3 ←
                    aspis_core.field.quintic.Quintic.to_le_bytes mask_sum
                  let s11 ← lift (Array.to_slice a3)
                  let (r7, state7, sem_bytes8) ←
                    f5w24_prover.commit_helpers.absorb_sample
                      aspis_coredigestDigest32Inst hash 16#u8 s11 state6
                      sem_bytes7
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let wide7 ← Array.update wide6 11#usize val6
                    ok (core.result.Result.Ok ⟨{ base := base_rows, h1 := h1_rows, h2 := h2_rows, d := d_rows }, d_coeffs, wide7⟩)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      SumIn
                      (core.convert.FromSame verifier.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    SumIn
                    (core.convert.FromSame verifier.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  SumIn
                  (core.convert.FromSame verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                SumIn
                (core.convert.FromSame verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            SumIn
            (core.convert.FromSame verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          SumIn
          (core.convert.FromSame verifier.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        SumIn
        (core.convert.FromSame verifier.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      SumIn
      (core.convert.FromSame verifier.Error) residual

def beforeOpeningNK
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (hash : H) (fast_sha : Bool) (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints)
  (c1_salt_seed : Array Std.U8 32#usize) (c2_salt_seed : Array Std.U8 32#usize)
  (folded_salt_seed : Array Std.U8 32#usize)
  (c1_tree : f5w24_prover.PrunedArityTree)
  (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
  (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (public_bytes : alloc.vec.Vec Std.U8)
  (noised : aspis_statement.pool_v1.f5w24_trace.Trace24)
  (base_rows : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
  (d_rows : Array aspis_core.field.quintic.Quintic 1024#usize)
  (h1_pad_rows : Array aspis_core.field.quintic.Quintic 1024#usize)
  (h2_pad_rows : Array aspis_core.field.quintic.Quintic 1024#usize) :
  Result (core.result.Result OpeningIn verifier.Error)
  := do
  let c1_root ← f5w24_prover.PrunedArityTree.root c1_tree
  let i ← f5w24_format.SEMANTIC_BYTES
  let sem_bytes := alloc.vec.Vec.with_capacity Std.U8 i
  let s ← lift (Array.to_slice c1_root)
  let sem_bytes1 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sem_bytes s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
  let i1 := alloc.vec.Vec.len public_bytes
  let i2 ← lift (UScalar.cast .U32 i1)
  let a ← lift (core.num.U32.to_le_bytes i2)
  let s2 ← lift (Array.to_slice a)
  let s3 := alloc.vec.Vec.deref public_bytes
  let s4 ← lift (Array.to_slice c1_root)
  let s5 ←
    lift (Array.to_slice
      (Array.make 6#usize [
        r1_wire.DOMAIN, f5w24_format.DOMAIN_TAG, s1, s2, s3, s4
        ]))
  let state ← aspis_coredigestDigest32Inst.digest hash s5
  let wide := Array.repeat 17#usize aspis_core.field.quintic.Quintic.ZERO
  let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let (r, state1, sem_bytes2) ←
    f5w24_prover.commit_helpers.absorb_sample aspis_coredigestDigest32Inst hash
      0#u8 s6 state sem_bytes1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, index_mut_back) ← Array.index_mut_usize wide 13#usize
    let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let (r1, state2, sem_bytes3) ←
      f5w24_prover.commit_helpers.absorb_sample aspis_coredigestDigest32Inst
        hash 1#u8 s7 state1 sem_bytes2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let wide1 := index_mut_back val
      let (_, index_mut_back1) ← Array.index_mut_usize wide1 14#usize
      let s8 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let (r2, state3, sem_bytes4) ←
        f5w24_prover.commit_helpers.absorb_sample aspis_coredigestDigest32Inst
          hash 2#u8 s8 state2 sem_bytes3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let wide2 := index_mut_back1 val1
        let (_, index_mut_back2) ← Array.index_mut_usize wide2 15#usize
        let s9 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let (r3, state4, sem_bytes5) ←
          f5w24_prover.commit_helpers.absorb_sample
            aspis_coredigestDigest32Inst hash 3#u8 s9 state3 sem_bytes4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let wide3 := index_mut_back2 val2
          let (_, index_mut_back3) ← Array.index_mut_usize wide3 16#usize
          match «public».payment with
          | aspis_statement.pool_v1.f5w24_types.PaymentPublic24.PrivateTransfer
            _ =>
            let wide4 := index_mut_back3 val3
            let q ← Array.index_usize wide4 13#usize
            let q1 ← Array.index_usize wide4 14#usize
            let h1_active ←
              aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
                noised.state
                «public».transition.live_snapshot.next_pair_index
                aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer q
                q1
            let h1_rows ← f5w24_prover.add_padding h1_active h1_pad_rows
            core.mem.drop h1_pad_rows
            let q2 ← Array.index_usize wide4 15#usize
            let q3 ← Array.index_usize wide4 16#usize
            let h2_active ←
              aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
                noised.state
                «public».transition.live_snapshot.next_pair_index
                aspis_statement.pool_v1.f5w24_copy.Variant24.PrivateTransfer q2
                q3
            let h2_rows ← f5w24_prover.add_padding h2_active h2_pad_rows
            core.mem.drop h2_pad_rows
            core.mem.drop noised
            let a1 ←
              transport.Variant.coefficients
                aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                transport.Variant.S2 h1_rows
            let a2 ←
              transport.Variant.coefficients
                aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                transport.Variant.S2 h2_rows
            let r4 ←
              f5w24_prover.commit_c2_f5 aspis_coredigestDigest32Inst hash
                fast_sha shared1024 a1 a2 c2_salt_seed
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let c2_root ← f5w24_prover.PrunedArityTree.root val4
              let s10 ← lift (Array.to_slice c2_root)
              let (r5, state5, sem_bytes6) ←
                f5w24_prover.commit_helpers.absorb_sample
                  aspis_coredigestDigest32Inst hash 4#u8 s10 state4 sem_bytes5
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let wide5 ← Array.update wide4 12#usize val5
                let (r6, state6, sem_bytes7, wide6) ←
                  f5w24_prover.commit_helpers.empty_rows
                    aspis_coredigestDigest32Inst hash state5 sem_bytes6 wide5
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let mask_sum ← f5w24_prover.cube_sum_f d_coeffs
                  let a3 ←
                    aspis_core.field.quintic.Quintic.to_le_bytes mask_sum
                  let s11 ← lift (Array.to_slice a3)
                  let (r7, state7, sem_bytes8) ←
                    f5w24_prover.commit_helpers.absorb_sample
                      aspis_coredigestDigest32Inst hash 16#u8 s11 state6
                      sem_bytes7
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let wide7 ← Array.update wide6 11#usize val6
                    let (r8, state8, sem_bytes9) ←
                      f5w24_prover.prove_sumcheck_f5
                        aspis_coredigestDigest32Inst hash state7 sem_bytes8
                        mask_sum
                        {
                          base := base_rows,
                          h1 := h1_rows,
                          h2 := h2_rows,
                          d := d_rows
                        } «public» wide7 d_coeffs
                    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue val7 =>
                      let (alpha, final_val) := val7
                      let claims ←
                        f5w24_prover.point_claims_f5
                          {
                            base := base_rows,
                            h1 := h1_rows,
                            h2 := h2_rows,
                            d := d_rows
                          } alpha
                      core.mem.drop
                        ({
                           base := base_rows,
                           h1 := h1_rows,
                           h2 := h2_rows,
                           d := d_rows
                         } : f5w24_prover.ColumnsRef)
                      let r9 ←
                        aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24
                          «public» claims alpha wide7
                      let r10 ←
                        core.result.Result.map_err
                          (f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
                          aspis_coredigestDigest32Inst) r9 ()
                      let cf9 ←
                        core.result.Result.Insts.CoreOpsTry.branch r10
                      match cf9 with
                      | core.ops.control_flow.ControlFlow.Continue val8 =>
                        let q4 ← f5w24_prover.mask_at d_coeffs alpha
                        let q5 ← Array.index_usize wide7 11#usize
                        let q6 ← aspis_core.field.quintic.Quintic.mul q5 val8
                        let q7 ← aspis_core.field.quintic.Quintic.add q4 q6
                        let b ←
                          core.cmp.PartialEq.ne.trait_default
                            aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
                            final_val q7
                        if b
                        then
                          ok (core.result.Result.Err verifier.Error.Semantic)
                        else
                          let payload25 ←
                            f5w24_prover.claim_payload base_coeffs a1 a2
                              d_coeffs alpha claims
                          let s12 := alloc.vec.Vec.deref payload25
                          let r11 ← f5w24_format.encode_record_f5 27#u8 s12
                          let cf10 ←
                            core.result.Result.Insts.CoreOpsTry.branch r11
                          match cf10 with
                          | core.ops.control_flow.ControlFlow.Continue val9 =>
                            let s13 := alloc.vec.Vec.deref val9
                            let o ←
                              f5w24_verify.sample_ood_f_simul
                                aspis_coredigestDigest32Inst state8 s13 hash
                            match o with
                            | none =>
                              ok (core.result.Result.Err
                                verifier.Error.Rejected)
                            | some x =>
                              let (a4, state31) := x
                              let z0 ← Array.index_usize a4 0#usize
                              let z1 ← Array.index_usize a4 1#usize
                              let z2 ← Array.index_usize a4 2#usize
                              let s14 := alloc.vec.Vec.deref val9
                              let sem_bytes10 ←
                                alloc.vec.Vec.extend_from_slice
                                  core.clone.CloneU8 sem_bytes9 s14
                              ok (core.result.Result.Ok ⟨val4, a1, a2, sem_bytes10, state31, alpha, z0, z1, z2⟩)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                              OpeningIn (core.convert.FromSame verifier.Error)
                              residual
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          OpeningIn
                          (core.convert.FromSame verifier.Error) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        OpeningIn
                        (core.convert.FromSame verifier.Error) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      OpeningIn
                      (core.convert.FromSame verifier.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    OpeningIn
                    (core.convert.FromSame verifier.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  OpeningIn
                  (core.convert.FromSame verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                OpeningIn
                (core.convert.FromSame verifier.Error) residual
          | aspis_statement.pool_v1.f5w24_types.PaymentPublic24.Withdrawal _ =>
            let wide4 := index_mut_back3 val3
            let q ← Array.index_usize wide4 13#usize
            let q1 ← Array.index_usize wide4 14#usize
            let h1_active ←
              aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
                noised.state
                «public».transition.live_snapshot.next_pair_index
                aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal q q1
            let h1_rows ← f5w24_prover.add_padding h1_active h1_pad_rows
            core.mem.drop h1_pad_rows
            let q2 ← Array.index_usize wide4 15#usize
            let q3 ← Array.index_usize wide4 16#usize
            let h2_active ←
              aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24
                noised.state
                «public».transition.live_snapshot.next_pair_index
                aspis_statement.pool_v1.f5w24_copy.Variant24.Withdrawal q2 q3
            let h2_rows ← f5w24_prover.add_padding h2_active h2_pad_rows
            core.mem.drop h2_pad_rows
            core.mem.drop noised
            let a1 ←
              transport.Variant.coefficients
                aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                transport.Variant.S2 h1_rows
            let a2 ←
              transport.Variant.coefficients
                aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
                transport.Variant.S2 h2_rows
            let r4 ←
              f5w24_prover.commit_c2_f5 aspis_coredigestDigest32Inst hash
                fast_sha shared1024 a1 a2 c2_salt_seed
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let c2_root ← f5w24_prover.PrunedArityTree.root val4
              let s10 ← lift (Array.to_slice c2_root)
              let (r5, state5, sem_bytes6) ←
                f5w24_prover.commit_helpers.absorb_sample
                  aspis_coredigestDigest32Inst hash 4#u8 s10 state4 sem_bytes5
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let wide5 ← Array.update wide4 12#usize val5
                let (r6, state6, sem_bytes7, wide6) ←
                  f5w24_prover.commit_helpers.empty_rows
                    aspis_coredigestDigest32Inst hash state5 sem_bytes6 wide5
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let mask_sum ← f5w24_prover.cube_sum_f d_coeffs
                  let a3 ←
                    aspis_core.field.quintic.Quintic.to_le_bytes mask_sum
                  let s11 ← lift (Array.to_slice a3)
                  let (r7, state7, sem_bytes8) ←
                    f5w24_prover.commit_helpers.absorb_sample
                      aspis_coredigestDigest32Inst hash 16#u8 s11 state6
                      sem_bytes7
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let wide7 ← Array.update wide6 11#usize val6
                    let (r8, state8, sem_bytes9) ←
                      f5w24_prover.prove_sumcheck_f5
                        aspis_coredigestDigest32Inst hash state7 sem_bytes8
                        mask_sum
                        {
                          base := base_rows,
                          h1 := h1_rows,
                          h2 := h2_rows,
                          d := d_rows
                        } «public» wide7 d_coeffs
                    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue val7 =>
                      let (alpha, final_val) := val7
                      let claims ←
                        f5w24_prover.point_claims_f5
                          {
                            base := base_rows,
                            h1 := h1_rows,
                            h2 := h2_rows,
                            d := d_rows
                          } alpha
                      core.mem.drop
                        ({
                           base := base_rows,
                           h1 := h1_rows,
                           h2 := h2_rows,
                           d := d_rows
                         } : f5w24_prover.ColumnsRef)
                      let r9 ←
                        aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24
                          «public» claims alpha wide7
                      let r10 ←
                        core.result.Result.map_err
                          (f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
                          aspis_coredigestDigest32Inst) r9 ()
                      let cf9 ←
                        core.result.Result.Insts.CoreOpsTry.branch r10
                      match cf9 with
                      | core.ops.control_flow.ControlFlow.Continue val8 =>
                        let q4 ← f5w24_prover.mask_at d_coeffs alpha
                        let q5 ← Array.index_usize wide7 11#usize
                        let q6 ← aspis_core.field.quintic.Quintic.mul q5 val8
                        let q7 ← aspis_core.field.quintic.Quintic.add q4 q6
                        let b ←
                          core.cmp.PartialEq.ne.trait_default
                            aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
                            final_val q7
                        if b
                        then
                          ok (core.result.Result.Err verifier.Error.Semantic)
                        else
                          let payload25 ←
                            f5w24_prover.claim_payload base_coeffs a1 a2
                              d_coeffs alpha claims
                          let s12 := alloc.vec.Vec.deref payload25
                          let r11 ← f5w24_format.encode_record_f5 27#u8 s12
                          let cf10 ←
                            core.result.Result.Insts.CoreOpsTry.branch r11
                          match cf10 with
                          | core.ops.control_flow.ControlFlow.Continue val9 =>
                            let s13 := alloc.vec.Vec.deref val9
                            let o ←
                              f5w24_verify.sample_ood_f_simul
                                aspis_coredigestDigest32Inst state8 s13 hash
                            match o with
                            | none =>
                              ok (core.result.Result.Err
                                verifier.Error.Rejected)
                            | some x =>
                              let (a4, state31) := x
                              let z0 ← Array.index_usize a4 0#usize
                              let z1 ← Array.index_usize a4 1#usize
                              let z2 ← Array.index_usize a4 2#usize
                              let s14 := alloc.vec.Vec.deref val9
                              let sem_bytes10 ←
                                alloc.vec.Vec.extend_from_slice
                                  core.clone.CloneU8 sem_bytes9 s14
                              ok (core.result.Result.Ok ⟨val4, a1, a2, sem_bytes10, state31, alpha, z0, z1, z2⟩)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                              OpeningIn (core.convert.FromSame verifier.Error)
                              residual
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          OpeningIn
                          (core.convert.FromSame verifier.Error) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        OpeningIn
                        (core.convert.FromSame verifier.Error) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      OpeningIn
                      (core.convert.FromSame verifier.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    OpeningIn
                    (core.convert.FromSame verifier.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  OpeningIn
                  (core.convert.FromSame verifier.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                OpeningIn
                (core.convert.FromSame verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            OpeningIn
            (core.convert.FromSame verifier.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          OpeningIn
          (core.convert.FromSame verifier.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        OpeningIn
        (core.convert.FromSame verifier.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      OpeningIn
      (core.convert.FromSame verifier.Error) residual

def beforeCertNK
  (alpha : Array Quintic 10#usize) (z : Array QuinticCirclePoint 3#usize)
  (kappa rho : Quintic) (pair : Array Decic 2#usize) (state : Array U8 32#usize)
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (hash : H) (fast_sha : Bool) (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints)
  (c1_salt_seed : Array Std.U8 32#usize) (c2_salt_seed : Array Std.U8 32#usize)
  (folded_salt_seed : Array Std.U8 32#usize)
  (c1_tree : f5w24_prover.PrunedArityTree)
  (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
  (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (c2_tree : f5w24_prover.PrunedArityTree)
  (h1_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (h2_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (folded_tree : f5w24_prover.PrunedArityTree)
  (q1 : alloc.vec.Vec aspis_core.field.decic.Decic)
  (queries : Array Std.U32 21#usize) (ranks : Array Std.Usize 4#usize)
  («prefix» : alloc.vec.Vec Std.U8) :
  Result (core.result.Result ReplayIn verifier.Error)
  := do
  let c_indices ← f5w24_prover.distinct_sorted queries false
  let f_indices ← f5w24_prover.distinct_sorted queries true
  let s := alloc.vec.Vec.deref c_indices
  let o ←
    f5w24_prover.PrunedArityTree.multiproof_recomputed
      aspis_coredigestDigest32Inst
      (f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error
      aspis_coredigestDigest32Inst) c1_tree hash s fast_sha (hash, fast_sha,
      shared256, base_coeffs, d_coeffs, c1_salt_seed)
  match o with
  | none => ok (core.result.Result.Err verifier.Error.Merkle)
  | some mp =>
    core.mem.drop c1_tree
    let s1 := alloc.vec.Vec.deref c_indices
    let o1 ←
      f5w24_prover.PrunedArityTree.multiproof_recomputed
        aspis_coredigestDigest32Inst
        (f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error
        aspis_coredigestDigest32Inst) c2_tree hash s1 fast_sha (hash, fast_sha,
        shared256, h1_coeffs, h2_coeffs, c2_salt_seed)
    match o1 with
    | none => ok (core.result.Result.Err verifier.Error.Merkle)
    | some mp1 =>
      core.mem.drop c2_tree
      let s2 := alloc.vec.Vec.deref f_indices
      let o2 ←
        f5w24_prover.PrunedArityTree.multiproof_recomputed
          aspis_coredigestDigest32Inst
          (f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error
          aspis_coredigestDigest32Inst) folded_tree hash s2 fast_sha (hash,
          fast_sha, shared1024, q1, folded_salt_seed)
      match o2 with
      | none => ok (core.result.Result.Err verifier.Error.Merkle)
      | some mp2 =>
        core.mem.drop folded_tree
        let i ← Array.index_usize f5w24_format.SLOT_NODES 0#usize
        let (r, prefix1) ←
          f5w24_prover.append_paths.append_slot «prefix» mp i
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i1 ← Array.index_usize f5w24_format.SLOT_NODES 1#usize
          let (r1, prefix2) ←
            f5w24_prover.append_paths.append_slot prefix1 mp1 i1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i2 ← Array.index_usize f5w24_format.SLOT_NODES 2#usize
            let (r2, prefix3) ←
              f5w24_prover.append_paths.append_slot prefix2 mp2 i2
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok ⟨prefix3, alpha, z, kappa, rho, pair, queries, state⟩)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ReplayIn
                (core.convert.FromSame verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ReplayIn
              (core.convert.FromSame verifier.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            ReplayIn
            (core.convert.FromSame verifier.Error) residual

def beforeReplayNK
  {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H)
  («public» :
  aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (hash : H) (fast_sha : Bool) (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints)
  (c1_salt_seed : Array Std.U8 32#usize) (c2_salt_seed : Array Std.U8 32#usize)
  (folded_salt_seed : Array Std.U8 32#usize)
  (c1_tree : f5w24_prover.PrunedArityTree)
  (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize)
  (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (c2_tree : f5w24_prover.PrunedArityTree)
  (h1_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (h2_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize)
  (sem_bytes : alloc.vec.Vec Std.U8) (state3 : Array Std.U8 32#usize)
  (alpha : Array aspis_core.field.quintic.Quintic 10#usize)
  (z0 : aspis_core.field.quintic.QuinticCirclePoint)
  (z1 : aspis_core.field.quintic.QuinticCirclePoint)
  (z2 : aspis_core.field.quintic.QuinticCirclePoint) :
  Result (core.result.Result ReplayIn verifier.Error)
  := do
  let ep0 ←
    f5w24_prover.eval_at_ood base_coeffs h1_coeffs h2_coeffs d_coeffs z0
  let ep1 ←
    f5w24_prover.eval_at_ood base_coeffs h1_coeffs h2_coeffs d_coeffs z1
  let y2 ←
    f5w24_prover.eval_at_ood base_coeffs h1_coeffs h2_coeffs d_coeffs z2
  let i ← f5w24_format.OOD_ENDPOINTS_BYTES
  let ood_bytes := alloc.vec.Vec.with_capacity Std.U8 i
  let s ← lift (Array.to_slice ep0)
  let v ← f5w24_prover.encode_f_slice s
  let s1 := alloc.vec.Vec.deref v
  let ood_bytes1 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ood_bytes s1
  let s2 ← lift (Array.to_slice ep1)
  let v1 ← f5w24_prover.encode_f_slice s2
  let s3 := alloc.vec.Vec.deref v1
  let ood_bytes2 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ood_bytes1 s3
  let s4 ← lift (Array.to_slice y2)
  let v2 ← f5w24_prover.encode_f_slice s4
  let s5 := alloc.vec.Vec.deref v2
  let ood_bytes3 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ood_bytes2 s5
  let t ←
    f5w24_verify.TranscriptF5.new aspis_coredigestDigest32Inst hash state3
      transport.Variant.S2
  let s6 := alloc.vec.Vec.deref ood_bytes3
  let (gp, t1) ←
    f5w24_verify.TranscriptF5.sample_affine_g aspis_coredigestDigest32Inst t
      30#u8 s6
  let q ← f5w24_prover.combine base_coeffs h1_coeffs h2_coeffs d_coeffs gp
  let r ←
    f5w24_weights.PointWeightsF5W24.new alpha
      (Array.make 3#usize [ z0, z1, z2 ])
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s7 := alloc.vec.Vec.deref q
    let inactive ← f5w24_prover.inactive_sum_g val s7
    let inactive_bytes ← aspis_core.field.decic.Decic.to_le_bytes inactive
    let s8 ← lift (Array.to_slice inactive_bytes)
    let (kappa, t2) ←
      f5w24_verify.TranscriptF5.scalar_f aspis_coredigestDigest32Inst t1 31#u8
        s8 false
    let weights ← f5w24_weights.PointWeightsF5W24.materialize val kappa
    let s9 := alloc.vec.Vec.deref q
    let s10 := alloc.vec.Vec.deref weights
    let c0 ← f5w24_prover.round_poly_gf s9 s10
    let d ← Array.index_usize c0 0#usize
    let d1 ← Array.index_usize c0 1#usize
    let d2 ← Array.index_usize c0 2#usize
    let d3 ← Array.index_usize c0 3#usize
    let d4 ← Array.index_usize c0 5#usize
    let d5 ← Array.index_usize c0 6#usize
    let s11 ←
      lift (Array.to_slice (Array.make 6#usize [ d, d1, d2, d3, d4, d5 ]))
    let c0_bytes ← f5w24_prover.encode_g_slice s11
    let s12 := alloc.vec.Vec.deref c0_bytes
    let (alpha0, t3) ←
      f5w24_verify.TranscriptF5.scalar_g aspis_coredigestDigest32Inst t2 32#u8
        s12 false
    let s13 := alloc.vec.Vec.deref q
    let q1 ← f5w24_rank.fold_g s13 alpha0 false
    let s14 := alloc.vec.Vec.deref weights
    let w1 ← f5w24_rank.fold_f_to_g_dual s14 alpha0
    let s15 := alloc.vec.Vec.deref q1
    let r1 ←
      f5w24_prover.commit_folded_g aspis_coredigestDigest32Inst hash fast_sha
        shared1024 s15 folded_salt_seed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let folded_root ← f5w24_prover.PrunedArityTree.root val1
      core.mem.drop q
      let s16 := alloc.vec.Vec.deref q1
      let s17 := alloc.vec.Vec.deref w1
      let c1 ← f5w24_prover.round_poly_gg s16 s17
      core.mem.drop w1
      let d6 ← Array.index_usize c1 0#usize
      let d7 ← Array.index_usize c1 1#usize
      let d8 ← Array.index_usize c1 2#usize
      let d9 ← Array.index_usize c1 3#usize
      let d10 ← Array.index_usize c1 5#usize
      let d11 ← Array.index_usize c1 6#usize
      let s18 ←
        lift (Array.to_slice (Array.make 6#usize [ d6, d7, d8, d9, d10, d11 ]))
      let c1_bytes ← f5w24_prover.encode_g_slice s18
      let i1 := alloc.vec.Vec.len c1_bytes
      let i2 ← lift (Std.Usize.wrapping_add 32#usize i1)
      let payload33 := alloc.vec.Vec.with_capacity Std.U8 i2
      let s19 ← lift (Array.to_slice folded_root)
      let payload331 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 payload33 s19
      let s20 := alloc.vec.Vec.deref c1_bytes
      let payload332 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 payload331 s20
      let s21 := alloc.vec.Vec.deref payload332
      let (alpha1, t4) ←
        f5w24_verify.TranscriptF5.scalar_g aspis_coredigestDigest32Inst t3
          33#u8 s21 false
      let s22 := alloc.vec.Vec.deref q1
      let final_message ← f5w24_rank.fold_g s22 alpha1 false
      let s23 := alloc.vec.Vec.deref final_message
      let final_bytes ← f5w24_prover.encode_g_slice s23
      let s24 := alloc.vec.Vec.deref final_bytes
      let (r2, t5) ←
        f5w24_verify.TranscriptF5.queries aspis_coredigestDigest32Inst t4 34#u8
          s24
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s25 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let draw ←
          f5w24_verify.TranscriptF5.scalar_f aspis_coredigestDigest32Inst t5
            35#u8 s25 false
        let s26 := alloc.vec.Vec.deref weights
        let d12 ← Array.index_usize gp 27#usize
        let d13 ← Array.index_usize gp 28#usize
        let d14 ← Array.index_usize gp 29#usize
        let s27 ← lift (Array.to_slice val2)
        let ranks ←
          f5w24_rank.ranks_joint_g val s26
            (Array.make 3#usize [ d12, d13, d14 ])
            (Array.make 2#usize [ alpha0, alpha1 ]) s27
        let b ← f5w24_rank.hiding_rank_f5 ranks d12 d13
        if b
        then
          let s28 ← lift (Array.to_slice val2)
          let r3 ← f5w24_rank.trace_guard_w24 val s28 3#usize
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i3 ← f5w24_format.OFF_CERTIFICATE
            let «prefix» := alloc.vec.Vec.with_capacity Std.U8 i3
            let s29 ← lift (Array.to_slice f5w24_format.MAGIC)
            let prefix1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «prefix» s29
            let i4 ← transport.Variant.tag transport.Variant.S2
            let prefix2 ← alloc.vec.Vec.push prefix1 i4
            let a := Array.repeat 7#usize 0#u8
            let s30 ← lift (Array.to_slice a)
            let prefix3 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix2 s30
            let s31 := alloc.vec.Vec.deref sem_bytes
            let prefix4 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix3 s31
            let s32 := alloc.vec.Vec.deref ood_bytes3
            let prefix5 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix4 s32
            let s33 ← lift (Array.to_slice inactive_bytes)
            let prefix6 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix5 s33
            let s34 := alloc.vec.Vec.deref c0_bytes
            let prefix7 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix6 s34
            let s35 ← lift (Array.to_slice folded_root)
            let prefix8 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix7 s35
            let s36 := alloc.vec.Vec.deref c1_bytes
            let prefix9 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix8 s36
            let s37 := alloc.vec.Vec.deref final_bytes
            let prefix10 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prefix9 s37
            let s38 := alloc.vec.Vec.deref q1
            let (r4, prefix11) ←
              f5w24_prover.append_openings aspis_coredigestDigest32Inst hash
                prefix10 val2 base_coeffs h1_coeffs h2_coeffs d_coeffs s38
                c1_salt_seed c2_salt_seed folded_salt_seed
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              beforeCertNK alpha (Array.make 3#usize [z0, z1, z2]) kappa draw.1
                (Array.make 2#usize [alpha0, alpha1]) draw.2.state
                aspis_coredigestDigest32Inst «public» hash fast_sha shared1024 shared256
                c1_salt_seed c2_salt_seed folded_salt_seed c1_tree base_coeffs d_coeffs
                c2_tree h1_coeffs h2_coeffs val1 q1 val2 ranks prefix11
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ReplayIn
                (core.convert.FromSame verifier.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ReplayIn
              (core.convert.FromSame verifier.Error) residual
        else ok (core.result.Result.Err verifier.Error.Rejected)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ReplayIn
          (core.convert.FromSame verifier.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        ReplayIn
        (core.convert.FromSame verifier.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      ReplayIn
      (core.convert.FromSame verifier.Error) residual

end AspisV2ProverPin8
end
