import R2LEffectsGmMaskMaterial
import R2LEffectsBindingFrames

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Complete Program for build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
under any nonce store T1. Preserves layout fingerprint checks, cell/active-row
construction, and all oracle reads in build_mask_material_for_layout. -/
def buildPoolV1MaskMaterialProgram {T1 A : Type}
    (storeInst : StateOnlyMaskNonceStore T1) (oracle : Hash)
    (precommit_binding : Array U8 32#usize) (context : StateOnlyHidingContext)
    (private_entropy : Array U8 32#usize) (nonce_store : T1)
    (next : (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × T1 →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  if context.mask_layout_fingerprint !=
    PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
  then
    next (.Err .Layout, nonce_store)
  else if context.layout_factor_fingerprint !=
    PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1
  then
    next (.Err .Layout, nonce_store)
  else
    resultProgram
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1
      fun r =>
        resultProgram
          (core.result.Result.map_err
            (build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError
              oracleDigest storeInst) r ())
          fun r1 =>
            match r1 with
            | .Err e => next (.Err e, nonce_store)
            | .Ok val =>
              let s := alloc.vec.Vec.deref val
              resultProgram pool_v1_pair_forest_copy_active_rows fun r2 =>
                match r2 with
                | .Err e => next (.Err e, nonce_store)
                | .Ok val1 =>
                  buildMaskMaterialProgram storeInst oracle precommit_binding context
                    private_entropy nonce_store s val1 next

theorem build_pool_v1_mask_material_source_program {T1 A : Type}
    (platform : I1.PlatformWord64) (storeInst : StateOnlyMaskNonceStore T1) (oracle : Hash)
    (precommit_binding : Array U8 32#usize) (context : StateOnlyHidingContext)
    (private_entropy : Array U8 32#usize) (nonce_store : T1)
    (next : (core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × T1 →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref oracleDigest
        storeInst oracle precommit_binding context private_entropy nonce_store)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (buildPoolV1MaskMaterialProgram storeInst oracle precommit_binding context
        private_entropy nonce_store next)).2 := by
  unfold build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref buildPoolV1MaskMaterialProgram
  by_cases h1 : (context.mask_layout_fingerprint !=
    PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1) = true
  · simp only [h1, ite_true, bind_ok]
  · have h1f : (context.mask_layout_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1) = false :=
      Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ite_false]
    by_cases h2 : (context.layout_factor_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = true
    · simp only [h2, ite_true, bind_ok]
    · have h2f : (context.layout_factor_fingerprint !=
        PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ite_false, result_program_eval, bind_tc_eq, Std.bind_assoc]
      apply effect_bind_congr
      intro r
      apply effect_bind_congr
      intro r1
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
          Std.bind_assoc, result_program_eval]
        apply effect_bind_congr
        intro r2
        cases r2 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        | Ok val1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
          exact build_mask_material_source_program platform storeInst oracle precommit_binding
            context private_entropy nonce_store (alloc.vec.Vec.deref val) val1 next

/-- Parts slice passed to the source-seed digest call after field-mask material build. -/
def sourceSeedParts (binding : Array U8 32#usize) (encoded : Array U8 81#usize)
    (rootSlice : Slice U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [
    POOL_V1_SOURCE_SEED_DOMAIN,
    Array.to_slice binding,
    Array.to_slice encoded,
    rootSlice
  ])

/-- Single-digest Program for the source-seed derivation step inside
reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest. -/
def sourceSeedDigestProgram {A : Type}
    (precommit_binding : Array U8 32#usize) (context : StateOnlyHidingContext)
    (rootSlice : Slice U8)
    (next : Array U8 32#usize → Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  resultProgram (StateOnlyHidingContext.encode context) fun encoded =>
    .ask (digestAddress (sourceSeedParts precommit_binding encoded rootSlice)) fun answer =>
      next (sourceState answer)

/-- At model inputs, the source-seed step reads ExtraFrame.sourceSeed.address. -/
theorem source_seed_digest_model_program {A : Type}
    (binding statement nonce root : State)
    (next : Array U8 32#usize → Program Bytes State (Result A)) :
    sourceSeedDigestProgram (sourceState binding)
      (timedSourceContext (sourceState statement) (sourceState nonce))
      (Array.to_slice (sourceState root)) next =
      .ask (ExtraFrame.sourceSeed binding statement nonce root).address
        (fun answer => next (sourceState answer)) := by
  simp only [sourceSeedDigestProgram, context_encode_source, result_program_ok,
    sourceSeedParts, source_source_seed_address]

/-- Complete Program for StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest.
Preserves nonce equality check, fingerprint checks, outer nonce reservation,
all field-mask material expansion reads (maskSeed + cells + 10 columns + g + h1_padding),
the pre_reserved.consumed check, and the in-sequence sourceSeed digest call. -/
def reserveAndBuildMaterialProgram {T1 A : Type}
    (storeInst : StateOnlyMaskNonceStore T1) (oracle : Hash)
    (self : StateOnlyAttemptSecrets) (precommit_binding : Array U8 32#usize)
    (context : StateOnlyHidingContext) (nonce_store : T1)
    (next : (core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
      StateOnlyMaskBuildError) × T1 → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram
    (core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 context.mask_nonce self.mask_nonce)
    fun b =>
      if b then
        next (.Err .Layout, nonce_store)
      else if context.mask_layout_fingerprint !=
        PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
      then
        next (.Err .Layout, nonce_store)
      else if context.layout_factor_fingerprint !=
        PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1
      then
        next (.Err .Layout, nonce_store)
      else
        resultProgram
          (storeInst.reserve nonce_store context.statement_digest context.mask_nonce)
          fun rsv =>
            if rsv.1 then
              resultProgram
                (zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                  self.field_mask_entropy)
                fun a =>
                  buildPoolV1MaskMaterialProgram
                    PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
                    oracle precommit_binding context a
                    { statement_digest := context.statement_digest,
                      mask_nonce := context.mask_nonce,
                      consumed := false }
                    fun mres =>
                      match mres.1 with
                      | .Err e => next (.Err e, rsv.2)
                      | .Ok val =>
                        if mres.2.consumed then
                          resultProgram (StateOnlyHidingContext.encode context) fun encoded =>
                            resultProgram
                              (zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
                                (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
                                (Array.Insts.ZeroizeZeroize 32#usize
                                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                                self.field_mask_entropy)
                              fun s2 =>
                                .ask (digestAddress (sourceSeedParts precommit_binding encoded s2))
                                  fun answer =>
                                    resultProgram
                                      (zeroize.Zeroizing.new
                                        (Array.Insts.ZeroizeZeroize 32#usize
                                          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                                        (sourceState answer))
                                      fun source_mask_seed =>
                                        resultProgram
                                          (zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
                                            (Array.Insts.ZeroizeZeroize 32#usize
                                              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                                            self.field_mask_entropy)
                                          fun _ =>
                                            next (.Ok ({
                                              mask_nonce := self.mask_nonce,
                                              precommit_binding := precommit_binding,
                                              reserved_context := context,
                                              leaf_salt_seed := self.leaf_salt_seed,
                                              source_mask_seed := source_mask_seed
                                            }, val), rsv.2)
                        else
                          next (.Err .ReusedMaskNonce, rsv.2)
            else
              next (.Err .ReusedMaskNonce, rsv.2)

theorem reserve_and_build_material_source_program {T1 A : Type}
    (platform : I1.PlatformWord64) (storeInst : StateOnlyMaskNonceStore T1) (oracle : Hash)
    (self : StateOnlyAttemptSecrets) (precommit_binding : Array U8 32#usize)
    (context : StateOnlyHidingContext) (nonce_store : T1)
    (next : (core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
      StateOnlyMaskBuildError) × T1 → Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
        oracleDigest storeInst self oracle precommit_binding context nonce_store)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (reserveAndBuildMaterialProgram storeInst oracle self precommit_binding
        context nonce_store next)).2 := by
  unfold StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
    reserveAndBuildMaterialProgram
  simp only [result_program_eval, bind_tc_eq, Std.bind_assoc]
  apply effect_bind_congr
  intro b
  cases b with
  | true => simp only [ite_true, bind_ok]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases h1 : (context.mask_layout_fingerprint !=
      PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1) = true
    · simp only [h1, ite_true, bind_ok]
    · have h1f : (context.mask_layout_fingerprint !=
        PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ite_false]
      by_cases h2 : (context.layout_factor_fingerprint !=
        PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = true
      · simp only [h2, ite_true, bind_ok]
      · have h2f : (context.layout_factor_fingerprint !=
          PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1) = false :=
          Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ite_false, result_program_eval, bind_tc_eq, Std.bind_assoc]
        apply effect_bind_congr
        rintro ⟨b1, nonce_store1⟩
        simp only [uncurry_apply_pair]
        cases b1 with
        | false => simp only [Bool.false_eq_true, ite_false, bind_ok]
        | true =>
          simp only [ite_true, result_program_eval, bind_tc_eq, Std.bind_assoc]
          apply effect_bind_congr
          intro a
          rw [← build_pool_v1_mask_material_source_program platform
            PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
            oracle precommit_binding context a]
          apply effect_bind_congr
          rintro ⟨r, pre_reserved⟩
          simp only [uncurry_apply_pair]
          cases r with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          | Ok val =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
            cases pre_reserved.consumed with
            | false => simp only [Bool.false_eq_true, ite_false, bind_ok]
            | true =>
              simp only [ite_true, lift, bind_tc_eq, bind_ok, Std.bind_assoc, result_program_eval]
              apply effect_bind_congr
              intro encoded
              apply effect_bind_congr
              intro s2
              simp only [lift, oracleDigest, sourceSeedParts, bind_tc_eq, bind_ok,
                Std.bind_assoc, eval, result_program_eval]

#print axioms build_pool_v1_mask_material_source_program
#print axioms source_seed_digest_model_program
#print axioms reserve_and_build_material_source_program
end PTOP.R2L.Gm
end
