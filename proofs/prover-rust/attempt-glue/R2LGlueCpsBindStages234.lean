import R2LGlueCpsBindBuild

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal PVSim.Prelude
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PTOP.R2L.Stages

/-! ## `CpsBindLaw` instances for Stages 2, 3, and 4 -/

theorem private_binding_bind_law (H : Hash) (binding : Array U8 32#usize)
    (context : StateOnlyHidingContext) :
    CpsBindLaw H (fun {_} next => PTOP.R2L.privateBindingProgram binding context next) := by
  unfold PTOP.R2L.privateBindingProgram
  exact cps_bind_law_result H _ _ fun _ => cps_bind_law_ask H _ _ fun _ => cps_bind_law_pure H _

theorem mask_seed_bind_law (H : Hash) (binding : Array U8 32#usize)
    (context : StateOnlyHidingContext) (root : Array U8 32#usize) :
    CpsBindLaw H (fun {_} next => maskSeedProgram binding context root next) := by
  unfold maskSeedProgram
  refine cps_bind_law_result H _ _ fun isZero => ?_
  cases isZero with
  | true => exact cps_bind_law_pure H _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact cps_bind_law_result H _ _ fun _ => cps_bind_law_ask H _ _ fun _ => cps_bind_law_pure H _

theorem mask_word_bind_law (H : Hash) (self : SeedExpander Hash) :
    CpsBindLaw H (fun {_} next => maskWordProgram self next) := by
  unfold maskWordProgram
  split_ifs
  · exact cps_bind_law_ask H _ _ fun _ => cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _
  · exact cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _

theorem source_word_bind_law (H : Hash) (self : Profile21SourceExpander Hash) :
    CpsBindLaw H (fun {_} next => sourceWordProgram self next) := by
  unfold sourceWordProgram
  split_ifs
  · exact cps_bind_law_result H _ _ fun _ =>
      cps_bind_law_ask H _ _ fun _ =>
      cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _
  · exact cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _

theorem reject_mask_bind_law (H : Hash) :
    ∀ (n : Nat) (self : SeedExpander Hash),
      CpsBindLaw H (fun {_} next => rejectMaskProgram n self next) := by
  intro n
  induction n with
  | zero =>
    intro self
    exact cps_bind_law_pure H _
  | succ n ih =>
    intro self
    unfold rejectMaskProgram
    refine cps_bind_law_comp H (fun {_} k => maskWordProgram self k) _
      (mask_word_bind_law H self) (fun pair => by
        dsimp only
        split_ifs
        · exact cps_bind_law_pure H _
        · exact ih pair.2)

theorem reject_source_bind_law (H : Hash) :
    ∀ (n : Nat) (self : Profile21SourceExpander Hash),
      CpsBindLaw H (fun {_} next => rejectSourceProgram n self next) := by
  intro n
  induction n with
  | zero =>
    intro self
    exact cps_bind_law_pure H _
  | succ n ih =>
    intro self
    unfold rejectSourceProgram
    refine cps_bind_law_comp H (fun {_} k => sourceWordProgram self k) _
      (source_word_bind_law H self) (fun pair => by
        dsimp only
        split_ifs
        · exact cps_bind_law_pure H _
        · exact ih pair.2)

theorem mask_qm31_bind_law (H : Hash) (self : SeedExpander Hash) :
    CpsBindLaw H (fun {_} next => maskQM31Program self next) := by
  unfold maskQM31Program
  refine cps_bind_law_comp H (fun {_} k => rejectMaskProgram 16 self k) _
    (reject_mask_bind_law H 16 self) (fun p1 => by
      cases p1.1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok a =>
        dsimp only
        refine cps_bind_law_comp H (fun {_} k => rejectMaskProgram 16 p1.2 k) _
          (reject_mask_bind_law H 16 p1.2) (fun p2 => by
            cases p2.1 with
            | Err e => exact cps_bind_law_pure H _
            | Ok b =>
              dsimp only
              refine cps_bind_law_comp H (fun {_} k => rejectMaskProgram 16 p2.2 k) _
                (reject_mask_bind_law H 16 p2.2) (fun p3 => by
                  cases p3.1 with
                  | Err e => exact cps_bind_law_pure H _
                  | Ok c =>
                    dsimp only
                    refine cps_bind_law_comp H (fun {_} k => rejectMaskProgram 16 p3.2 k) _
                      (reject_mask_bind_law H 16 p3.2) (fun p4 => by
                        cases p4.1 with
                        | Err e => exact cps_bind_law_pure H _
                        | Ok d => exact cps_bind_law_pure H _))))

theorem fill_values_bind_law {Item : Type} (H : Hash)
    (itemProg : SeedExpander Hash →
      ∀ {A : Type}, ((core.result.Result Item StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hItem : ∀ st, CpsBindLaw H (fun {_} k => itemProg st k)) :
    ∀ (n : Nat) (self : SeedExpander Hash) (values : alloc.vec.Vec Item),
      CpsBindLaw H (fun {_} next => fillValuesProgram (fun st k => itemProg st k) n self values next) := by
  intro n
  induction n with
  | zero =>
    intro self values
    exact cps_bind_law_pure H _
  | succ n ih =>
    intro self values
    unfold fillValuesProgram
    refine cps_bind_law_comp H (fun {_} k => itemProg self k) _ (hItem self) (fun pair => by
      cases pair.1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok value =>
        dsimp only
        exact cps_bind_law_result H _ _ fun appended => ih pair.2 appended)

theorem sample_then_bind_law {V W : Type} (H : Hash)
    (step : ∀ {A : Type}, ((core.result.Result V StateOnlyMaskBuildError) × SeedExpander Hash →
      Program Bytes State (Result A)) → Program Bytes State (Result A))
    (k : V → SeedExpander Hash → ∀ {A : Type},
      ((core.result.Result W StateOnlyMaskBuildError) × SeedExpander Hash →
        Program Bytes State (Result A)) → Program Bytes State (Result A))
    (hstep : CpsBindLaw H step)
    (hk : ∀ v st, CpsBindLaw H (fun {_} next => k v st next)) :
    CpsBindLaw H (fun {_} next => sampleThenProgram step (fun v st n => k v st n) next) := by
  unfold sampleThenProgram
  refine cps_bind_law_comp H step _ hstep (fun pair => by
    cases pair.1 with
    | Err e => exact cps_bind_law_pure H _
    | Ok v => dsimp only; exact hk v pair.2)

theorem sample_cells_bind_law (H : Hash) (self : SeedExpander Hash) (count : Usize) :
    CpsBindLaw H (fun {_} next => sampleCellsProgram self count next) := by
  unfold sampleCellsProgram
  refine cps_bind_law_comp H
    (fun {_} k => fillValuesProgram (rejectMaskProgram 16) count.val self
      (alloc.vec.Vec.with_capacity aspis_core.field.M31 count) k)
    _ (fill_values_bind_law H (fun st {_} k => rejectMaskProgram 16 st k)
        (fun st => reject_mask_bind_law H 16 st) count.val self _)
    (fun triple => by
      cases triple.1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok _ => exact cps_bind_law_pure H _)

theorem sample_column_bind_law (H : Hash) (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize) :
    CpsBindLaw H (fun {_} next => sampleColumnProgram self active dependent next) := by
  unfold sampleColumnProgram
  refine cps_bind_law_comp H
    (fun {_} k => fillValuesProgram (rejectMaskProgram 16) 1024 self
      (alloc.vec.Vec.with_capacity aspis_core.field.M31 1024#usize) k)
    _ (fill_values_bind_law H (fun st {_} k => rejectMaskProgram 16 st k)
        (fun st => reject_mask_bind_law H 16 st) 1024 self _)
    (fun triple => by
      cases triple.1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok _ =>
        dsimp only
        refine cps_bind_law_result H _ _ fun bres => ?_
        cases bres.1 with
        | Err e => exact cps_bind_law_pure H _
        | Ok _ => exact cps_bind_law_pure H _)

theorem sample_columns_bind_law (H : Hash) (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize) :
    CpsBindLaw H (fun {_} next => sampleColumnsProgram self active dependent next) := by
  unfold sampleColumnsProgram
  refine sample_then_bind_law H _ _ (sample_column_bind_law H self active dependent) fun _ st1 =>
    sample_then_bind_law H _ _ (sample_column_bind_law H st1 active dependent) fun _ st2 =>
    sample_then_bind_law H _ _ (sample_column_bind_law H st2 active dependent) fun _ st3 =>
    sample_then_bind_law H _ _ (sample_column_bind_law H st3 active dependent) fun _ st4 =>
    sample_then_bind_law H _ _ (sample_column_bind_law H st4 active dependent) fun _ st5 =>
    sample_then_bind_law H _ _ (sample_column_bind_law H st5 active dependent) fun _ st6 =>
    sample_then_bind_law H _ _ (sample_column_bind_law H st6 active dependent) fun _ st7 =>
    sample_then_bind_law H _ _ (sample_column_bind_law H st7 active dependent) fun _ st8 =>
    sample_then_bind_law H _ _ (sample_column_bind_law H st8 active dependent) fun _ st9 =>
    sample_then_bind_law H _ _ (sample_column_bind_law H st9 active dependent) fun _ _ =>
    cps_bind_law_pure H _

theorem sample_g_bind_law (H : Hash) (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize) :
    CpsBindLaw H (fun {_} next => sampleGProgram self active dependent next) := by
  unfold sampleGProgram
  refine cps_bind_law_comp H
    (fun {_} k => fillValuesProgram maskQM31Program 1024 self
      (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) k)
    _ (fill_values_bind_law H (fun st {_} k => maskQM31Program st k)
        (fun st => mask_qm31_bind_law H st) 1024 self _)
    (fun triple => by
      cases triple.1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok _ =>
        dsimp only
        refine cps_bind_law_result H _ _ fun bres => ?_
        cases bres.1 with
        | Err e => exact cps_bind_law_pure H _
        | Ok _ => exact cps_bind_law_pure H _)

theorem padding_values_bind_law (H : Hash) (active : Array Bool 1024#usize) (dependent : Usize) :
    ∀ (n : Nat) (self : SeedExpander Hash) (values : alloc.vec.Vec aspis_core.field.QM31) (row : Usize),
      CpsBindLaw H (fun {_} next => paddingValuesProgram active dependent n self values row next) := by
  intro n
  induction n with
  | zero =>
    intro self values row
    exact cps_bind_law_pure H _
  | succ n ih =>
    intro self values row
    unfold paddingValuesProgram
    refine cps_bind_law_result H _ _ fun isActive => ?_
    cases isActive with
    | true =>
      simp only [ite_true]
      exact cps_bind_law_result H _ _ fun appended =>
        ih self appended (Usize.wrapping_add row 1#usize)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      split_ifs
      · refine cps_bind_law_comp H (fun {_} k => maskQM31Program self k) _
          (mask_qm31_bind_law H self) (fun pair => by
            cases pair.1 with
            | Err e => exact cps_bind_law_pure H _
            | Ok _ =>
              dsimp only
              exact cps_bind_law_result H _ _ fun appended =>
                ih pair.2 appended (Usize.wrapping_add row 1#usize))
      · exact cps_bind_law_result H _ _ fun appended =>
          ih self appended (Usize.wrapping_add row 1#usize)

theorem sample_padding_bind_law (H : Hash) (self : SeedExpander Hash)
    (active : Array Bool 1024#usize) (dependent : Usize) :
    CpsBindLaw H (fun {_} next => samplePaddingProgram self active dependent next) := by
  unfold samplePaddingProgram
  refine cps_bind_law_comp H
    (fun {_} k => paddingValuesProgram active dependent 1024 self
      (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) 0#usize k)
    _ (padding_values_bind_law H active dependent 1024 self _ 0#usize)
    (fun pair => by
      cases pair.1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok _ =>
        dsimp only
        refine cps_bind_law_result H _ _ fun bres => ?_
        cases bres.1 with
        | Err e => exact cps_bind_law_pure H _
        | Ok _ => exact cps_bind_law_pure H _)

theorem build_mask_material_bind_law {T1 : Type} (H : Hash)
    (storeInst : StateOnlyMaskNonceStore T1) (oracle : Hash)
    (precommit_binding : Array U8 32#usize) (context : StateOnlyHidingContext)
    (private_entropy : Array U8 32#usize) (nonce_store : T1)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize) :
    CpsBindLaw H (fun {_} next =>
      buildMaskMaterialProgram storeInst oracle precommit_binding context
        private_entropy nonce_store cells active next) := by
  unfold buildMaskMaterialProgram
  refine cps_bind_law_result H _ _ fun rsv => ?_
  cases rsv.1 with
  | false => exact cps_bind_law_pure H _
  | true =>
    simp only [ite_true]
    refine cps_bind_law_comp H
      (fun {_} k => maskSeedProgram precommit_binding context private_entropy k) _
      (mask_seed_bind_law H precommit_binding context private_entropy)
      (fun seedRes => by
        cases seedRes with
        | Err e => exact cps_bind_law_pure H _
        | Ok seed =>
          dsimp only
          refine cps_bind_law_result H _ _ fun inactive_dependent =>
            cps_bind_law_comp H
              (fun {_} k => sampleCellsProgram _ (Slice.len cells) k) _
              (sample_cells_bind_law H _ _)
              (fun r1 => by
                cases r1.1 with
                | Err e => exact cps_bind_law_pure H _
                | Ok _ =>
                  dsimp only
                  refine cps_bind_law_comp H
                    (fun {_} k => sampleColumnsProgram r1.2 active inactive_dependent k) _
                    (sample_columns_bind_law H r1.2 active inactive_dependent)
                    (fun r2 => by
                      cases r2.1 with
                      | Err e => exact cps_bind_law_pure H _
                      | Ok _ =>
                        dsimp only
                        refine cps_bind_law_comp H
                          (fun {_} k => sampleGProgram r2.2 active inactive_dependent k) _
                          (sample_g_bind_law H r2.2 active inactive_dependent)
                          (fun r3 => by
                            cases r3.1 with
                            | Err e => exact cps_bind_law_pure H _
                            | Ok _ =>
                              dsimp only
                              refine cps_bind_law_comp H
                                (fun {_} k => samplePaddingProgram r3.2 active inactive_dependent k) _
                                (sample_padding_bind_law H r3.2 active inactive_dependent)
                                (fun r4 => by
                                  cases r4.1 with
                                  | Err e => exact cps_bind_law_pure H _
                                  | Ok _ => exact cps_bind_law_pure H _)))))

theorem build_pool_v1_mask_material_bind_law {T1 : Type} (H : Hash)
    (storeInst : StateOnlyMaskNonceStore T1) (oracle : Hash)
    (precommit_binding : Array U8 32#usize) (context : StateOnlyHidingContext)
    (private_entropy : Array U8 32#usize) (nonce_store : T1) :
    CpsBindLaw H (fun {_} next =>
      buildPoolV1MaskMaterialProgram storeInst oracle precommit_binding context
        private_entropy nonce_store next) := by
  unfold buildPoolV1MaskMaterialProgram
  split_ifs
  · exact cps_bind_law_pure H _
  · exact cps_bind_law_pure H _
  · refine cps_bind_law_result H _ _ fun r =>
      cps_bind_law_result H _ _ fun r1 => ?_
    cases r1 with
    | Err e => exact cps_bind_law_pure H _
    | Ok val =>
      dsimp only
      refine cps_bind_law_result H _ _ fun r2 => ?_
      cases r2 with
      | Err e => exact cps_bind_law_pure H _
      | Ok val1 =>
        dsimp only
        exact build_mask_material_bind_law H storeInst oracle precommit_binding context
          private_entropy nonce_store (alloc.vec.Vec.deref val) val1

theorem reserve_and_build_material_bind_law {T1 : Type} (H : Hash)
    (storeInst : StateOnlyMaskNonceStore T1) (oracle : Hash)
    (self : StateOnlyAttemptSecrets) (precommit_binding : Array U8 32#usize)
    (context : StateOnlyHidingContext) (nonce_store : T1) :
    CpsBindLaw H (fun {_} next =>
      reserveAndBuildMaterialProgram storeInst oracle self precommit_binding context
        nonce_store next) := by
  unfold reserveAndBuildMaterialProgram
  refine cps_bind_law_result H _ _ fun b => ?_
  cases b with
  | true => exact cps_bind_law_pure H _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    split_ifs
    · exact cps_bind_law_pure H _
    · exact cps_bind_law_pure H _
    · refine cps_bind_law_result H _ _ fun rsv => ?_
      cases rsv.1 with
      | false => exact cps_bind_law_pure H _
      | true =>
        simp only [ite_true]
        refine cps_bind_law_result H _ _ fun a =>
          cps_bind_law_comp H
            (fun {_} k => buildPoolV1MaskMaterialProgram _ oracle precommit_binding context a _ k) _
            (build_pool_v1_mask_material_bind_law H _ oracle precommit_binding context a _)
            (fun mres => by
              cases mres.1 with
              | Err e => exact cps_bind_law_pure H _
              | Ok val =>
                dsimp only
                cases mres.2.consumed with
                | false => exact cps_bind_law_pure H _
                | true =>
                  simp only [ite_true]
                  exact cps_bind_law_result H _ _ fun _ =>
                    cps_bind_law_result H _ _ fun _ =>
                    cps_bind_law_ask H _ _ fun _ =>
                    cps_bind_law_result H _ _ fun _ =>
                    cps_bind_law_result H _ _ fun _ =>
                    cps_bind_law_pure H _)

/-! ### Stage 3 `CpsBindLaw` -/

theorem source_qm31_bind_law (H : Hash) (self : Profile21SourceExpander Hash) :
    CpsBindLaw H (fun {_} next => sourceQM31Program self next) := by
  unfold sourceQM31Program
  refine cps_bind_law_comp H (fun {_} k => rejectSourceProgram 16 self k) _
    (reject_source_bind_law H 16 self) (fun p1 => by
      cases p1.1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok a =>
        dsimp only
        refine cps_bind_law_comp H (fun {_} k => rejectSourceProgram 16 p1.2 k) _
          (reject_source_bind_law H 16 p1.2) (fun p2 => by
            cases p2.1 with
            | Err e => exact cps_bind_law_pure H _
            | Ok b =>
              dsimp only
              refine cps_bind_law_comp H (fun {_} k => rejectSourceProgram 16 p2.2 k) _
                (reject_source_bind_law H 16 p2.2) (fun p3 => by
                  cases p3.1 with
                  | Err e => exact cps_bind_law_pure H _
                  | Ok c =>
                    dsimp only
                    refine cps_bind_law_comp H (fun {_} k => rejectSourceProgram 16 p3.2 k) _
                      (reject_source_bind_law H 16 p3.2) (fun p4 => by
                        cases p4.1 with
                        | Err e => exact cps_bind_law_pure H _
                        | Ok d => exact cps_bind_law_pure H _))))

theorem sample_values_bind_law (H : Hash) :
    ∀ (n : Nat) (self : Profile21SourceExpander Hash)
      (values : alloc.vec.Vec aspis_core.field.QM31),
      CpsBindLaw H (fun {_} next => sampleValuesProgram n self values next) := by
  intro n
  induction n with
  | zero =>
    intro self values
    exact cps_bind_law_pure H _
  | succ n ih =>
    intro self values
    unfold sampleValuesProgram
    refine cps_bind_law_comp H (fun {_} k => sourceQM31Program self k) _
      (source_qm31_bind_law H self) (fun pair => by
        cases pair.1 with
        | Err e => exact cps_bind_law_pure H _
        | Ok _ =>
          dsimp only
          exact cps_bind_law_result H _ _ fun appended => ih pair.2 appended)

theorem zero_factor_d_bind_law (H : Hash) (hash : Hash)
    (self : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (expected : U64) (masks : Array U16 64#usize) :
    CpsBindLaw H (fun {_} next => zeroFactorDProgram hash self context expected masks next) := by
  unfold zeroFactorDProgram
  refine cps_bind_law_result H _ _ fun r => ?_
  cases r with
  | Err e => exact cps_bind_law_pure H _
  | Ok _ =>
    dsimp only
    split_ifs
    · exact cps_bind_law_pure H _
    · refine cps_bind_law_comp H
        (fun {_} k => PTOP.R2L.privateBindingProgram self.precommit_binding context k) _
        (private_binding_bind_law H self.precommit_binding context)
        (fun _ =>
          cps_bind_law_result H _ _ fun _ =>
          cps_bind_law_ask H _ _ fun _ =>
          cps_bind_law_result H _ _ fun expander =>
          cps_bind_law_comp H
            (fun {_} k => sampleValuesProgram 1024 expander
              (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) k) _
            (sample_values_bind_law H 1024 expander _)
            (fun sres => by
              cases sres.1 with
              | Err e => exact cps_bind_law_pure H _
              | Ok _ =>
                exact cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _))

theorem zero_factor_d_with_digest_bind_law (H : Hash) (oracle : Hash)
    (self : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext) :
    CpsBindLaw H (fun {_} next => zeroFactorDWithDigestProgram oracle self context next) := by
  unfold zeroFactorDWithDigestProgram
  refine cps_bind_law_result H _ _ fun r =>
    cps_bind_law_result H _ _ fun r1 => ?_
  cases r1 with
  | Err e => exact cps_bind_law_pure H _
  | Ok val =>
    dsimp only
    exact zero_factor_d_bind_law H oracle self context
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 val

/-! ### Stage 4 (and Stage 8 tag 114) `CpsBindLaw` -/

theorem leaf_salt_bind_law (H : Hash) (self : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext) (tag : U8) (index : U32) :
    CpsBindLaw H (fun {_} next => PTOP.R2L.Gm.leafSaltProgram self context tag index next) := by
  unfold PTOP.R2L.Gm.leafSaltProgram
  refine cps_bind_law_result H _ _ fun checked => ?_
  cases checked with
  | Err e => exact cps_bind_law_pure H _
  | Ok _ =>
    dsimp only
    exact cps_bind_law_comp H
      (fun {_} k => PTOP.R2L.privateBindingProgram self.precommit_binding context k) _
      (private_binding_bind_law H self.precommit_binding context)
      (fun _ => cps_bind_law_result H _ _ fun _ =>
        cps_bind_law_ask H _ _ fun _ => cps_bind_law_pure H _)

theorem derive_private_salt_step_bind_law (H : Hash) (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext) (tag : U8) (index : U32)
    (salts : alloc.vec.Vec (Array U8 32#usize)) :
    CpsBindLaw H (fun {_} next => derivePrivateSaltStepProgram reserved context tag index salts next) := by
  unfold derivePrivateSaltStepProgram
  exact cps_bind_law_comp H
    (fun {_} k => PTOP.R2L.Gm.leafSaltProgram reserved context tag index k) _
    (leaf_salt_bind_law H reserved context tag index)
    (fun _ => cps_bind_law_result H _ _ fun r1 => by
      cases r1 with
      | Err e => exact cps_bind_law_pure H _
      | Ok _ =>
        dsimp only
        exact cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _)

theorem derive_private_salts_loop_bind_law (H : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext) (tag : U8) :
    ∀ (n : Nat) (index : Usize)
      (result : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error),
      CpsBindLaw H (fun {_} next => derivePrivateSaltsLoopProgram reserved context tag n index result next) := by
  intro n
  induction n with
  | zero =>
    intro index result
    exact cps_bind_law_pure H _
  | succ n ih =>
    intro index result
    cases result with
    | Err e => exact cps_bind_law_pure H _
    | Ok salts =>
      unfold derivePrivateSaltsLoopProgram
      exact cps_bind_law_comp H
        (fun {_} k => derivePrivateSaltStepProgram reserved context tag (UScalar.cast .U32 index) salts k) _
        (derive_private_salt_step_bind_law H reserved context tag (UScalar.cast .U32 index) salts)
        (fun result1 => ih (Usize.wrapping_add index 1#usize) result1)

theorem derive_private_salts_bind_law (H : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext) (tag : U8) :
    CpsBindLaw H (fun {_} next => derivePrivateSaltsProgram reserved context tag next) := by
  unfold derivePrivateSaltsProgram
  refine cps_bind_law_result H _ _ fun i =>
    cps_bind_law_result H _ _ fun p =>
    cps_bind_law_result H _ _ fun r1 => ?_
  cases r1 with
  | Err e => exact cps_bind_law_pure H _
  | Ok _ =>
    dsimp only
    exact cps_bind_law_comp H
      (fun {_} k => derivePrivateSaltsLoopProgram reserved context tag i.val 0#usize (.Ok p.2) k) _
      (derive_private_salts_loop_bind_law H reserved context tag i.val 0#usize (.Ok p.2))
      (fun _ => cps_bind_law_result H _ _ fun _ => cps_bind_law_pure H _)

#print axioms reserve_and_build_material_bind_law
#print axioms zero_factor_d_with_digest_bind_law
#print axioms derive_private_salts_bind_law

end PTOP.R2L.Glue
end
