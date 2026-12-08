import R2LGlueStage4SaltsOk
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Exits

/-!
# Stage 4 Private Salts Pointwise Value Equality

Strengthens `R2LGlueStage4SaltsOk` to record the exact pointwise value of every derived private
salt: `ps.val.length = 2 ^ 18` and for all `u < 2 ^ 18`,
`ps.val[u]! = sourceState (answer H (saltFrame H ctx seed (sourceByte tag) u))`,
directly discharging `c1_salts_len`, `c1_salts_eq`, `c2_salts_len`, `c2_salts_eq` of
`PTOP.R2L.S57.Stage5EntryRelation`.
-/

private abbrev SaltWord32 := Aeneas.Std.Array U8 32#usize

/-- Stage 4 salt loop totality + exact read list + exact list value. -/
theorem stage4_salts_loop_values {A : Type} (_platform : I1.PlatformWord64) (H : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : Context)
    (tag : U8) (seed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState seed)))
    (n : Nat) :
    ∀ (index : Usize) (salts : alloc.vec.Vec SaltWord32)
      (next : core.result.Result (alloc.vec.Vec SaltWord32) verifier.Error →
        Program Bytes State (Result A)),
      index.val + n ≤ 2 ^ 18 →
      salts.val.length + n ≤ 2 ^ 18 →
      ∃ saltsF : alloc.vec.Vec SaltWord32,
        saltsF.val = salts.val ++ (List.range' index.val n).map (fun i =>
          sourceState (answer H (saltFrame H ctx seed (sourceByte tag) i))) ∧
        eval H (derivePrivateSaltsLoopProgram reserved
          (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
          tag n index (.Ok salts) next) =
          let p := eval H (next (.Ok saltsF))
          ((eval H (saltsCode ctx seed (sourceByte tag) (List.range' index.val n))).1 ++ p.1, p.2) := by
  induction n with
  | zero =>
    intro index salts next _ _
    exact ⟨salts, by simp, by simp [derivePrivateSaltsLoopProgram, saltsCode, eval]⟩
  | succ m ih =>
    intro index salts next hidx hlen
    have hcast : (UScalar.cast .U32 index).val = index.val := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by change index.val < 2 ^ 32; omega)
    have hlt : salts.val.length < Usize.max := by
      have hm := PlatformWord.usize_max_ge
      omega
    obtain ⟨salts1, hpush_eq, hval1⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec salts
      (sourceState (answer H (saltFrame H ctx seed (sourceByte tag) (UScalar.cast .U32 index).val))) hlt)
    have hlen1 : salts1.val.length = salts.val.length + 1 := by simp [hval1]
    have hstep : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      PlatformWord.usize_wrapping_add_one index (by omega)
    obtain ⟨saltsF, hvalF, hevF⟩ :=
      ih (Std.Usize.wrapping_add index 1#usize) salts1 next (by omega) (by omega)
    refine ⟨saltsF, ?_, ?_⟩
    · simp [hvalF, hval1, hcast, hstep, List.range'_succ]
    · unfold derivePrivateSaltsLoopProgram derivePrivateSaltStepProgram
      rw [stage4_leaf_salt_eval_eq H reserved ctx tag (UScalar.cast .U32 index) seed hbind hnonce hval hseed]
      simp only [core.result.Result.map_err, result_program_ok, hpush_eq]
      rw [hevF, hstep, hcast, saltsCode_eval, saltsCode_eval]
      simp [List.range'_succ, reads, List.append_assoc]

/-- Stage 4 `derivePrivateSaltsProgram` totality + exact pointwise salt values:
returns `ps : PrivateSalts` with `ps.val.length = 2 ^ 18` and
`∀ u < 2 ^ 18, ps.val[u]! = sourceState (answer H (saltFrame H ctx seed (sourceByte tag) u))`. -/
theorem stage4_derive_private_salts_values {A : Type} (platform : I1.PlatformWord64) (H : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : Context)
    (tag : U8) (seed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState seed)))
    (halloc : ∃ v : alloc.vec.Vec (Array U8 32#usize),
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize = ok (.Ok (), v) ∧
      v.val = [])
    (next : core.result.Result host_commitment.PrivateSalts verifier.Error →
      Program Bytes State (Result A)) :
    ∃ ps : host_commitment.PrivateSalts,
      ps.val.length = 2 ^ 18 ∧
      (∀ u, u < 2 ^ 18 →
        ps.val[u]! = sourceState (answer H (saltFrame H ctx seed (sourceByte tag) u))) ∧
      eval H (derivePrivateSaltsProgram reserved
        (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) tag next) =
        let p := eval H (next (.Ok ps))
        ((eval H (saltsCode ctx seed (sourceByte tag) (List.range (2 ^ 18)))).1 ++ p.1, p.2) := by
  have hfc : aspis_core.r0.FIBRE_COUNT = ok 262144#usize := by
    unfold aspis_core.r0.FIBRE_COUNT
    exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 18#i32
      (by decide) (by decide) (by decide) 262144#usize (by decide)
  obtain ⟨v0, hv0, hv0_empty⟩ := halloc
  have hfc_val : (262144#usize).val = 2 ^ 18 := rfl
  obtain ⟨saltsF, hvalF, hevF⟩ :=
    stage4_salts_loop_values platform H reserved ctx tag seed hbind hnonce hval hseed
      (2 ^ 18) 0#usize v0
      (fun result => resultProgram
        (core.result.Result.map P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts
          result host_commitment.PrivateSalts.new) next)
      (by simp) (by simp [hv0_empty])
  have hvalF' : saltsF.val = (List.range (2 ^ 18)).map (fun i =>
      sourceState (answer H (saltFrame H ctx seed (sourceByte tag) i))) := by
    rw [hvalF, hv0_empty, List.nil_append, show List.range' (0#usize).val (2 ^ 18) = List.range (2 ^ 18) by
      simp [List.range_eq_range']]
  refine ⟨saltsF, ?_, ?_, ?_⟩
  · rw [hvalF', List.length_map, List.length_range]
  · intro u hu
    have hlu : u < saltsF.val.length := by rw [hvalF', List.length_map, List.length_range]; exact hu
    rw [getElem!_pos saltsF.val u hlu]
    simp [hvalF', hu]
  · unfold derivePrivateSaltsProgram
    rw [hfc, result_program_ok, hv0, result_program_ok]
    simp only [core.result.Result.map_err, result_program_ok, hfc_val]
    rw [hevF]
    dsimp only
    have hps_eq : host_commitment.PrivateSalts.new saltsF = ok saltsF := rfl
    have hmap : core.result.Result.map
        P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts
        (.Ok saltsF : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error)
        host_commitment.PrivateSalts.new =
        ok (.Ok saltsF : core.result.Result host_commitment.PrivateSalts verifier.Error) := by
      simp [core.result.Result.map,
        P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts.call_once, hps_eq]
    rw [hmap, result_program_ok]
    rw [show List.range' (0#usize).val (2 ^ 18) = List.range (2 ^ 18) by
      simp [List.range_eq_range']]

#print axioms stage4_salts_loop_values
#print axioms stage4_derive_private_salts_values

end PTOP.R2L.Glue
