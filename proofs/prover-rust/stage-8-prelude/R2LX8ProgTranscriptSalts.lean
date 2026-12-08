import PlatformWord
import R2LX8Samplers
import R2LX8WeightsMaterialize
import R2LEffectsGmProofPrimitives
import R2LEffectsGmPrivateSalts

/-!
# Stage 8 `Program` Exits: Transcript & Private Salts (Exits #3, #4, #9, #12, #16, #21)

Proves totality and output-length invariants for:
- Exit #3 (`ht0_ok`): `transcriptNewProgram`
- Exits #4 (`ht1_ok`), #9 (`ht2_ok`), #12 (`ht3_ok`), #21 (`ht4_ok`): `transcriptScalarProgram`
- Exit #16 (`hsalts72_ok`): `derivePrivateSaltsProgram` (`val3.val.length = 262144`)
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L PTOP.R2L.Gm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem eval_resultProgram_ok_x8 {A B : Type} (H : Hash) {r : Result A} {a : A}
    (hr : r = ok a) (k : A → Program Bytes State (Result B)) :
    (eval H (resultProgram r k)).2 = (eval H (k a)).2 := by
  unfold resultProgram
  subst hr
  have hex : ∃ a_1, ok a = ok a_1 := ⟨a, rfl⟩
  simp only [dif_pos hex]
  have hch : Classical.choose hex = a := Result.ok_injective (Classical.choose_spec hex).symm
  rw [hch]

theorem eval_ask_snd_x8 {B : Type} (H : Hash) (a : Bytes)
    (k : State → Program Bytes State (Result B)) :
    (eval H (.ask a k)).2 = (eval H (k (H a))).2 := rfl

theorem vec_push_val_x8 {T : Type} (_platform : I1.PlatformWord64)
    (v : alloc.vec.Vec T) (x : T) (hbound : v.val.length < 2 ^ 32 - 1)
    {v1 : alloc.vec.Vec T} (hpush : alloc.vec.Vec.push v x = ok v1) :
    v1.val = v.val ++ [x] := by
  have hu32 : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits, UScalarTy.numBits]
  have hcond : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    left
    omega
  unfold alloc.vec.Vec.push at hpush
  simp only [hcond, ↓reduceDIte] at hpush
  have hinj := Result.ok_injective hpush
  rw [← hinj]
  simp only [alloc.vec.Vec.from_val, List.concat_eq_append]

/-! ## 1. Exit #3 (`ht0_ok`): `transcriptNewProgram` -/

/-- Exit #3 (`ht0_ok`): `transcriptNewProgram H semState .S2` always succeeds with `ok t0`. -/
theorem transcript_new_program_s2_total (H : Hash) (semState : Array U8 32#usize) :
    ∃ t0, (eval H (transcriptNewProgram H semState .S2 (fun t0 => .done (ok t0)))).2 = ok t0 := by
  have htag : ∃ tag, transport.Variant.tag .S2 = ok tag := by
    unfold transport.Variant.tag; exact ⟨_, rfl⟩
  obtain ⟨tag, htag⟩ := htag
  unfold transcriptNewProgram
  rw [eval_resultProgram_ok_x8 H htag]
  exact ⟨_, rfl⟩

/-! ## 2. Exits #4, #9, #12, #21: `transcriptScalarProgram` -/

/-- Exits #4 (`ht1_ok`), #9 (`ht2_ok`), #12 (`ht3_ok`), #21 (`ht4_ok`):
`transcriptScalarProgram` always succeeds with `ok p` for both `nonzero = true` and `false`. -/
theorem transcript_scalar_program_total (platform : I1.PlatformWord64)
    (H : Hash) (tr : transcript.Transcript Hash) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    ∃ p, (eval H (transcriptScalarProgram tr row payload nonzero (fun p => .done (ok p)))).2 = ok p := by
  unfold transcriptScalarProgram transcriptBlockProgram
  simp only [eval]
  cases nonzero with
  | true =>
    obtain ⟨w, hw⟩ := gamma_sample_total platform _
    simp only [↓reduceIte]
    rw [eval_resultProgram_ok_x8 H hw]
    exact ⟨_, rfl⟩
  | false =>
    obtain ⟨w, hw⟩ := ordinary_sample_total platform _
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_resultProgram_ok_x8 H hw]
    exact ⟨_, rfl⟩

/-! ## 3. Exit #16 (`hsalts72_ok`): `derivePrivateSaltsProgram` -/

private theorem derive_private_salts_loop_program_total (platform : I1.PlatformWord64)
    (H : Hash)
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (hctx : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
      reserved ctx = ok (.Ok ()))
    (hseed : ∃ seed, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok seed)
    (tag : U8) :
    ∀ (n : Nat) (index : Usize) (salts : alloc.vec.Vec (Array U8 32#usize)),
      salts.val.length + n ≤ 262144 →
      ∃ out : host_commitment.PrivateSalts,
        (eval H (derivePrivateSaltsLoopProgram reserved ctx tag n index (.Ok salts)
          (fun r => resultProgram
            (core.result.Result.map
              P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts r
              host_commitment.PrivateSalts.new)
            (fun r' => .done (ok r'))))).2 = ok (.Ok out) ∧
        out.val.length = salts.val.length + n := by
  intro n
  induction n with
  | zero =>
    intro index salts _
    have hmap : core.result.Result.map
        P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts
        (core.result.Result.Ok salts : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error)
        host_commitment.PrivateSalts.new = ok (.Ok salts) := by
      simp [core.result.Result.map, P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts,
        P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts.call_once,
        host_commitment.PrivateSalts.new]
    unfold derivePrivateSaltsLoopProgram
    rw [eval_resultProgram_ok_x8 H hmap]
    exact ⟨salts, rfl, by omega⟩
  | succ m ih =>
    intro index salts hbound
    obtain ⟨seed, hseed_eq⟩ := hseed
    unfold derivePrivateSaltsLoopProgram derivePrivateSaltStepProgram leafSaltProgram privateBindingProgram
    rw [eval_resultProgram_ok_x8 H hctx]
    dsimp only
    rw [eval_resultProgram_ok_x8 H (context_encode_source ctx)]
    rw [eval_ask_snd_x8]
    rw [eval_resultProgram_ok_x8 H hseed_eq]
    rw [eval_ask_snd_x8]
    have hme : ∀ a : Array U8 32#usize, core.result.Result.map_err
        (prover.derive_private_salt_step.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
          oracleDigest)
        (core.result.Result.Ok a : core.result.Result (Array U8 32#usize) aspis_prover.state_only_hiding.StateOnlyMaskBuildError)
        () = ok (.Ok a) := fun _ => rfl
    rw [eval_resultProgram_ok_x8 H (hme _)]
    obtain ⟨salts1, hpush, hlen1⟩ := vec_push_ok_x8 platform salts _ (by omega)
    rw [eval_resultProgram_ok_x8 H hpush]
    obtain ⟨out, hout, hout_len⟩ := ih (Usize.wrapping_add index 1#usize) salts1 (by omega)
    exact ⟨out, hout, by omega⟩

/-- Exit #16 (`hsalts72_ok`): `derivePrivateSaltsProgram reserved ctx 114#u8` returns
`ok (.Ok val3)` with `val3.val.length = 262144`. -/
theorem derive_private_salts_program_total (platform : I1.PlatformWord64)
    (H : Hash)
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (hctx : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
      reserved ctx = ok (.Ok ()))
    (hseed : ∃ seed, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok seed)
    (htry : ∃ out : alloc.vec.Vec (Array U8 32#usize),
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize =
        ok (core.result.Result.Ok (), out) ∧ out.val = []) :
    ∃ val3 : host_commitment.PrivateSalts,
      (eval H (derivePrivateSaltsProgram reserved ctx 114#u8 (fun r => .done (ok r)))).2 =
        ok (.Ok val3) ∧
      val3.val.length = 262144 := by
  have h262144 : (262144#usize).val = 262144 := rfl
  have hfc : aspis_core.r0.FIBRE_COUNT = ok 262144#usize := by
    unfold aspis_core.r0.FIBRE_COUNT
    exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 18#i32
      (by decide) (by decide) (by decide) 262144#usize (by decide)
  obtain ⟨out0, hres, hout0_nil⟩ := htry
  unfold derivePrivateSaltsProgram
  rw [eval_resultProgram_ok_x8 H hfc]
  rw [eval_resultProgram_ok_x8 H hres]
  have hme : core.result.Result.map_err
      (prover.derive_private_salts.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError
        oracleDigest)
      (core.result.Result.Ok () : core.result.Result Unit alloc.collections.TryReserveError)
      () = ok (.Ok ()) := rfl
  rw [eval_resultProgram_ok_x8 H hme]
  obtain ⟨val3, hval3, hval3_len⟩ := derive_private_salts_loop_program_total platform H
    reserved ctx hctx hseed 114#u8 (262144#usize).val 0#usize out0
    (by rw [hout0_nil, h262144]; simp)
  exact ⟨val3, hval3, by rw [hval3_len, hout0_nil, h262144]; simp⟩

#print axioms transcript_new_program_s2_total
#print axioms transcript_scalar_program_total
#print axioms derive_private_salts_program_total

end PTOP.R2L.X8
end
