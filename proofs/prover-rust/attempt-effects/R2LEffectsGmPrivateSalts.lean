import R2LEffectsGmProofPrimitives
import R2LEffectsGmSourceD

noncomputable section
namespace PTOP.R2L.Gm
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PTOP.R2L
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Complete Program for `prover.derive_private_salts_loop`, preserving every repeated
`ExtraFrame.attemptBinding` + `ExtraFrame.salt` oracle read in index order and all errors. -/
def derivePrivateSaltsLoopProgram {A : Type}
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (tag : U8) :
    Nat → Usize →
    core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error →
    (core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error →
      Program Bytes State (Result A)) →
    Program Bytes State (Result A)
  | 0, _, result, next => next result
  | _ + 1, _, .Err e, next => next (.Err e)
  | n + 1, index, .Ok salts, next =>
    derivePrivateSaltStepProgram reserved context tag (UScalar.cast .U32 index) salts fun result1 =>
      derivePrivateSaltsLoopProgram reserved context tag n (Usize.wrapping_add index 1#usize)
        result1 next

theorem derive_private_salts_loop_source_program {A : Type} (oracle : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (tag : U8) (i : Usize) (n : Nat) :
    ∀ (index : Usize)
      (result : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error)
      (next : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error →
        Program Bytes State (Result A)),
      index.val + n = i.val →
      Aeneas.Std.bind
        (prover.derive_private_salts_loop oracleDigest i reserved context oracle tag result index)
        (fun out => (eval oracle (next out)).2) =
        (eval oracle (derivePrivateSaltsLoopProgram reserved context tag n index result next)).2 := by
  induction n with
  | zero =>
    intro index result next hn
    have hnot : ¬index < i := by change ¬index.val < i.val; omega
    unfold prover.derive_private_salts_loop derivePrivateSaltsLoopProgram
    rw [loop]
    dsimp only
    rw [show prover.derive_private_salts_loop.body oracleDigest i reserved context oracle tag
        result index = ok (ControlFlow.done result) by
      unfold prover.derive_private_salts_loop.body
      simp only [if_neg hnot]]
    simp only [bind_tc_eq, bind_ok]
  | succ n ih =>
    intro index result next hn
    have hlt : index < i := by change index.val < i.val; omega
    have hnxt := Material.advance_before_end index i hlt
    unfold prover.derive_private_salts_loop
    rw [loop]
    dsimp only
    cases result with
    | Err e =>
      rw [show prover.derive_private_salts_loop.body oracleDigest i reserved context oracle tag
          (.Err e) index = ok (ControlFlow.cont (.Err e, Usize.wrapping_add index 1#usize)) by
        unfold prover.derive_private_salts_loop.body
        simp only [if_pos hlt, lift, bind_tc_eq, bind_ok]]
      simp only [bind_tc_eq, bind_ok]
      exact (ih (Usize.wrapping_add index 1#usize) (.Err e) next (by rw [hnxt]; omega)).trans
        (by cases n <;> rfl)
    | Ok salts =>
      rw [show prover.derive_private_salts_loop.body oracleDigest i reserved context oracle tag
          (.Ok salts) index =
          Aeneas.Std.bind
            (prover.derive_private_salt_step oracleDigest reserved context oracle tag
              (UScalar.cast .U32 index) salts)
            (fun result1 => ok (ControlFlow.cont (result1, Usize.wrapping_add index 1#usize))) by
        unfold prover.derive_private_salts_loop.body
        simp only [if_pos hlt, lift, bind_tc_eq, bind_ok]]
      simp only [derivePrivateSaltsLoopProgram, bind_tc_eq, Std.bind_assoc]
      rw [← derive_private_salt_step_source_program oracle reserved context tag
        (UScalar.cast .U32 index) salts]
      apply effect_bind_congr
      intro result1
      simp only [bind_tc_eq, bind_ok]
      exact ih (Usize.wrapping_add index 1#usize) result1 next (by rw [hnxt]; omega)

/-- Complete Program for `prover.derive_private_salts`. -/
def derivePrivateSaltsProgram {A : Type}
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (tag : U8)
    (next : core.result.Result host_commitment.PrivateSalts verifier.Error →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  resultProgram aspis_core.r0.FIBRE_COUNT fun i =>
    resultProgram
      (alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array U8 32#usize)) i) fun p =>
      resultProgram
        (core.result.Result.map_err
          (prover.derive_private_salts.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError
            oracleDigest) p.1 ()) fun r1 =>
        match r1 with
        | .Err e => next (.Err e)
        | .Ok _ =>
          derivePrivateSaltsLoopProgram reserved context tag i.val 0#usize (.Ok p.2) fun result =>
            resultProgram
              (core.result.Result.map
                P.Insts.CoreOpsFunctionFnOnceTupleVecArrayU832PrivateSalts result
                host_commitment.PrivateSalts.new)
              next

theorem derive_private_salts_source_program {A : Type} (oracle : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (context : StateOnlyHidingContext)
    (tag : U8)
    (next : core.result.Result host_commitment.PrivateSalts verifier.Error →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind
      (prover.derive_private_salts oracleDigest reserved context oracle tag)
      (fun out => (eval oracle (next out)).2) =
      (eval oracle (derivePrivateSaltsProgram reserved context tag next)).2 := by
  unfold prover.derive_private_salts derivePrivateSaltsProgram
  simp only [result_program_eval, Std.bind_assoc]
  apply effect_bind_congr
  intro i
  apply effect_bind_congr
  rintro ⟨r, salts⟩
  refine (Std.bind_assoc _ _ _).trans ?_
  apply effect_bind_congr
  intro r1
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, Std.bind_assoc]
    rw [← derive_private_salts_loop_source_program oracle reserved context tag i i.val 0#usize
      (.Ok salts) _ (by simp)]
    apply effect_bind_congr
    intro result
    simp only [result_program_eval]

#print axioms derive_private_salts_loop_source_program
#print axioms derive_private_salts_source_program

end PTOP.R2L.Gm
end
