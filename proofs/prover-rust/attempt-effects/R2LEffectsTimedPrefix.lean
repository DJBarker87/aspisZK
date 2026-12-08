import R2LEffectsOracleLift

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- The literal domain in the emitted timed wrapper. -/
def timedBindingDomain : Array U8 30#usize :=
  Array.make 30#usize [85#u8,78#u8,80#u8,82#u8,79#u8,86#u8,69#u8,68#u8,58#u8,82#u8,
    49#u8,58#u8,80#u8,51#u8,58#u8,80#u8,82#u8,73#u8,86#u8,65#u8,
    84#u8,69#u8,45#u8,65#u8,84#u8,84#u8,69#u8,77#u8,80#u8,84#u8]

def timedSourceContext (statement nonce : Array U8 32#usize) : StateOnlyHidingContext :=
  { statement_digest := statement, mask_nonce := nonce,
    mask_layout_fingerprint := PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1,
    layout_factor_fingerprint := PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 }

def timedBindingParts (bytes : alloc.vec.Vec U8) (tag : U8) (encoded : Array U8 81#usize) :
    Slice (Slice U8) :=
  Array.to_slice (Array.make 4#usize [Array.to_slice timedBindingDomain,alloc.vec.Vec.deref bytes,
    Array.to_slice (Array.make 1#usize [tag]),Array.to_slice encoded])

/-- Exactly the two hash sites of the timed wrapper, with an explicit residual
program for the attempt suffix. Context/tag errors and serializer errors remain
in their original order; the suffix is not silently declared oracle-free. -/
def timedPreludeProgram {A : Type} (pub : r0.Public) (variant : transport.Variant)
    (nonce : Array U8 32#usize) (badPublic : Result A)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  resultProgram (r0.Public.public_bytes pub) fun serialized =>
    match serialized with
    | .Err _ => .done badPublic
    | .Ok bytes =>
      .ask (digestAddress (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes]))) fun statement =>
        let context := timedSourceContext (sourceState statement) nonce
        resultProgram (transport.Variant.tag variant) fun tag =>
          resultProgram (StateOnlyHidingContext.encode context) fun encoded =>
            .ask (digestAddress (timedBindingParts bytes tag encoded)) fun binding =>
              next context (sourceState binding)

/-- Full raw-result equality with the emitted timed wrapper. Only the prefix is
reified here: its residual leaf is the original emitted attempt computation.
This equality alone is not an occurrence-trace theorem for that suffix. -/
theorem timed_prelude_source {S C : Type}
    (storeInst : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C) (pub : r0.Public) (compiled : I1.Compilation)
    (variant : transport.Variant) (oracle : Hash) (secret : StateOnlyAttemptSecrets)
    (store : S) (check : C) :
    prover.prove_masked_attempt_timed_with_digest oracleDigest storeInst checkInst
      pub compiled variant oracle secret store check =
    (eval oracle (timedPreludeProgram pub variant secret.mask_nonce
      (ok (.Err verifier.Error.Semantic,store,check))
      (fun context binding => .done (prover.prove_masked_with_attempt oracleDigest checkInst storeInst
        pub compiled variant oracle context binding secret store check)))).2 := by
  unfold prover.prove_masked_attempt_timed_with_digest timedPreludeProgram
  rw [result_program_eval]
  apply effect_bind_congr
  intro serialized
  cases serialized with
  | Err error =>
      simp only [core.result.Result.map_err,
        prover.prove_masked_attempt_timed_with_digest.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
        prover.prove_masked_attempt_timed_with_digest.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,bind_tc_eq,bind_ok,eval]
  | Ok bytes =>
      simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_eq,bind_ok,lift,oracleDigest,StateOnlyAttemptSecrets.impl.mask_nonce,
        StateOnlyHidingContext.pool_v1_pair_forest_v1,eval,result_program_eval]
      rfl

end PTOP.R2L
end
