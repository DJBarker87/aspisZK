import R2LMaterialSeedAddresses
import R2LMaterialReserveBuild

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- The translated Result is an interaction tree. Its only visible effect
here is failure with an empty continuation, not another successful branch. -/
theorem native_result_cases {A : Type} (step : Result A) :
    (∃ value, step = ok value) ∨ (∃ error, step = fail error) ∨ step = div := by
  cases step with
  | ret value => exact Or.inl ⟨value,rfl⟩
  | div => exact Or.inr (Or.inr rfl)
  | vis effect tail =>
    cases effect with
    | fail error =>
      have empty : tail = PEmpty.elim := funext (fun value => nomatch value)
      subst tail
      exact Or.inr (Or.inl ⟨error,rfl⟩)

/-- Reify an oracle-free native step and keep a non-returning outcome verbatim.
This does not attempt to pattern-match through an interaction-tree encoding. -/
def nativeStep {A B : Type} (step : Result A)
    (next : A → Program Bytes State (Result B)) : Program Bytes State (Result B) :=
  if returned : ∃ value, step = ok value then next (Classical.choose returned)
  else .done (Aeneas.Std.bind step (fun _ => div))

theorem native_step_ok {A B : Type} (value : A)
    (next : A → Program Bytes State (Result B)) : nativeStep (ok value) next = next value := by
  unfold nativeStep
  rw [dif_pos ⟨value,rfl⟩]
  have eq := Classical.choose_spec (show ∃ x, (ok value : Result A) = ok x from ⟨value,rfl⟩)
  exact congrArg next (Result.ok_injective eq).symm

theorem native_step_eval {A B : Type} (step : Result A)
    (next : A → Program Bytes State (Result B)) (oracle : Hash) :
    (eval oracle (nativeStep step next)).2 =
      Aeneas.Std.bind step (fun value => (eval oracle (next value)).2) := by
  rcases native_result_cases step with ⟨value,h⟩ | ⟨error,h⟩ | h
  · rw [h,native_step_ok,bind_ok]
  · simp [nativeStep,h,eval]
  · simp [nativeStep,h,eval]

def privateBindingProgram {A : Type} (precommit : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (next : Array U8 32#usize → Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  nativeStep (aspis_core.state_only_hiding.StateOnlyHidingContext.encode context) fun encoded =>
    .ask (digestAddress (privateBindingParts precommit encoded)) fun answer => next (sourceState answer)

/-- Exact native binding call, including a failed encoder and an arbitrary
adaptive suffix. No source returningness or context-byte equality is assumed. -/
theorem private_binding_source_program {A : Type} (oracle : Hash)
    (precommit : Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (next : Array U8 32#usize → Program Bytes State (Result A)) :
    Aeneas.Std.bind (pool_v1_private_attempt_binding_with_digest oracleDigest oracle precommit context)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (privateBindingProgram precommit context next)).2 := by
  rw [private_binding]
  simp only [privateBindingProgram,native_step_eval,privateBindingParts,oracleDigest,
    bind_tc_eq,Std.bind_assoc,bind_ok,eval]

def finishReservedProgram {A : Type} (self : StateOnlyAttemptSecrets)
    (binding : Array U8 32#usize) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (next : ReservedStateOnlyAttemptSecrets → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  nativeStep (aspis_core.state_only_hiding.StateOnlyHidingContext.encode context) fun encoded =>
  nativeStep (zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
    (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
    self.field_mask_entropy) fun entropy =>
  .ask (digestAddress (sourceSeedParts binding encoded entropy)) fun answer =>
  nativeStep (zeroize.Zeroizing.new
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
    (sourceState answer)) fun sourceSeed =>
  nativeStep (zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
    (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
    self.field_mask_entropy) fun _ =>
  next ({mask_nonce := self.mask_nonce, precommit_binding := binding, reserved_context := context, leaf_salt_seed := self.leaf_salt_seed, source_mask_seed := sourceSeed} : ReservedStateOnlyAttemptSecrets)

/-- The seed hash occurs before seed construction and entropy zeroization.
Their failures remain after that occurrence, with no invented later reads. -/
theorem finish_reserved_source_program {A : Type} (oracle : Hash) (self : StateOnlyAttemptSecrets)
    (binding : Array U8 32#usize) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (next : ReservedStateOnlyAttemptSecrets → Program Bytes State (Result A)) :
    Aeneas.Std.bind (finishReserved oracleDigest self oracle binding context)
      (fun value => (eval oracle (next value)).2) =
      (eval oracle (finishReservedProgram self binding context next)).2 := by
  simp only [finishReserved,finishReservedProgram,native_step_eval,sourceSeedParts,oracleDigest,
    bind_tc_eq,Std.bind_assoc,bind_ok,eval]

def leafSaltProgram {A : Type} (self : ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (tag : U8) (index : U32)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) : Program Bytes State (Result A) :=
  nativeStep (ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context) fun checked =>
    match checked with
    | .Err error => next (.Err error)
    | .Ok _ => privateBindingProgram self.precommit_binding context fun binding =>
      nativeStep (zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        self.leaf_salt_seed) fun seed =>
      .ask (digestAddress (leafSaltParts binding self.mask_nonce tag index seed)) fun answer =>
        next (.Ok (sourceState answer))

/-- Whole emitted leaf-salt call under the explicit ideal digest. Validation,
seed access, Rust errors and every outer failure remain in order. -/
theorem leaf_salt_source_program {A : Type} (oracle : Hash) (self : ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (tag : U8) (index : U32)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    Aeneas.Std.bind (ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
      oracleDigest self oracle context tag index) (fun value => (eval oracle (next value)).2) =
      (eval oracle (leafSaltProgram self context tag index next)).2 := by
  rw [derive_leaf_salt]
  simp only [leafSalt,leafSaltProgram,native_step_eval,tryValue_match,bind_tc_eq,Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind (ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context))
  funext checked
  cases checked with
  | Err error => simp only [bind_ok]
  | Ok unit =>
    simp only [private_binding,privateBindingParts,privateBindingProgram,native_step_eval,leafSaltParts,oracleDigest,
      bind_tc_eq,Std.bind_assoc,bind_ok,eval]

/-- On exact source return/content facts, the program is exactly two asks.
The binding address is not memoized: every invocation contributes it again. -/
theorem leaf_salt_two_reads {A : Type} (self : ReservedStateOnlyAttemptSecrets)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (tag : U8) (index : U32)
    (encoded : Array U8 81#usize) (seed : Slice U8)
    (validated : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context self context = ok (.Ok ()))
    (encoding : aspis_core.state_only_hiding.StateOnlyHidingContext.encode context = ok encoded)
    (seedAccess : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.leaf_salt_seed = ok seed)
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    leafSaltProgram self context tag index next =
      .ask (digestAddress (privateBindingParts self.precommit_binding encoded)) fun binding =>
        .ask (digestAddress (leafSaltParts (sourceState binding) self.mask_nonce tag index seed))
          fun answer => next (.Ok (sourceState answer)) := by
  simp only [leafSaltProgram,validated,privateBindingProgram,encoding,seedAccess,native_step_ok]

#print axioms native_result_cases
#print axioms native_step_eval
#print axioms native_step_ok
#print axioms private_binding_source_program
#print axioms finish_reserved_source_program
#print axioms leaf_salt_source_program
#print axioms leaf_salt_two_reads
end PTOP.R2L.Material
end
