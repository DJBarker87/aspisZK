import R2LEffectsContextModel
import R2LEffectsTimedPrefixTrace

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
set_option autoImplicit false

def modelPreludeProgram {A : Type} (pub : AspisRR.Public) (nonce : State)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A)) :
    Program Bytes State (Result A) :=
  .ask (ExtraFrame.statement pub.pubBytes).address fun statement =>
    .ask (ExtraFrame.precommit pub.pubBytes 2 statement nonce).address fun binding =>
      next (timedSourceContext (sourceState statement) (sourceState nonce)) (sourceState binding)

theorem timed_prelude_model_program {A : Type} (pub : r0.Public) (nonce : State)
    (badPublic : Result A)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A))
    (publicBytes : alloc.vec.Vec U8)
    (serialized : r0.Public.public_bytes pub = ok (.Ok publicBytes)) :
    timedPreludeProgram pub .S2 (sourceState nonce) badPublic next =
      modelPreludeProgram (Compile.sourcePublic pub) nonce next := by
  simp only [timedPreludeProgram,serialized,result_program_ok,transport.Variant.tag,
    context_encode_source,modelPreludeProgram,ExtraFrame.address]
  rw [source_public_digest_address pub publicBytes serialized]
  congr 1
  funext statement
  rw [source_precommit_address pub publicBytes 2#u8 statement nonce serialized]
  rfl

theorem compiled_prelude_model_program {A : Type} (payment : I3.Payment32)
    (compiled : I1.Compilation) (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled) (nonce : State) (badPublic : Result A)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A)) :
    timedPreludeProgram (I3.publicOf32 payment compiled) .S2 (sourceState nonce) badPublic next =
      modelPreludeProgram (Compile.sourcePublic (I3.publicOf32 payment compiled)) nonce next := by
  obtain ⟨bytes,serialized⟩ := Compile.compile_public_bytes_returns platform
    payment compiled returned
  exact timed_prelude_model_program _ nonce badPublic next bytes serialized

theorem compiled_timed_model_prefix {S C : Type}
    (storeInst : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64) (returned : I3.CompileReturn32 payment compiled)
    (oracle : Hash) (secret : StateOnlyAttemptSecrets) (nonce : State)
    (nonceEq : secret.mask_nonce = sourceState nonce) (store : S) (check : C) :
    prover.prove_masked_attempt_timed_with_digest oracleDigest storeInst checkInst
      (I3.publicOf32 payment compiled) compiled .S2 oracle secret store check =
    (eval oracle (modelPreludeProgram (Compile.sourcePublic (I3.publicOf32 payment compiled)) nonce
      (fun context binding => .done (prover.prove_masked_with_attempt oracleDigest checkInst storeInst
        (I3.publicOf32 payment compiled) compiled .S2 oracle context binding secret store check)))).2 := by
  rw [timed_prelude_source,nonceEq,compiled_prelude_model_program payment compiled platform returned]

end PTOP.R2L
end
