import R2LEffectsTimedPrefix
import R2LEffectsSourcePublic

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
set_option autoImplicit false

theorem timed_prelude_trace {A : Type} (pub : r0.Public) (variant : transport.Variant)
    (nonce : Array U8 32#usize) (badPublic : Result A)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A))
    (oracle : Hash) (bytes : alloc.vec.Vec U8) (tag : U8) (encoded : Array U8 81#usize)
    (serialized : r0.Public.public_bytes pub = ok (.Ok bytes))
    (tagged : transport.Variant.tag variant = ok tag)
    (encodedEq : StateOnlyHidingContext.encode
      (timedSourceContext (sourceState (oracle (digestAddress
        (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes]))))) nonce) = ok encoded) :
    let address := digestAddress (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes]))
    let bindingAddress := digestAddress (timedBindingParts bytes tag encoded)
    let context := timedSourceContext (sourceState (oracle address)) nonce
    let tail := eval oracle (next context (sourceState (oracle bindingAddress)))
    eval oracle (timedPreludeProgram pub variant nonce badPublic next) =
      ([(address,oracle address),(bindingAddress,oracle bindingAddress)] ++ tail.1,tail.2) := by
  simp only [timedPreludeProgram,serialized,result_program_ok,eval,tagged,encodedEq]
  rfl

theorem timed_prelude_public_error {A : Type} (pub : r0.Public) (variant : transport.Variant)
    (nonce : Array U8 32#usize) (badPublic : Result A)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A))
    (error : aspis_core.state_only_prefix.r0.Error)
    (serialized : r0.Public.public_bytes pub = ok (.Err error)) :
    timedPreludeProgram pub variant nonce badPublic next = .done badPublic := by
  simp only [timedPreludeProgram,serialized,result_program_ok]

theorem timed_prelude_serializer_nonreturn {A : Type} (pub : r0.Public) (variant : transport.Variant)
    (nonce : Array U8 32#usize) (badPublic : Result A)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A))
    (oracle : Hash) (notReturned : ¬ ∃ out, r0.Public.public_bytes pub = ok out) :
    (eval oracle (timedPreludeProgram pub variant nonce badPublic next)).1 = [] :=
  result_program_no_return _ _ oracle notReturned

theorem timed_prelude_encode_nonreturn {A : Type} (pub : r0.Public) (variant : transport.Variant)
    (nonce : Array U8 32#usize) (badPublic : Result A)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A))
    (oracle : Hash) (bytes : alloc.vec.Vec U8) (tag : U8)
    (serialized : r0.Public.public_bytes pub = ok (.Ok bytes))
    (tagged : transport.Variant.tag variant = ok tag)
    (notReturned : ¬ ∃ encoded, StateOnlyHidingContext.encode
      (timedSourceContext (sourceState (oracle (digestAddress
        (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes]))))) nonce) = ok encoded) :
    let address := digestAddress (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes]))
    (eval oracle (timedPreludeProgram pub variant nonce badPublic next)).1 = [(address,oracle address)] := by
  simp only [timedPreludeProgram,serialized,result_program_ok,eval,tagged]
  rw [result_program_no_return _ _ oracle notReturned]

theorem timed_prelude_model_first {A : Type} (payment : I3.Payment32)
    (compiled : I1.Compilation) (variant : transport.Variant)
    (nonce : Array U8 32#usize) (badPublic : Result A)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A))
    (oracle : Hash) (bytes : alloc.vec.Vec U8) (tag : U8) (encoded : Array U8 81#usize)
    (serialized : r0.Public.public_bytes (I3.publicOf32 payment compiled) = ok (.Ok bytes))
    (tagged : transport.Variant.tag variant = ok tag)
    (encodedEq : StateOnlyHidingContext.encode
      (timedSourceContext (sourceState (oracle (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes))
        nonce) = ok encoded) :
    let address := (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes
    let bindingAddress := digestAddress (timedBindingParts bytes tag encoded)
    let context := timedSourceContext (sourceState (oracle address)) nonce
    let tail := eval oracle (next context (sourceState (oracle bindingAddress)))
    eval oracle (timedPreludeProgram (I3.publicOf32 payment compiled) variant nonce badPublic next) =
      ([(address,oracle address),(bindingAddress,oracle bindingAddress)] ++ tail.1,tail.2) := by
  have addressEq := source_public_digest_address _ bytes serialized
  have encodedSource : StateOnlyHidingContext.encode
      (timedSourceContext (sourceState (oracle (digestAddress
        (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes]))))) nonce) = ok encoded := by
    rw [addressEq]
    exact encodedEq
  have trace := timed_prelude_trace (I3.publicOf32 payment compiled) variant nonce badPublic next
    oracle bytes tag encoded serialized tagged encodedSource
  dsimp only at trace ⊢
  rw [addressEq] at trace
  exact trace

end PTOP.R2L
end
