import R2LEffectsOracleReservations
import R2LCompilePublicShape

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Prelude
set_option autoImplicit false

/-- The byte modulus in the explicit digest interpretation is redundant for
an emitted U8. This is a carrier identity, not a serializer assumption. -/
theorem source_byte_model (b : U8) : sourceByte b = Compile.modelByte b := by
  apply Fin.ext
  change b.val % 256 = b.val
  apply Nat.mod_eq_of_lt
  have hb := b.hmax
  simpa using hb

/-- The source singleton-slice framing hashes precisely its byte vector. -/
theorem singleton_digest_address (bytes : alloc.vec.Vec U8) :
    digestAddress (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes])) =
      bytes.val.map Compile.modelByte := by
  simp only [digestAddress, Array.to_slice, Array.make_val, Slice.from_val,
    alloc.vec.Vec.deref, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.map_congr_left (fun b _ => source_byte_model b)

/-- Package 2's exact successful serialization identifies the address consumed
by the emitted digest callback with the privacy public input. -/
theorem source_public_digest_address (pub : r0.Public) (bytes : alloc.vec.Vec U8)
    (returned : r0.Public.public_bytes pub = ok (.Ok bytes)) :
    digestAddress (Array.to_slice (Array.make 1#usize [alloc.vec.Vec.deref bytes])) =
      (Compile.sourcePublic pub).pubBytes := by
  rw [singleton_digest_address, Compile.source_public_bytes pub bytes returned]

/-- Every reached statement digest is the model's public-byte oracle answer.
This implication needs neither serialization totality nor a fresh oracle read. -/
theorem statement_digest_model (pub : r0.Public) (oracle : Hash)
    (statement : Array U8 32#usize)
    (reached : SourceStatementDigest oracleDigest pub oracle statement) :
    statement = sourceState (oracle (Compile.sourcePublic pub).pubBytes) := by
  obtain ⟨bytes,returned,eq⟩ := (interpreted_statement_digest pub oracle statement).mp reached
  rw [source_public_digest_address pub bytes returned] at eq
  exact eq

end PTOP.R2L
end
