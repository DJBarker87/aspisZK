import R2LEffectsNonce

/- Explicit ideal interpretation of the emitted Digest32 trait. No HostSha256
or OS equivalence is asserted. Occurrence traces retain repeated reads. -/
noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Explicit byte conversion; scalar bounds make the modulus redundant. -/
def sourceByte (b : U8) : AspisV8R19.DuplexFrames.Byte :=
  ⟨b.val % 256, Nat.mod_lt _ (by decide)⟩

def digestAddress (parts : Slice (Slice U8)) : Bytes :=
  parts.val.flatMap (fun part => part.val.map sourceByte)

def sourceState (s : State) : Array U8 32#usize :=
  Array.make 32#usize (List.ofFn (fun i : Fin 32 => U8.ofNatCore (s i).val (s i).isLt)) (by simp)

def oracleDigest : aspis_core.digest.Digest32 Hash where
  coremarkerCopyInst := { cloneInst := { clone := fun oracle => ok oracle } }
  digest oracle parts := ok (sourceState (oracle (digestAddress parts)))
  digest_into oracle parts _ := ok (sourceState (oracle (digestAddress parts)))

/-- A single actual interpreted callback has one oracle occurrence. -/
def digestRead (parts : Slice (Slice U8)) : Program Bytes State (Array U8 32#usize) :=
  .ask (digestAddress parts) (fun answer => .done (sourceState answer))

theorem oracle_digest_result (oracle : Hash) (parts : Slice (Slice U8)) :
    oracleDigest.digest oracle parts = ok (eval oracle (digestRead parts)).2 := rfl

theorem oracle_digest_into_result (oracle : Hash) (parts : Slice (Slice U8))
    (out : Array U8 32#usize) :
    oracleDigest.digest_into oracle parts out = ok (eval oracle (digestRead parts)).2 := rfl

theorem digest_read_occurrence (oracle : Hash) (parts : Slice (Slice U8)) :
    (eval oracle (digestRead parts)).1 =
      [(digestAddress parts, oracle (digestAddress parts))] := rfl

/-- Duplicate addresses remain two separate occurrences, even with identical
answers; this is the required direction for the native observer's trace. -/
theorem duplicate_digest_occurrences (oracle : Hash) (parts : Slice (Slice U8)) :
    (eval oracle (AspisV8R19.OracleProgramOps.bind (digestRead parts)
      (fun _ => digestRead parts))).1 =
      [(digestAddress parts, oracle (digestAddress parts)),
       (digestAddress parts, oracle (digestAddress parts))] := rfl

#print axioms oracle_digest_result
#print axioms oracle_digest_into_result
#print axioms digest_read_occurrence
#print axioms duplicate_digest_occurrences
end PTOP.R2L
end
