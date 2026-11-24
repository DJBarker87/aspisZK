import AspisRRKS32Width
import AspisDigFrames

set_option autoImplicit false
namespace AspisRR.RoundKS32
open Aeneas Aeneas.Std AspisX1 AspisRefine
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS5 AspisRR.RoundKS6 AspisRR.RoundKS31

def nodeCall (left right : Slice U8) : DigCode DigestBytes :=
  .call (parts left right) (fun x => .done x)

theorem node_call (H : Oracle) (left right : Slice U8) (old : DigestBytes)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into () (parts left right) old =
      (nodeCall left right).run (dig H) ∧
    DigCode.trace H (nodeCall left right) =
      [[0x12] ++ left.val.map byteOf ++ [0xFF] ++ right.val.map byteOf] := by
  constructor
  · rw [runtime_parts H runtime]
    simp [nodeCall, DigCode.run, dig_into_total, dig, parts_flatten]
  · simp [nodeCall, DigCode.trace, DigCode.program, AspisV8R19.MemoizedProgramLaw.eval,
      parts_flatten]

#print axioms node_call
end AspisRR.RoundKS32
