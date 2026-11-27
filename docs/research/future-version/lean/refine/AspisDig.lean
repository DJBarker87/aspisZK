import AspisX1.Funs
import AspisV8R19.SourceDuplexStep

/-! Digest abstraction for the pinned verifier emission. RuntimeSha256Value is
an explicit contract, not an axiom and not discharged by this file. -/
set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

abbrev DigestBytes := Aeneas.Std.Array U8 32#usize
abbrev Parts := Slice (Slice U8)
abbrev Oracle := Bytes → State

def byteOf (b : U8) : AspisV8R19.DuplexFrames.Byte := ⟨b.val, b.bv.isLt⟩
def u8Of (b : AspisV8R19.DuplexFrames.Byte) : U8 := U8.ofNatCore b.val b.isLt

def bytesOf (s : State) : DigestBytes :=
  Aeneas.Std.Array.from (List.ofFn (fun i => u8Of (s i))) (by simp)

def flatten (parts : Parts) : Bytes :=
  parts.val.flatMap (fun p => p.val.map byteOf)

def dig (H : Oracle) : aspis_core.digest.Digest32 Unit := {
  coremarkerCopyInst := SolanaDigest.Insts.CoreMarkerCopy
  digest := fun _ parts => .ok (bytesOf (H (flatten parts)))
  digest_into := fun _ parts _ => .ok (bytesOf (H (flatten parts)))
}

theorem dig_total (H : Oracle) (parts : Parts) :
    (dig H).digest () parts = .ok (bytesOf (H (flatten parts))) := rfl

theorem dig_into_total (H : Oracle) (parts : Parts) (old : DigestBytes) :
    (dig H).digest_into () parts old = .ok (bytesOf (H (flatten parts))) := rfl

theorem dig_into_default (H : Oracle) (parts : Parts) (old : DigestBytes) :
    (dig H).digest_into () parts old =
      aspis_core.digest.Digest32.digest_into.default (dig H) () parts old := rfl

theorem dig_into_ignores_old (H : Oracle) (parts : Parts) (a b : DigestBytes) :
    (dig H).digest_into () parts a = (dig H).digest_into () parts b := rfl

/-- RuntimeSha256Value, ASPIS-TRUST-ROWS-20261112.md. Specialise H to the
model SHA-256 oracle when invoking the deployed-runtime trust row. No claim
that an arbitrary H satisfies this contract. -/
def SolanaDigestRealises (H : Oracle) : Prop :=
  ∀ (self : SolanaDigest) (parts : Parts),
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest self parts =
      .ok (bytesOf (H (flatten parts)))

#print axioms dig_total
#print axioms dig_into_total
#print axioms dig_into_default
#print axioms dig_into_ignores_old
end AspisRefine
