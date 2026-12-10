import CpRowsDigest

/-!
# E2EDigestPin (e2ef16g, seventh pass)

`DigestAgree HostSha256 (dig H) () ()` is equivalent to `HostHashvIsOracle H` (CpRowsDigest).  Here: two oracles that both satisfy
it agree on every input of at most `Usize.max` bytes.  So the completeness conclusion that mentions `DigestAgree` speaks about
(at most) one oracle on the inputs a Rust slice can hold; a probability bound over all oracles cannot select it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AspisE2E.DigestPin

open Aeneas Aeneas.Std Result CpLink.VerifyBridge

theorem byteOf_u8Of (b : AspisV8R19.DuplexFrames.Byte) : AspisRefine.byteOf (AspisRefine.u8Of b) = b := by
  apply Fin.ext
  simp [AspisRefine.byteOf, AspisRefine.u8Of]

theorem u8Of_inj {a b : AspisV8R19.DuplexFrames.Byte} (h : AspisRefine.u8Of a = AspisRefine.u8Of b) : a = b := by
  rw [← byteOf_u8Of a, ← byteOf_u8Of b, h]

theorem bytesOf_inj {s t : AspisV8R19.SourceDuplexStep.State} (h : AspisRefine.bytesOf s = AspisRefine.bytesOf t) :
    s = t := by
  have hv := congrArg Aeneas.Std.Array.val h
  simp only [AspisRefine.bytesOf, Aeneas.Std.Array.from_val] at hv
  have := List.ofFn_injective hv
  funext i
  exact u8Of_inj (congrFun this i)

theorem hostHashvIsOracle_unique (H1 H2 : AspisRefine.Oracle)
    (h1 : CpRows.HostHashvIsOracle H1) (h2 : CpRows.HostHashvIsOracle H2)
    (bs : AspisV8R19.DuplexFrames.Bytes) (hl : bs.length ≤ Usize.max) : H1 bs = H2 bs := by
  let sl : Slice U8 := Slice.from (bs.map AspisRefine.u8Of) (by simpa using hl)
  let parts : Slice (Slice U8) := Slice.from [sl] (by simp [Usize.max]; scalar_tac)
  have hf : AspisRefine.flatten parts = bs := by
    simp [parts, sl, AspisRefine.flatten, Slice.from_val, List.map_map, Function.comp_def, byteOf_u8Of]
  have e1 := h1 parts
  have e2 := h2 parts
  rw [hf] at e1 e2
  rw [e1] at e2
  have := Result.ok_injective e2
  exact bytesOf_inj this

#print axioms hostHashvIsOracle_unique

end AspisE2E.DigestPin
end
