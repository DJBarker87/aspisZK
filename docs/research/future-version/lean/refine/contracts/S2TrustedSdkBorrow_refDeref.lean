import AspisX1.Funs

/-! S2TrustedSdkBorrow, core::cell::Ref Deref::deref, verifier map at research
3dbb6b35d88. A valid shared guard dereferences to its borrowed value.
Pinned Rust toolchain source: library/core/src/cell.rs, Deref for Ref<T>,
returns unsafe { self.value.as_ref() }; validity is supplied by RefCell's guard.
`refBytes` interprets that opaque guard, without asserting any Aspis property.
-/
namespace AspisX1
open Aeneas Aeneas.Std

def _root_.AspisContracts.S2TrustedSdkBorrow.refDeref
    (refBytes : core.cell.Ref (Slice U8) → Slice U8) : Prop :=
  ∀ r, core.cell.Ref.Insts.CoreOpsDerefDeref.deref r = .ok (refBytes r)
end AspisX1
