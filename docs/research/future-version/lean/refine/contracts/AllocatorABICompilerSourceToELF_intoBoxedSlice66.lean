import AspisX2.Funs

/-! Vec::into_boxed_slice, an instance of the adopted AllocatorABICompilerSourceToELF +
TrustedStd class (JOIN-STATEMENT-CENSUS-20261118, Pool member PM:21). On return,
the slice contains the vector's elements in order. Allocation failure is not excluded. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.AllocatorABICompilerSourceToELF.intoBoxedSlice66 : Prop :=
  ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T) (s : Slice T),
    alloc.vec.Vec.into_boxed_slice A v = .ok s → s.val = v.val

end AspisX2
