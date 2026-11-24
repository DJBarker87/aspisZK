import AspisX2.Funs

/-! Boxed-slice conversion, an instance of the adopted AllocatorABICompilerSourceToELF +
TrustedStd class (JOIN-STATEMENT-CENSUS-20261118, Pool member PM:20). The emitted
carrier represents elements, not allocation identity. The Rust contract also preserves
allocation identity on success and returns the original box on failure. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.AllocatorABICompilerSourceToELF.boxTryFrom66 : Prop :=
  ∀ {T : Type} (n : Usize) (s : Slice T),
    (s.val.length = n.val → ∃ a : Array T n,
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from n s = .ok (.Ok a) ∧ a.val = s.val) ∧
    (s.val.length ≠ n.val →
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from n s = .ok (.Err s))

end AspisX2
