import Fix32RelExhibit
import Fix32WrapTheorem

/-!
# Audit33Check — Compiled Witnesses for Audit 33 (`gm-audit33`)

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section
namespace Audit33

open Aeneas Aeneas.Std Result ProverAspis
open PTOP.R2L.Fix32

/-- Witness carrier `Bool` where the static handle is `true` and an uninitialized/invalid handle
`false` panics, while `true` obeys Rust's exact `Ordering` panic matrix (and `fetch_add` returns
`u32::MAX` to exercise wrapping overflow in `wrapping_add 1`). -/
def partialHandleLoad (a : Bool) : WrapAspis.core.sync.atomic.Ordering → Result Std.U32
  | .Relaxed | .Acquire | .SeqCst => if a then ok 0#u32 else fail .panic
  | .Release | .AcqRel => fail .panic

def partialHandleStore (a : Bool) (_ : Std.U32) : WrapAspis.core.sync.atomic.Ordering → Result Unit
  | .Relaxed | .Release | .SeqCst => if a then ok () else fail .panic
  | .Acquire | .AcqRel => fail .panic

def partialHandleFetchAdd (a : Bool) (_ : Std.U32) (_ : WrapAspis.core.sync.atomic.Ordering) :
    Result Std.U32 :=
  if a then ok 4294967295#u32 else fail .panic

/-- **Compiled Witness 1 (`OWNER-APPROVAL-LIST.md` B-1 text mismatch)**:
`OWNER-APPROVAL-LIST.md:306-327` quotes a stale `structure AtomicCounterRelaxedRowOver` with
`∀ a` over all handles instead of the actual existential `∃ a` definition in
`Fix32WrapEquiv.lean:43-68`. This proves the two shapes are NOT equivalent: the actual
`Fix32WrapEquiv.AtomicCounterRelaxedRowOver` holds on `(Bool, ok true, partialHandle*)`,
while the universally-quantified `∀ a` shape quoted in `OWNER-APPROVAL-LIST.md:308-320` is FALSE
on the same model. -/
theorem ownerList_atomic_shape_strictly_stronger :
    AtomicCounterRelaxedRowOver Bool (ok true)
      partialHandleLoad partialHandleStore partialHandleFetchAdd ∧
    ¬ ((∃ a : Bool, ok true = ok a) ∧
       (∀ a : Bool, partialHandleStore a 0#u32 WrapAspis.core.sync.atomic.Ordering.Relaxed = ok ()) ∧
       (∀ a : Bool, ∃ n, partialHandleFetchAdd a 1#u32 WrapAspis.core.sync.atomic.Ordering.Relaxed = ok n) ∧
       (∀ a : Bool, ∃ n, partialHandleLoad a WrapAspis.core.sync.atomic.Ordering.Relaxed = ok n)) := by
  refine ⟨⟨true, rfl, ⟨0#u32, rfl⟩, rfl, ⟨4294967295#u32, rfl⟩⟩, ?_⟩
  rintro ⟨_, hst, _, _⟩
  exact vis_not_ok (hst false)

/-- **Compiled Witness 2 (`fetch_add` wrapping overflow compatibility)**:
Even when `fetch_add` returns `u32::MAX` (`4294967295#u32`), `AtomicCounterRelaxedRowOver` holds
and `core.num.U32.wrapping_add 4294967295#u32 1#u32 = 0#u32` (total, wrapping). -/
theorem atomicCounterRelaxedRow_wrapping_overflow_ok :
    AtomicCounterRelaxedRowOver Bool (ok true)
      partialHandleLoad partialHandleStore partialHandleFetchAdd ∧
    core.num.U32.wrapping_add 4294967295#u32 1#u32 = 0#u32 :=
  ⟨⟨true, rfl, ⟨0#u32, rfl⟩, rfl, ⟨4294967295#u32, rfl⟩⟩, by decide⟩

/-- **Compiled Witness 3 (`optBranch` definitional equivalence)**:
Confirms `PTOP.R2L.C.OptionTryBranchSome` and `PTOP.R2L.Inhab2.StdOptionTryBranch`
(adopted 2 Dec 2026 in `StdRows3`) are definitionally identical (`Iff.rfl`). -/
theorem optBranch_defeq :
    PTOP.R2L.C.OptionTryBranchSome ↔ PTOP.R2L.Inhab2.StdOptionTryBranch :=
  PTOP.R2L.Fix32.optionTryBranchSome_iff_stdOptionTryBranch

end Audit33
end
