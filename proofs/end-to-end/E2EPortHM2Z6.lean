import E2EPortHM2Z5
import E2EPortH13Final

/-!
# E2EPortHM2Z6: `E2EPortH13Final` (no declaration depends on `F16SequenceHypsS`; the module only records that) without `zeroAssign`

Mechanical parallel copy of the declarations of the original module that depend (directly or through other copied declarations)
on `F16SequenceHypsS`, with the dependency renamed by the suffix `Z`; the originals are unchanged.  Statements and proofs are those
of the originals except where `F16SequenceHypsSZ` (E2EPortHM2Bound) differs from `F16SequenceHypsS`: the field `zeroAssign` is
absent, the Pool-root `poolExtra` predicate additionally carries the adopted row `ZRowS`, and the initialize root has `hInitZ32`.
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

