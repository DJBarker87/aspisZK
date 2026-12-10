import ProverAspis.Funs
import ComposeArithmetic23P
import Scan
import PlatformWord

/-!
# Compiled Counterexamples for `gm-r2ljoin` (`R2LJoinNoPoleCounterexample`)

Under the muted-copy / total-helper pin, `host_semantic.no_pole` is no longer called by
`host_semantic.build_with_material.closure_1` and is omitted by Charon reachability.
Accordingly, the five former `no_pole` counterexample theorems (`row_clear_spec`,
`row_clear_false_of_slot_eq`, `rows_clear_false_of_active_slot_eq`,
`build_with_material_closure1_active_pole_at_zero`, and
`helper23_disagrees_with_emitted_no_pole_at_zero`) are retired.

The remaining counterexample (`earlyGuard_unfixed_disagrees`) documents why `earlyGuard`
cannot be quantified universally in `R2LAsm3QuickFinal`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Join

open Aeneas Aeneas.Std ProverAspis
open PVSim PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic18P PTOP.LinkModel

/-- Standard platform word-width alias (redefined as `I1.PlatformWord64`). -/
abbrev Platform64 : Prop := I1.PlatformWord64

/-- **Counterexample Theorem (Too-Broad Statement in `R2LAsm3QuickFinal`)**:
`R2LAsm3QuickFinal.emitted_many_payments_quick_real` quantifies universally over
`(eg : List Q4 → Bool)`. At `eg₁ := fun _ => true` vs `eg₂ := fun _ => false`,
`ComposeArithmetic23P.arithmetic423`'s `extraMaskOk` takes opposite Boolean values on every
`alpha : List Q4`, whereas the emitted prover runs one fixed round-9 predicate
(`check_extra_mask_challenges`, `prover.rs:1429-1436`). -/
theorem earlyGuard_unfixed_disagrees
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F)
    (layout : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g
      (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (words : CanonicalWords18 base)
    (tower : TowerBasis base)
    (rep : _root_.Equiv Semantic.Q F)
    (pre : PTOP.EarlyRows.Columns F 10)
    (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
    (alpha : List Semantic.Q) :
    (PTOP.ComposeArithmetic23P.arithmetic423 pivot g base layout words tower rep pre index variant
      terminal (fun _ => true)).extraMaskOk alpha ≠
    (PTOP.ComposeArithmetic23P.arithmetic423 pivot g base layout words tower rep pre index variant
      terminal (fun _ => false)).extraMaskOk alpha := by
  simp [PTOP.ComposeArithmetic23P.arithmetic423]

#print axioms earlyGuard_unfixed_disagrees

end PTOP.R2L.Join
end
