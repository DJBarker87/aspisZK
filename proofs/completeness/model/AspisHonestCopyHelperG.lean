import AspisHonestCopyHelper
import AspisHonestPlacedClosureG

/-! W1 step 11: all eight production families at the run's own lam and chi, and the 136-link copy
balance, for every withdrawal of the spend relation.

`traceOf x w h hv` is the placed model trace of the general withdrawal `ofSpend x w h hv`: the
witness's own membership path, its input pair (either slot spent, second slot occupied or empty)
written into row 1017 as `write_occupancy` writes it, the append nodes at the public
`nextPairIndex` (both bit branches), at the public fee. `withHelper` writes column 26 as the
LogUp helper on copy-active rows and `pad` on inactive rows (round 6).

The only premise beyond the relation instance is `OffPole`, the pole term of the native refusal
set. No premise fixes the path, the pair slot, the append index, the fee or chi. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCopyHelper
open R0P AspisR1

/-- The production families at (lam, chi) and the balance on the general placed trace. -/
theorem production_balance_lamchiG (g : HonestSpend.DataG) (lam chi : HonestSpend.M31)
    (pad : Fin 1024 → HonestSpend.M31)
    (hpole : OffPole lam chi (HonestDigestPlacement.traceG g)) :
    ProductionHolds (HonestSpend.statementG g) lam chi
        (withHelper (HonestSpend.statementG g) lam chi pad (HonestDigestPlacement.traceG g)) ∧
      CopyLinkBalance (HonestSpend.statementG g)
        (withHelper (HonestSpend.statementG g) lam chi pad (HonestDigestPlacement.traceG g)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, _⟩, hb⟩ := HonestPlacedClosure.production_balanceG g lam
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, copy_holds_helper _ _ _ _ _ hpole⟩,
    (balance_withHelper _ _ _ _ _).mpr hb⟩
  · exact (holds_withHelper _ _ _ _ _ _).mpr h1
  · exact (holds_withHelper _ _ _ _ _ _).mpr h2
  · exact (holds_withHelper _ _ _ _ _ _).mpr h3
  · exact (holds_withHelper _ _ _ _ _ _).mpr h4
  · exact (holds_withHelper _ _ _ _ _ _).mpr h5
  · exact (holds_withHelper _ _ _ _ _ _).mpr h6
  · exact (holds_withHelper _ _ _ _ _ _).mpr h7

/-- The model trace of a relation withdrawal, columns other than 26. -/
def traceOf (x : Public HonestSpend.M31) (w : SpendRelation.Wspend) (h : SpendRelation.Rspend x w)
    (hv : x.variant = .withdrawal) : Trace HonestSpend.M31 :=
  HonestDigestPlacement.traceG (HonestSpend.ofSpend x w h hv)

/-- Completeness of the constraint families for every relation withdrawal: at the run's own lam
and chi, off the row poles, all eight production families hold and every copy link balances. -/
theorem production_balance_general (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : SpendRelation.Rspend x w) (hv : x.variant = .withdrawal)
    (lam chi : HonestSpend.M31) (pad : Fin 1024 → HonestSpend.M31)
    (hpole : OffPole lam chi (traceOf x w h hv)) :
    ProductionHolds x lam chi (withHelper x lam chi pad (traceOf x w h hv)) ∧
      CopyLinkBalance x (withHelper x lam chi pad (traceOf x w h hv)) := by
  have hg := production_balance_lamchiG (HonestSpend.ofSpend x w h hv) lam chi pad hpole
  rw [HonestSpend.statementG_ofSpend] at hg
  exact hg

#print axioms production_balance_lamchiG
#print axioms traceOf
#print axioms production_balance_general
end AspisRefine.HonestCopyHelper
