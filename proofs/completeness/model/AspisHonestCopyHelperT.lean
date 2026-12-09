import AspisHonestCopyHelperG
import AspisHonestPlacedClosureT

/-! W1 for private transfers, step 11: all eight production families at the run's own lam and
chi, and the 136-link copy balance, for every wallet-honest private transfer.

`traceOfT x w h hv` is the placed model trace of the general transfer `ofSpendT x w h hv`: the
witness's membership path and input pair (row 1017), the recipient note chain at blocks 27..29,
the output pair node(recipient, change) at block 33 and the occupied output record at row 1018
(`out_rec`), the append nodes at the public `nextPairIndex`, at the public fee. `withHelper`
writes column 26 as the LogUp helper on copy-active rows and `pad` on inactive rows.

The only premise beyond the wallet-honest instance is `OffPole`. The change sentinel that the
occupancy family needs (`change[7] * inverse = 1` on the occupied output pair) is the clause
`x.change 7 ≠ 0` of `WalletHonest` (spend.rs:39, pair_tree_profile.rs:220-222), read off `h`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCopyHelper
open R0P AspisR1

/-- The production families at (lam, chi) and the balance on the general placed transfer. -/
theorem production_balance_lamchiT (g : HonestSpend.DataT)
    (hc : HonestSpend.changeF g.d g.f g.v 7 ≠ 0) (lam chi : HonestSpend.M31)
    (pad : Fin 1024 → HonestSpend.M31)
    (hpole : OffPole lam chi (HonestDigestPlacement.traceT g)) :
    ProductionHolds (HonestSpend.statementT g) lam chi
        (withHelper (HonestSpend.statementT g) lam chi pad (HonestDigestPlacement.traceT g)) ∧
      CopyLinkBalance (HonestSpend.statementT g)
        (withHelper (HonestSpend.statementT g) lam chi pad (HonestDigestPlacement.traceT g)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, _⟩, hb⟩ := HonestPlacedClosure.production_balanceT g hc lam
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, copy_holds_helper _ _ _ _ _ hpole⟩,
    (balance_withHelper _ _ _ _ _).mpr hb⟩
  · exact (holds_withHelper _ _ _ _ _ _).mpr h1
  · exact (holds_withHelper _ _ _ _ _ _).mpr h2
  · exact (holds_withHelper _ _ _ _ _ _).mpr h3
  · exact (holds_withHelper _ _ _ _ _ _).mpr h4
  · exact (holds_withHelper _ _ _ _ _ _).mpr h5
  · exact (holds_withHelper _ _ _ _ _ _).mpr h6
  · exact (holds_withHelper _ _ _ _ _ _).mpr h7

/-- The model trace of a wallet-honest private transfer, columns other than 26. -/
def traceOfT (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer) : Trace HonestSpend.M31 :=
  HonestDigestPlacement.traceT (HonestSpend.ofSpendT x w h hv)

/-- The change sentinel of the general data, from the wallet clause `x.change 7 ≠ 0`. -/
theorem change_sentinelT (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer) :
    HonestSpend.changeF (HonestSpend.ofSpendT x w h hv).d (HonestSpend.ofSpendT x w h hv).f
      (HonestSpend.ofSpendT x w h hv).v 7 ≠ 0 := by
  rw [← HonestSpend.statementT_change, HonestSpend.statementT_ofSpend]
  exact h.2.2.2.2.1

/-- Completeness of the constraint families for every wallet-honest private transfer: at the
run's own lam and chi, off the row poles, all eight production families hold and every copy
link balances. -/
theorem production_balance_general_transfer (x : Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (lam chi : HonestSpend.M31) (pad : Fin 1024 → HonestSpend.M31)
    (hpole : OffPole lam chi (traceOfT x w h hv)) :
    ProductionHolds x lam chi (withHelper x lam chi pad (traceOfT x w h hv)) ∧
      CopyLinkBalance x (withHelper x lam chi pad (traceOfT x w h hv)) := by
  have hg := production_balance_lamchiT (HonestSpend.ofSpendT x w h hv)
    (change_sentinelT x w h hv) lam chi pad hpole
  rw [HonestSpend.statementT_ofSpend] at hg
  exact hg

#print axioms production_balance_lamchiT
#print axioms traceOfT
#print axioms change_sentinelT
#print axioms production_balance_general_transfer
end AspisRefine.HonestCopyHelper
