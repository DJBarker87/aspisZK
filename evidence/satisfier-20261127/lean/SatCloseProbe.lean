import SatCloseBank
import SelectorBoundary5
import PathLayout

/-! Diagnostic for the j151 memory abort: the cell-read Nat checks of
SatCloseFactsA in increasing size, each followed by an axioms print, so the
last printed line locates the declaration that exhausts memory. -/
namespace PTOP.Satisfier.Close
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev pcell (i r : Nat) : Nat := (PTOP.Satisfier.Payment.columns.getD i []).getD r 0

theorem probe_cons : pcell 0 1014 = pcell 1 1014 + pcell 2 1014 ∧ pcell 0 1015 = pcell 1 1015 := by
  decide +kernel
#print axioms probe_cons

theorem probe_asset : pcell 1 44 = 77 ∧ pcell 1 508 = 77 ∧ pcell 1 460 = 77 := by
  decide +kernel
#print axioms probe_asset

theorem probe_path : ∀ l, l < 24 →
    pcell 0 (912 + I2.pathRow l) ≤ 1 ∧
    (pcell 0 (912 + I2.pathRow l) = 0 → ∀ k, k < 8 → pcell k (912 + I2.pathRow l + 1) = pcell (1 + k) (912 + I2.pathRow l)) ∧
    (pcell 0 (912 + I2.pathRow l) = 1 → ∀ k, k < 8 →
      pcell (8 + k) (912 + I2.pathRow l + 1) = pcell (1 + k) (912 + I2.pathRow l)) := by
  unfold I2.pathRow
  decide +kernel
#print axioms probe_path

theorem probe_node : ∀ n, n < 57 → ((4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) →
    (∀ k, k < 8 → pcell k (16 * n) = 0) ∧ (∀ k, k < 16 → 8 ≤ k → pcell k (16 * n + 12) = 0) := by
  decide +kernel
#print axioms probe_node
end PTOP.Satisfier.Close
