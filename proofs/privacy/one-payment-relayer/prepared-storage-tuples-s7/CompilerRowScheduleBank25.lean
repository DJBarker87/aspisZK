import CompilerRowScheduleNode25
import CompilerRowPoseidonEntry25
import EndpointRead9
import AcceptedPathStorage
import PartsRead
import ScheduleInventory9
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem writer_chain_children25 w p h blk (hkind : node_kind h = ok true)
    (hc : rust_writer_chain w p h = ok blk) : ∃ l r, children w p h = ok (l, r) := by
  unfold rust_writer_chain at hc
  simp only [hkind, bind_ok, ↓reduceIte] at hc
  obtain ⟨⟨l, r⟩, hch, _⟩ := I1.bind_returns _ _ _ hc
  exact ⟨l, r, hch⟩

/-- Zero lanes of the node blocks in the registry bank: rows 16n (lanes 0..7) and 16n+12 (lanes 8..15). -/
def NodeZeroRows25 (c : I1.Compilation) : Prop :=
  ∀ n, n < 57 → node_kind (usizen9 n) = ok true →
    (∀ k, k < 8 → (bankWord9 c k (16 * n)).val = 0) ∧
    ∀ k, 8 ≤ k → k < 16 → (bankWord9 c k (16 * n + 12)).val = 0

theorem node_zero_rows_of_storage25 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hst : CompilationStorage c) : NodeZeroRows25 c := by
  obtain ⟨w, p, hs⟩ := hst
  have hs' := hs
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := hs'
  obtain ⟨pt, _, _, _, _, hpt, _⟩ := hraw
  obtain ⟨_, hblk, _⟩ := parts_read platform w p pt hpt
  intro n hn hkind
  have hb := hblk (usizen9 n) (by rw [usizen9_val n (by omega)]; omega)
  rw [usizen9_val n (by omega)] at hb
  obtain ⟨l, r, hch⟩ := writer_chain_children25 w p (usizen9 n) _ hkind hb
  have z := node_block_zero25 platform w p (usizen9 n) _ l r hkind hch (by
    have := hblk (usizen9 n) (by rw [usizen9_val n (by omega)]; omega)
    exact this)
  have bw : ∀ col j, col < 16 → j < 16 → (bankWord9 c col (16 * n + j)).val =
      ((pt.blocks.val[n]!)[j * 16 + col]!).val := by
    intro col j hc hj
    rw [block_bank_word9 platform c w p pt hs hpt col (16 * n + j) hc (by omega)]
    have d : (16 * n + j) / 16 = n := by omega
    have m : (16 * n + j) % 16 = j := by omega
    rw [d, m]
  rw [usizen9_val n (by omega)] at z
  refine ⟨fun k hk => ?_, fun k h1 h2 => ?_⟩
  · have := bw k 0 (by omega) (by omega)
    rw [show 16 * n + 0 = 16 * n from rfl, show 0 * 16 + k = k from by omega] at this
    rw [this, z.1 k hk]; rfl
  · have := bw k 12 (by omega) (by omega)
    rw [show 12 * 16 + k = 192 + k from by omega] at this
    rw [this, z.2 k h1 h2]; rfl

theorem node_zero_rows_transfer25 (platform : I1.PlatformWord64) p w ctx s c
    (h : aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    NodeZeroRows25 c :=
  node_zero_rows_of_storage25 platform c (transfer_storage p w ctx s c h)

theorem node_zero_rows_withdrawal25 (platform : I1.PlatformWord64) p w ctx s c
    (h : aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    NodeZeroRows25 c :=
  node_zero_rows_of_storage25 platform c (withdrawal_storage p w ctx s c h)

end I2
