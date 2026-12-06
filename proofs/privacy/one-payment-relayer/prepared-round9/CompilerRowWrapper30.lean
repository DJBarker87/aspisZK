import CompilerRowWrapper28
import CompilerRowCarry30
import I3PartialHypS7
import CompilerRowPartialEntry22S7
import CompilerRowPartialZero23S7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1 pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- ONE successful emitted `compile_pool_v1_pair_forest_private_transfer_merged_c1_v1` return gives every compiler-side fact the schedule, path, value, occupancy,
asset and digest theorems consume, with the tag `tr = true` unified across them, and the terminal summands vanish at every
Boolean row.  Per-execution antecedents: `hsp` (the terminal's semantic public is the emitted constructor `private_public` applied
to the entry's public input and the compile's `public_statement`) and the column agreements; the empty-root table literal (`pair_empty_roots_literal29`) and the carry binding (`carry_agreement30`) are proved, not assumed. -/
theorem terminal_summands_zero_transfer30 (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32)
    (andThen : I1.StdFeeAndThenTransfer22)
    (platform : I1.PlatformWord64)
    p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c))
    (sp : DigestPublic) (hsp : pair_forest_semantic_terminal.private_public p c.public_statement = ok sp)
    (columns : QColumns) (hag23 : ColumnsAgree23 columns c) (hagC : ColumnsAgreeCopy27 columns c)
    (point z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (hagP : ColumnsAgreePartial23 columns c) (j : Nat) :
    (semanticPackedPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z succ xor
      (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z) j).eval x = 0 := by
  obtain ⟨anchor, hf, facts⟩ := I2.facts_transfer28 std mapRow optU32 andThen platform p w ctx s c h
  have hsp' := hsp
  unfold pair_forest_semantic_terminal.private_public at hsp'
  have hspe : sp = _ := (Result.ok_injective hsp').symm
  have hfee : sp.fee_amount = p.fee_amount := by rw [hspe]
  have hdig := digest_cells_of_forest28 std mapRow platform (I2.pair_empty_roots_literal29 platform) _ _ _ _ _ anchor s c hf rfl sp
    (by rw [hspe]) (by rw [hspe]) (by rw [hspe]) (by rw [hspe]) (by rw [hspe])
    (carry_agreement30 std mapRow platform _ _ _ _ _ anchor s c hf sp (by rw [hspe]))
  have hpartial := partial_block_zero23 platform c columns hag23 hagP
    (I2.partial_rows_transfer22 optU32 andThen platform p w ctx s c h) point z succ xor x r0 hr0 hp hz hs hx
  refine terminal_summands_zero27 platform std c true sp facts.nz facts.sched facts.path (by rw [hfee]; exact facts.cons) facts.range facts.occ
    p.asset_id facts.asset hdig ?_ ?_ ?_ columns hag23 hagC point z succ xor x r0 hr0 hp hz hs hx hpartial j
  · rw [hspe]; rfl
  · rw [hspe]
  · exact fun hf => absurd hf (by simp)

#print axioms terminal_summands_zero_transfer30

/-- ONE successful emitted `compile_pool_v1_pair_forest_withdrawal_merged_c1_v1` return gives every compiler-side fact the schedule, path, value, occupancy,
asset and digest theorems consume, with the tag `tr = false` unified across them, and the terminal summands vanish at every
Boolean row.  Per-execution antecedents: `hsp` (the terminal's semantic public is the emitted constructor `withdrawal_public` applied
to the entry's public input and the compile's `public_statement`) and the column agreements; the empty-root table literal (`pair_empty_roots_literal29`) and the carry binding (`carry_agreement30`) are proved, not assumed. -/
theorem terminal_summands_zero_withdrawal30 (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32)
    (andThen : I1.StdFeeAndThenWithdrawal22)
    (platform : I1.PlatformWord64)
    p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c))
    (sp : DigestPublic) (hsp : pair_forest_semantic_terminal.withdrawal_public p c.public_statement = ok sp)
    (columns : QColumns) (hag23 : ColumnsAgree23 columns c) (hagC : ColumnsAgreeCopy27 columns c)
    (point z succ xor : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hs : ∀ i, i < 16 → succ i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 1 i)
    (hx : ∀ i, i < 16 → xor i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 2 i)
    (hagP : ColumnsAgreePartial23 columns c) (j : Nat) :
    (semanticPackedPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z succ xor
      (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point) z) j).eval x = 0 := by
  obtain ⟨anchor, hf, facts⟩ := I2.facts_withdrawal28 std mapRow optU32 andThen platform p w ctx s c h
  have hsp' := hsp
  unfold pair_forest_semantic_terminal.withdrawal_public at hsp'
  have hspe : sp = _ := (Result.ok_injective hsp').symm
  have hfee : sp.fee_amount = p.fee_amount := by rw [hspe]
  have hdig := digest_cells_of_forest28 std mapRow platform (I2.pair_empty_roots_literal29 platform) _ _ _ _ _ anchor s c hf rfl sp
    (by rw [hspe]) (by rw [hspe]) (by rw [hspe]) (by rw [hspe]) (by rw [hspe])
    (carry_agreement30 std mapRow platform _ _ _ _ _ anchor s c hf sp (by rw [hspe]))
  have hpartial := partial_block_zero23 platform c columns hag23 hagP
    (I2.partial_rows_withdrawal22 optU32 andThen platform p w ctx s c h) point z succ xor x r0 hr0 hp hz hs hx
  refine terminal_summands_zero27 platform std c false sp facts.nz facts.sched facts.path (by rw [hfee]; exact facts.cons) facts.range facts.occ
    p.asset_id facts.asset hdig ?_ ?_ ?_ columns hag23 hagC point z succ xor x r0 hr0 hp hz hs hx hpartial j
  · rw [hspe]; rfl
  · rw [hspe]
  · exact fun _ => ⟨p.amount, I2.amount_cell27 platform _ _ _ _ _ _ _ c hf, by rw [hspe]⟩

#print axioms terminal_summands_zero_withdrawal30
end I3
