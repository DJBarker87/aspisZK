import R2LBridgeGuard3MG
import R2LAttemptCCoverageLimbsModel
import R2LAttemptCCoverageColumn
import R2LAttemptCCoverageMinor

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem zero_coverage_column_read (k : Nat) (hk : k < 1344) :
    coverageRead zeroCoverageColumn k = aspis_core.field.M31.ZERO := by
  have hb : k / 112 < 12 := by omega
  have ho : k % 112 < 112 := Nat.mod_lt k (by decide)
  unfold coverageRead zeroCoverageColumn
  rw [array_repeat_read 12#usize _ (k / 112) hb, array_repeat_read 112#usize _ (k % 112) ho]

theorem coverage_column_bridge {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (active : Array U16 64#usize)
    (hactive : ∀ (r : Usize) (hr : r.val < 1024),
      ((active[(inactiveWord r).val]! &&&
        U16.wrapping_shl 1#u16 (UScalar.ofNatCore (r.val % 16) (by
          change r.val % 16 < 2 ^ 32; have := Nat.mod_lt r.val (by decide : 0 < 16); omega))) = 0#u16) ↔
        PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) ⟨r.val, hr⟩)
    (j : Fin 1272) :
    ∃ col, coverageColumnModel zeroCoverageColumn alpha active
        (coverageCellDecode prover.guard3.COVERAGE_COLUMNS[j.val]!) = ok col ∧
      (∀ k, k < 1344 → CanonM31 (coverageRead col k)) ∧
      (∀ coord : Fin 1272, absM31 (coverageRead col coord.val) =
        PTOP.GuardModel.coverageColumn (issuedEarlyRecord payload alpha) j coord) ∧
      (∀ k, 1272 ≤ k → k < 1344 → absM31 (coverageRead col k) = 0) := by
  let cell := coverageCellDecode prover.guard3.COVERAGE_COLUMNS[j.val]!
  let lane := cell[0]!
  let row := cell[1]!
  let limb := cell[2]!
  obtain ⟨hlo, hhi, hne26, hr, hlimb, hpacked⟩ := coverage_cell_decode_model platform j
  change 16 ≤ lane.val at hlo
  change lane.val ≤ 28 at hhi
  change lane.val ≠ 26 at hne26
  change row.val < 1024 at hr
  change limb.val < 4 at hlimb
  have hword_lt : (inactiveWord row).val < 64 := by
    rw [(inactive_word_spec row).2]; omega
  let word := active[(inactiveWord row).val]!
  let shift : U32 := UScalar.ofNatCore (row.val % 16) (by
    change row.val % 16 < 2 ^ 32; have := Nat.mod_lt row.val (by decide : 0 < 16); omega)
  let balance : Bool := decide ((word &&& U16.wrapping_shl 1#u16 shift) = 0#u16)
  have hbal : balance = decide (PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) ⟨row.val, hr⟩) := by
    simp only [balance, word, shift, hactive row hr]
  let s : Fin 4 := ⟨limb.val, hlimb⟩
  obtain ⟨hbt, cbt, ebt⟩ := coverage_tower_model s
  have hlimb_eq : limb = Usize.ofNatCore s.val (by have := s.isLt; scalar_tac) :=
    UScalar.eq_of_val_eq rfl
  have hbeta : aspis_core.state_only_hiding.state_only_mask_tower_basis limb = ok (coverageTowerNative s) := by
    rw [hlimb_eq]; exact hbt
  obtain ⟨raw, hraw, craw, eraw⟩ := coverage_semantics_model platform payload alpha ca lane row
    ⟨hlo, hhi, hne26⟩ hr
  obtain ⟨raw1, hraw1, craw1, eraw1⟩ : ∃ raw1,
      (if balance then do
        let dependent ← coverageSemanticsModel (Array.repeat 271#usize aspis_core.field.QM31.ZERO) alpha lane 0#usize
        indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (coverageBalanceAction dependent) 271 raw 0#usize
       else ok raw) = ok raw1 ∧ SemanticCanonical raw1 ∧
      ∀ c : Fin 271, iota (absQM31 raw1[c.val]!) =
        PTOP.GuardModel.balancedSemantics (issuedEarlyRecord payload alpha) lane.val ⟨row.val, hr⟩ c := by
    by_cases hb : balance = true
    · obtain ⟨dep, hdep, cdep, edep⟩ := coverage_semantics_model platform payload alpha ca lane 0#usize
        ⟨hlo, hhi, hne26⟩ (by change 0 < 1024; omega)
      obtain ⟨out, hout, cout, eout⟩ := coverage_balance_model platform raw dep craw cdep
      rw [guard3_coverage_balance_spec platform] at hout
      refine ⟨out, by simp only [hb, ite_true, hdep, bind_ok, hout], cout, ?_⟩
      intro c
      unfold PTOP.GuardModel.balancedSemantics
      have hinact : PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) ⟨row.val, hr⟩ := by
        rw [hbal, decide_eq_true_eq] at hb; exact hb
      rw [if_pos hinact, eout c.val c.isLt, eraw c, edep c]
      rfl
    · refine ⟨raw, by rw [if_neg hb], craw, ?_⟩
      intro c
      unfold PTOP.GuardModel.balancedSemantics
      have hninact : ¬ PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) ⟨row.val, hr⟩ := by
        rw [hbal, decide_eq_true_eq] at hb; exact hb
      rw [if_neg hninact, eraw c]
  have czcol : ∀ k, k < 1344 → CanonM31 (coverageRead zeroCoverageColumn k) := by
    intro k hk; rw [zero_coverage_column_read k hk]; exact m31_zero_canon
  obtain ⟨col1, hcol1, ccol1, ecol1⟩ := coverage_semantic_limbs_model platform raw1 craw1
    (coverageTowerNative s) cbt zeroCoverageColumn czcol
  rw [guard3_coverage_semantic_limbs_spec platform] at hcol1
  have hcol1_zero : ∀ k, 1084 ≤ k → k < 1344 → absM31 (coverageRead col1 k) = 0 := by
    intro k hlo_k hhi_k
    rw [ecol1 k hhi_k, if_neg (by omega), zero_coverage_column_read k hhi_k]
    unfold absM31 aspis_core.field.M31.ZERO; rfl
  obtain ⟨col, hcol, ccol, ecol_tail, ecol_head⟩ := coverage_claims_tail platform payload alpha ca
    lane row hlo hhi hr j s hpacked balance hbal col1 ccol1 (fun k h1 h2 => hcol1_zero k h1 (by omega))
  have hclaims_eq : coverageClaimsStart col1 alpha lane row balance (coverageTowerNative s) = ok col := by
    unfold coverageClaimsStart
    rw [← guard3_coverage_claims_spec platform]
    exact hcol
  -- Also preserve 1272..1343 from coverage_claims_model frame!
  obtain ⟨col', hcol', ccol', frame'⟩ := coverage_claims_model platform payload alpha ca lane row
    hlo hhi hr balance (coverageTowerNative s) cbt col1 ccol1
  have hcol_eq : col = col' := Result.ok_injective (hcol.symm.trans hcol')
  refine ⟨col, ?_, ccol, ?_, ?_⟩
  · unfold coverageColumnModel
    dsimp only
    rw [I2.idx_ok29 active (inactiveWord row) hword_lt, bind_ok, hbeta, bind_ok, hraw, bind_ok]
    have hbal_eq : (decide ((word &&& U16.wrapping_shl 1#u16 shift) = 0#u16)) = balance := rfl
    have hraw1' : (if ((word &&& U16.wrapping_shl 1#u16 shift) = 0#u16) then do
        let dependent ← coverageSemanticsModel (Array.repeat 271#usize aspis_core.field.QM31.ZERO) alpha lane 0#usize
        indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (coverageBalanceAction dependent) 271 raw 0#usize
        else ok raw) = ok raw1 := by
      simpa only [balance, decide_eq_true_eq] using hraw1
    rw [hraw1', bind_ok, hcol1, bind_ok]
    exact hclaims_eq
  · intro coord
    by_cases hlt : coord.val < 1084
    · rw [ecol_head coord.val hlt, ecol1 coord.val (by omega), if_pos hlt]
      unfold PTOP.GuardModel.coverageColumn semanticLimbValue
      rw [hpacked]
      dsimp only
      rw [dif_pos hlt, eraw1 ⟨coord.val / 4, by omega⟩, ebt]
    · exact ecol_tail coord (by omega)
  · intro k hk1 hk2
    rw [hcol_eq, frame' k hk2]
    have hbase : coverageClaimBase lane.val + 4 * coverageClaimCount lane ≤ 1272 := by
      unfold coverageClaimBase coverageClaimCount
      by_cases h28 : lane = 28#usize
      · have h28v : lane.val = 28 := by rw [h28]; rfl
        rw [if_pos h28, if_neg (by omega)]; omega
      · have hne28 : lane.val ≠ 28 := fun h => h28 (UScalar.eq_of_val_eq h)
        rw [if_neg h28]
        split <;> omega
    rw [if_neg (by omega)]
    exact hcol1_zero k (by omega) hk2

#print axioms coverage_column_bridge
end PTOP.R2L.C
end
