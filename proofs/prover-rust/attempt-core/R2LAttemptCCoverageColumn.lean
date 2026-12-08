import R2LAttemptCCoverageSemantics
import R2LAttemptCCoverageClaims

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

def coverageClaimsStart (column : CoverageColumn)
    (alpha : Array aspis_core.field.QM31 10#usize) (lane row : Usize)
    (balance : Bool) (beta : aspis_core.field.QM31) : Result CoverageColumn := do
  let points ← aspis_core.state_only_prefix.r0.statement_points alpha
  let laneOffset := if lane < 26#usize then Usize.wrapping_sub lane 16#usize
    else Usize.wrapping_sub lane 17#usize
  let offset := Usize.wrapping_add 1084#usize (Usize.wrapping_mul 16#usize laneOffset)
  indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (coverageClaimsAction alpha lane row balance beta points offset) 4 column 0#usize

/-- Full operational column construction. The raw row determines a checked
mask-word read; no row<1024 premise or field-success premise is added. -/
def coverageColumnModel (column : CoverageColumn) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (cell : Array Usize 3#usize) : Result CoverageColumn := do
  let lane := cell[0]!
  let row := cell[1]!
  let limb := cell[2]!
  let word ← Array.index_usize active (inactiveWord row)
  let shift := UScalar.ofNatCore (row.val%16) (by
    change row.val%16 < 2^32
    have := Nat.mod_lt row.val (by decide : 0 < 16)
    omega)
  let balance := (word &&& U16.wrapping_shl 1#u16 shift) = 0#u16
  let beta ← aspis_core.state_only_hiding.state_only_mask_tower_basis limb
  let zero := Array.repeat 271#usize aspis_core.field.QM31.ZERO
  let raw ← coverageSemanticsModel zero alpha lane row
  let raw1 ← if balance then do
    let dependent ← coverageSemanticsModel zero alpha lane 0#usize
    indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
      (coverageBalanceAction dependent) 271 raw 0#usize
    else ok raw
  let column1 ← indexedModel 271 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (coverageLimbsAction raw1 beta) 271 column 0#usize
  coverageClaimsStart column1 alpha lane row balance beta

theorem guard3_coverage_column_spec (platform : I1.PlatformWord64)
    (column : CoverageColumn) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (cell : Array Usize 3#usize) :
    prover.guard3.coverage_column column alpha active cell = coverageColumnModel column alpha active cell := by
  have shifts : Array.make 16#usize [0#u32,1#u32,2#u32,3#u32,4#u32,5#u32,6#u32,7#u32,
      8#u32,9#u32,10#u32,11#u32,12#u32,13#u32,14#u32,15#u32] = prover.guard4.SHIFTS := by
    simp only [prover.guard4.SHIFTS]
  simp only [prover.guard3.coverage_column, coverageColumnModel,
    I2.idx_ok29 cell 0#usize (by decide), I2.idx_ok29 cell 1#usize (by decide),
    I2.idx_ok29 cell 2#usize (by decide), bind_ok,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, (inactive_word_spec cell[1]!).1]
  apply congrArg (fun f => Array.index_usize active (inactiveWord cell[1]!) >>= f)
  funext word
  rw [(inactive_bit_spec cell[1]!).1, bind_ok, shifts]
  rw [I2.idx_ok29 prover.guard4.SHIFTS (inactiveBit cell[1]!)
    (by rw [(inactive_bit_spec cell[1]!).2]; exact Nat.mod_lt _ (by decide)), bind_ok]
  rw [guard4_shift_read _ (by rw [(inactive_bit_spec cell[1]!).2]; exact Nat.mod_lt _ (by decide))]
  simp only [(inactive_bit_spec cell[1]!).2, lift, bind_ok,
    guard3_coverage_semantics_spec platform, guard3_coverage_balance_spec platform,
    guard3_coverage_semantic_limbs_spec platform, guard3_coverage_claims_spec platform,
    coverageClaimsStart]

#print axioms guard3_coverage_column_spec
end PTOP.R2L.C
end
