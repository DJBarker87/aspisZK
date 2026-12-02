import CompilerRowTermFinal31
import CompilerRowPartialAgree23S7
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open I2
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- ITEM (b).  For ONE successful `prove_masked_with_attempt` on a spend input (`AttemptRan28`, `SpendInputPair28`),
the oracle's own columns and challenges `built` give: the eta-free terminal cube sum of `prove_sumcheck_from_claim`
(`hterm`, any coordinate base) is zero, provided the execution's mask padding is canonical (the one retained
antecedent, named `hcp`, about the padding vector `h1p` that the same execution returns). -/
theorem terminal_cube_sum_zero31 (platform : I1.PlatformWord64) (contents : StdVecReserveContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (trailing : StdU16TrailingZerosAdopted16Nov) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : r0.Public) (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (hran : AttemptRan28 dg chk st pub compiled variant hash)
    (hspend : SpendInputPair28 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp) (base : Nat → QM31Exact) :
    ∃ (built : host_semantic.BuiltSemantics H) (h1p : Array aspis_core.field.QM31 1024#usize),
      ColumnsAgree23 built.columns compiled ∧ ColumnsAgreeCopy27 built.columns compiled ∧
      ((∀ r, r < 1024 → CanonQM31 h1p.val[r]!) →
        (∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 0) +
        ∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 1 = 0) := by
  obtain ⟨built, h1p, hag23, hagC, hcz, hlane⟩ :=
    execution_facts31 platform contents sortRow dedupRow trailing asSlice std mapRow optU32 andT andW anyR pairEq dg chk st pub compiled
      variant hash hran hspend sp hsp
  refine ⟨built, h1p, hag23, hagC, fun hcp => ?_⟩
  exact terminal_cube_sum_zero_of_rows31 platform sp built.challenges built.columns base (hlane hcp)
    (fun r hr coord x hp => terminal_row_eval31 platform trailing sp built.challenges built.columns coord x r hr hp
      (hcz r hr coord x hp))


#print axioms terminal_cube_sum_zero31
end I3
