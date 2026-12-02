import ValidJoin44a
import CompilerRowTermExec31
import CompilerRowPoseidonHigh26
import CompilerRowPartialZero23S7

noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] actualSelectedPolynomial claimAtPolynomial

/-- Challenge-free compile-return Poseidon row facts. -/
theorem compile_poseidon_rows44 (platform : I1.PlatformWord64)
    (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) : I2.PoseidonRows25 compiled := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, he⟩ := hcompile
    exact I2.poseidon_rows_transfer25 platform p w ctx s compiled he
  | Withdrawal p =>
    obtain ⟨w, ctx, s, he⟩ := hcompile
    exact I2.poseidon_rows_withdrawal25 platform p w ctx s compiled he

/-- All trace-only constraints, including the packed schedule/path/value/
occupancy/digest lanes and projected Poseidon, at arbitrary coordinates.
ADDED premises name the public readback and the three column facts; no
successful prover execution and no lambda/chi hypothesis is used. -/
theorem trace_constraints44 (std : I2.StdRangeInclusiveContains)
    (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (platform : I1.PlatformWord64) (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) (sp : DigestPublic)
    (added_public44 : r0.Public.semantic (publicOf32 payment compiled) = ok sp)
    (columns : QColumns)
    (added_columns_agree_value44 : ColumnsAgree23 columns compiled)
    (added_columns_agree_copy44 : ColumnsAgreeCopy27 columns compiled)
    (added_columns_agree_partial44 : ColumnsAgreePartial23 columns compiled)
    (added_trace_lift44 : ∀ i r, i < 16 → r < 1024 →
      ∃ v : Nat, colCell23 columns i r = (v : QM31Exact))
    (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r : Nat) (hr : r < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r / 2 ^ (9-i)) % 2 = 0 then 0 else 1) :
    (∀ j, (semanticPackedPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 1)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 2)
      (publicDigestPolynomial sp (pointHighPolynomial point) (pointLowPolynomial point)
        (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)) j).eval x = 0) ∧
    (∀ j, j < 4 → (projectedPoseidonPolynomial
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 1)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 2)
      (pointLowPolynomial point) (highRangePolynomial (pointHighPolynomial point) 0 57) j).eval x = 0) := by
  constructor
  · intro j
    exact sem_zero31 std mapRow optU32 andT andW platform (publicOf32 payment compiled) compiled
      (spendinput32 payment compiled hcompile) sp added_public44 columns
      added_columns_agree_value44 added_columns_agree_copy44 point _ _ _ x r hr hp
      (fun i hi => selected_opening_claim26 columns _ 0 (by omega) i hi)
      (fun i hi => selected_opening_claim26 columns _ 1 (by omega) i hi)
      (fun i hi => selected_opening_claim26 columns _ 2 (by omega) i hi) added_columns_agree_partial44 j
  · intro j hj
    exact composition_poseidon_summand_zero26 compiled
      (compile_poseidon_rows44 platform payment compiled hcompile) columns
      (columns_agree_poseidon_of_copy27 columns compiled added_columns_agree_copy44)
      added_trace_lift44 point x r hr hp j hj

#print axioms compile_poseidon_rows44
#print axioms trace_constraints44
end I3
