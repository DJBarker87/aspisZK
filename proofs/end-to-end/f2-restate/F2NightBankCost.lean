import F2NightDenseInterp
import F2CountExtScan

/-! Materialize the 29 decoder results once so later candidate enumeration can
read them without rerunning an interpolation. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open CompPoly CompPoly.GuruswamiSudan AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteReceivedWordPoints
open AspisRRFastDec AspisR1 AspisR1.GSDecoderTapeReindex
open M31RetryOutputFiber
open scoped BigOperators
open AspisE2E.F2CountExt (literalExtractQ)
open AspisV8R15.ExactTowerBase (M31Exact)

attribute [local irreducible] Bank.runTape literalExtractQ

abbrev BankArray := { out : Array (Option (List (List WideExact))) // out.size = 29 }

def materializeBank (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    Option BankArray :=
  (actualWidePairSamplerTape 21377328 coins).map fun H =>
    ⟨Array.ofFn (Bank.runTape interp hok W (flatBank WideExact (1025*112) (256*112) 149 H).1),
      Array.size_ofFn⟩

def bankResults (out : BankArray) : Bank.BankResults :=
  fun lane => out.val[lane.val]'(by rw [out.property]; exact lane.isLt)

theorem materializeBank_results
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (materializeBank interp hok W coins).map bankResults = Bank.run interp hok W coins := by
  unfold materializeBank Bank.run
  generalize actualWidePairSamplerTape 21377328 coins = tape
  cases tape with
  | none => rfl
  | some H =>
    simp only [Option.map_some, Option.some.injEq]
    funext lane
    simp only [bankResults, Array.getElem_ofFn]

/-- A materialized bank schedules one interpolation per lane even if a lane's
root recovery fails. Parse and sampler failure are handled before this charge. -/
def denseBankWork (out : Option BankArray) : Nat :=
  if out.isSome then 29 * 40769251442688 else 0

theorem denseBankWork_exact (W : Fin 29 → InitialWord WideExact) (out : Option BankArray) :
    denseBankWork out =
      match out with
      | none => 0
      | some _ => ∑ lane : Fin 29, (initialDenseMatrix (initialPoints (W lane))).data.size := by
  cases out with
  | none => simp only [denseBankWork, Option.isSome_none, Bool.false_eq_true, ite_false]
  | some out =>
    simp only [denseBankWork, Option.isSome_some,
      initialDenseMatrix_entries _ (initialPoints_size _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

/-- The same literal scan consumes either bank. The equality is of query trees,
so it preserves every adaptive query and every repeated occurrence. -/
theorem materializeBank_checkedScan
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins)
    (decoded : R0P.Public M31Exact) :
    (materializeBank interp hok W coins).map
        (fun out => literalExtractQ decoded W (Bank.decodedLists W (bankResults out))) =
      (Bank.run interp hok W coins).map
        (fun out => literalExtractQ decoded W (Bank.decodedLists W out)) := by
  rw [← materializeBank_results interp hok W coins, Option.map_map]
  rfl

private theorem materializeBank_isSome
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    (materializeBank interp hok W coins).isSome =
      (actualWidePairSamplerTape 21377328 coins).isSome := by
  simp only [materializeBank, Option.isSome_map]

theorem materializedDenseBank_work (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    denseBankWork (materializeBank GSConcreteInterpolation.initial denseInitial_interpOK W coins) =
      if (actualWidePairSamplerTape 21377328 coins).isSome then 29 * 40769251442688 else 0 := by
  rw [denseBankWork, materializeBank_isSome]

theorem acceptedBankCoins_exists :
    ∃ coins : Bank.Coins, (actualWidePairSamplerTape 21377328 coins).isSome = true := by
  classical
  have hbase : 0 < limbBaseCount := by
    by_contra! h
    have hz : limbBaseCount = 0 := by omega
    have hc := scalar_success_count_eq_P31_mul_base
    rw [hz, Nat.mul_zero] at hc
    norm_num at hc
  have hpos : 0 < Nat.card (ActualWidePairFiber (0, 0)) := by
    rw [actualWidePairFiber_card]
    exact pow_pos hbase _
  have hne : Nonempty (ActualWidePairFiber (0, 0)) := by
    by_contra h
    let : IsEmpty (ActualWidePairFiber (0, 0)) := not_nonempty_iff.mp h
    simp at hpos
  obtain ⟨x⟩ := hne
  have ht := (actualWidePairSamplerTape_some_iff 21377328 (fun _ => x.val)
    (fun _ => (0, 0))).2 (fun _ => x.property)
  exact ⟨fun _ => x.val, by rw [ht]; rfl⟩

theorem materializedDenseBank_full_work (W : Fin 29 → InitialWord WideExact) :
    ∃ coins, denseBankWork (materializeBank GSConcreteInterpolation.initial denseInitial_interpOK W coins)
      = 29 * 40769251442688 := by
  obtain ⟨coins, hc⟩ := acceptedBankCoins_exists
  exact ⟨coins, by rw [materializedDenseBank_work, hc, ite_eq_left rfl]⟩

#print axioms materializeBank_results
#print axioms denseBankWork_exact
#print axioms materializeBank_checkedScan
#print axioms materializedDenseBank_work
#print axioms acceptedBankCoins_exists
#print axioms materializedDenseBank_full_work

end AspisE2E.F2Night
