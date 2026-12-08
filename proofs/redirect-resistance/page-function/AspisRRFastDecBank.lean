import AspisRRFastDecRoots
import GSConcreteByteDecoderBank
import GSActualRuntimeCloseCompleteness

set_option autoImplicit false
namespace AspisRRFastDec.Bank

open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteReceivedWordPoints
open AspisWide.GSRuntimeInitialDistanceEncoderBridge
open AspisWide.GSActualRuntimeCloseCompleteness
open AspisR1
open AspisR1.GSFixedInputDecoderFamily
open AspisR1.GSDecoderTapeReindex
open AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open M31RetryOutputFiber M31AcceptFiber
open AspisRRFastDec

abbrev K := WideExact
abbrev Coins := GSConcreteByteDecoderBank.RawCoins
abbrev BankResults := Fin 29 → Option (List (List K))

/-- Run the 29 initial-round lanes with an arbitrary interpolation backend and one shared tape. -/
def runTape (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (W : Fin 29 → InitialWord K) (H : InitialTape K 149) : BankResults :=
  fun lane =>
    Roots.initial interp hok (P31^8) 149 (initialPoints (W lane))
      (initialPoints_size (W lane)) (initialPoints_distinct (W lane)) H

def tapeFailed (out : BankResults) : Prop :=
  ∃ lane : Fin 29, out lane = none

/-- Rejecting finite-word byte sampler feeding the 29-lane fast decoder bank. -/
def run (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (W : Fin 29 → InitialWord K) (coins : Coins) : Option BankResults :=
  (actualWidePairSamplerTape 21377328 coins).map fun H =>
    runTape interp hok W (flatBank K (1025*112) (256*112) 149 H).1

def failed (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (W : Fin 29 → InitialWord K) (coins : Coins) : Prop :=
  AspisR1.FiniteOptionSamplerComposition.fails
    (actualWidePairSamplerTape 21377328)
    (fun H => tapeFailed (runTape interp hok W (flatBank K (1025*112) (256*112) 149 H).1))
    coins

theorem failed_iff_output
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (W : Fin 29 → InitialWord K) (coins : Coins) :
    failed interp hok W coins ↔
      run interp hok W coins = none ∨
      ∃ out, run interp hok W coins = some out ∧ tapeFailed out := by
  cases hs : actualWidePairSamplerTape 21377328 coins <;>
    simp [failed, AspisR1.FiniteOptionSamplerComposition.fails, run, hs]

def decodedLists (W : Fin 29 → InitialWord K) (out : BankResults) :
    Fin 29 → List (InitialMessage K) :=
  fun lane => initialRuntimeCloseList (W lane) ((out lane).getD [])

attribute [local irreducible] AspisR1.InitialResponses.Close

theorem decodedLists_eq_Close
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (W : Fin 29 → InitialWord K) (coins : Coins) (out : BankResults)
    (hout : run interp hok W coins = some out)
    (hno : ¬ failed interp hok W coins) :
    ∀ lane, (decodedLists W out lane).toFinset = InitialResponses.Close (W lane) := by
  have hnoOut : ¬ tapeFailed out := by
    intro hf
    apply hno
    exact (failed_iff_output interp hok W coins).2 (Or.inr ⟨out, hout, hf⟩)
  cases hs : actualWidePairSamplerTape 21377328 coins with
  | none =>
    simp only [run, hs, Option.map_none, reduceCtorEq] at hout
  | some H =>
    have heq : runTape interp hok W (flatBank K (1025*112) (256*112) 149 H).1 = out := by
      apply Option.some.inj
      simpa only [run, hs, Option.map_some] using hout
    intro lane
    cases hc : out lane with
    | none => exact (hnoOut ⟨lane, hc⟩).elim
    | some cs =>
      have hcall : Roots.initial interp hok (P31^8) 149 (initialPoints (W lane))
          (initialPoints_size (W lane)) (initialPoints_distinct (W lane))
          (flatBank K (1025*112) (256*112) 149 H).1 = some cs := by
        exact (congrFun heq lane).trans hc
      obtain ⟨Q, hrun, hcand⟩ := Roots.initial_correct interp hok (P31^8) 149
        (initialPoints (W lane)) (initialPoints_size (W lane)) (initialPoints_distinct (W lane))
        GSConcreteByteDecoderBank.field_card
        (flatBank K (1025*112) (256*112) 149 H).1 cs hcall
      have hspec := interp_spec interp hok (initialPoints (W lane))
        (initialPoints_size (W lane)) (initialPoints_distinct (W lane)) Q hrun
      rw [initialPoints_eq_normalized (W lane)] at hspec
      have hQ : ValidInterpolationWitness
          (AspisWide.GSWideExactAgreementInputs.initialNormalizedPoints (W lane))
          ⟨1025, 3, 114689⟩ Q := by
        convert hspec using 1 <;> rfl
      have hcand' : AspisWide.GSRootCandidateContract.Candidates (CBivariate.toPoly Q) 1025 cs := by
        simpa [Roots.Candidates] using hcand
      have hclose := initial_runtime_list_to_Close_of_witness (W lane) Q cs hQ hcand'
      simpa only [decodedLists, hc, Option.getD_some] using hclose

theorem decodedLists_complete
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (W : Fin 29 → InitialWord K) (coins : Coins) (out : BankResults)
    (hout : run interp hok W coins = some out)
    (hno : ¬ failed interp hok W coins) :
    ∀ lane, InitialResponses.Close (W lane) ⊆ (decodedLists W out lane).toFinset := by
  intro lane m hm
  rw [decodedLists_eq_Close interp hok W coins out hout hno lane]
  exact hm

theorem not_failed_complete
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (W : Fin 29 → InitialWord K) (coins : Coins)
    (hno : ¬ failed interp hok W coins) :
    ∃ out, run interp hok W coins = some out ∧
      ∀ lane, InitialResponses.Close (W lane) ⊆ (decodedLists W out lane).toFinset := by
  cases hr : run interp hok W coins with
  | none =>
    exact (hno ((failed_iff_output interp hok W coins).2 (Or.inl hr))).elim
  | some out =>
    exact ⟨out, rfl, decodedLists_complete interp hok W coins out hr hno⟩

noncomputable section

theorem tape_abort_le
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (W : Fin 29 → InitialWord K) :
    mean (fun H : InitialTape K 149 × FinalTape K 149 =>
      indicator (tapeFailed (runTape interp hok W H.1))) ≤
      29 * ((1025 : ℚ) * 112 * (1/2)^149) := by
  have h := AspisR1.FixedInputBankUnionBound.bank_union_le
    (fun (lane : Fin 29) (H0 : InitialTape K 149) =>
      Roots.initial interp hok (P31^8) 149 (initialPoints (W lane))
        (initialPoints_size (W lane)) (initialPoints_distinct (W lane)) H0)
    (fun (j : Fin 0) (_ : FinalTape K 149) => (Fin.elim0 j : Option (List (List K))))
    ((1025 : ℚ) * 112 * (1/2)^149) 0
    (fun lane => Roots.initial_abort_le interp hok (P31^8) 149 (initialPoints (W lane))
      (initialPoints_size (W lane)) (initialPoints_distinct (W lane))
      GSConcreteByteDecoderBank.field_card GSConcreteByteDecoderBank.field_odd)
    (fun j => Fin.elim0 j)
  have heq : (fun H : InitialTape K 149 × FinalTape K 149 =>
      indicator (tapeFailed (runTape interp hok W H.1))) =
      (fun H : InitialTape K 149 × FinalTape K 149 =>
        indicator (∃ i : Fin 29 ⊕ Fin 0,
          Sum.elim
            (fun lane => Roots.initial interp hok (P31^8) 149 (initialPoints (W lane))
              (initialPoints_size (W lane)) (initialPoints_distinct (W lane)) H.1)
            (fun j => (Fin.elim0 j : Option (List (List K)))) i = none)) := by
    funext H
    congr 1
    apply propext
    constructor
    · rintro ⟨lane, hnone⟩
      exact ⟨Sum.inl lane, hnone⟩
    · rintro ⟨i, hnone⟩
      rcases i with lane | j
      · exact ⟨lane, hnone⟩
      · exact Fin.elim0 j
  rw [heq]
  simpa only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero] using h

theorem failure_small
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (W : Fin 29 → InitialWord K) :
    mean (fun coins : Coins => indicator (failed interp hok W coins)) < (1/2 : ℚ)^126 := by
  have hb : mean (fun H : InitialTape K 149 × FinalTape K 149 =>
      indicator (tapeFailed (runTape interp hok W H.1))) < (1/2 : ℚ)^127 := by
    apply lt_of_le_of_lt (tape_abort_le interp hok W)
    norm_num
  have hf : mean (fun H : GSRejectingSamplerDecoderBank.FlatTape K =>
      indicator (tapeFailed (runTape interp hok W (flatBank K (1025*112) (256*112) 149 H).1))) <
      (1/2 : ℚ)^127 := by
    have he := mean_flatBank (K := K) (1025*112) (256*112) 149
      (fun H => indicator (tapeFailed (runTape interp hok W H.1)))
    exact he.trans_lt hb
  have hmass : ∀ H, mean (fun x : Coins => indicator (actualWidePairSamplerTape 21377328 x = some H)) ≤
      1 / (Fintype.card (GSRejectingSamplerDecoderBank.FlatTape K) : ℚ) := by
    simpa only [actualPairedTapeSampler] using
      actualPairedTape_output_mass_le_uniform 21377328
  have hc := AspisR1.FiniteOptionSamplerComposition.failure_le_rejection_add_uniform
    (actualWidePairSamplerTape 21377328)
    (fun H => tapeFailed (runTape interp hok W (flatBank K (1025*112) (256*112) 149 H).1))
    hmass
  change mean (fun coins : Coins => indicator (failed interp hok W coins)) ≤ _ at hc
  calc
    _ ≤ _ := hc
    _ ≤ (1/2 : ℚ)^467 + (1/2 : ℚ)^127 :=
      add_le_add actualWidePairSamplerTape_reject_concrete (le_of_lt hf)
    _ < (1/2 : ℚ)^126 := by
      have hp : (1/2 : ℚ)^467 ≤ (1/2 : ℚ)^128 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      calc
        _ ≤ (1/2 : ℚ)^128 + (1/2 : ℚ)^127 := add_le_add hp le_rfl
        _ < _ := by norm_num

#check @run
#check @failed
#check @decodedLists
#check @decodedLists_eq_Close
#check @decodedLists_complete
#check @not_failed_complete
#check @failure_small

#print axioms run
#print axioms decodedLists_eq_Close
#print axioms decodedLists_complete
#print axioms not_failed_complete
#print axioms failure_small

end
end AspisRRFastDec.Bank
