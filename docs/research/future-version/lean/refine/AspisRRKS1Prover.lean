import AspisRR207Terminal

/-! RR-KS round 1, item 2: FreshKS at the N-call trace length.

For every campaign `C : CampN n` (honest calls and adversary reads in any order, any submitted
input), the erased `N`-call run `genN tape C D` has the extractor view of a SINGLE-PASS prover:
the prover that runs the erased game and outputs the submitted input.  Round 190's
generic steps (`single_pass_KS`, `freshKS_le_single`, `queryScan_nonneg`) then apply
unchanged.  The only `N`-dependent step is the length of the prover's log, from round 203's
block count.  Nothing constrains what the adversary submits or queries; `Q_H` bounds only its
read count (`AdvReads`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS1
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round190 AspisRR.Round191 AspisRR.Round196 AspisRR.Round203
attribute [local instance] Classical.propDecidable

/-- The prover of the knowledge-soundness endpoint for an `N`-call campaign: the erased game,
then the submitted input. -/
def prodN {n : Nat} (tape : Nat → State) (C : CampN n) : Prover :=
  bind (erase (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
    (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)) fun o => .done o.forgery

theorem prodN_eval {n : Nat} (tape : Nat → State) (C : CampN n) (H : Bytes → State) :
    eval H (prodN tape C) =
      ((run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).1,
       (run H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1.forgery) := by
  have proj := run_projection H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
    Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  simp only [prodN, eval_bind, eval, List.append_nil, ← proj]

/-- The extractor view of the erased `N`-call run is the single-pass view of `prodN`. -/
theorem gen_run_view_N {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    AspisRR.extractorView (eval H (erase (genN tape C D))) = singleView D (prodN tape C) H := by
  have e : eval H (erase (genN tape C D)) = eval H (AspisRR.experiment D AspisR33.dV_aspisR33
      (erase (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))) := by
    unfold genN
    rw [VisitTrace.erase_experiment]
  rw [e]
  unfold AspisRR.extractorView singleView
  rw [AspisR33.HitMass.original_eval, prodN_eval]
  have proj := run_projection H (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape
    Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)
  simp only [AspisRR.experiment, eval_bind, eval, List.append_nil, ← proj, view]

/-- The log of `prodN` has at most `traceLenN n + Q_H` entries when the adversary reads at most
`Q_H` times. -/
theorem prodN_length {n : Nat} (tape : Nat → State) (C : CampN n) (H : Bytes → State)
    (Q_H : Nat) (adv : AdvReads tape C H Q_H) :
    (eval H (prodN tape C)).1.length ≤ traceLenN n + Q_H := by
  obtain ⟨l, o, _, cnt, g⟩ := canon_facts tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl
  have bl := blocks_length tape H _ 0 g
  unfold AdvReads at adv
  unfold GR at l o
  rw [o] at adv
  rw [prodN_eval]
  dsimp only
  rw [l, bl, cnt]
  unfold traceLenN
  omega

theorem ksEps_nonneg (Q : Nat) : 0 ≤ ksEps Q := by
  have h1 : 0 ≤ AspisPerStep.RowStarts.capMax := AspisPerStep.RowStarts.capMax_nonneg
  have h2 : 0 ≤ AspisRowStarts40.verifierCharge40 := by
    unfold AspisRowStarts40.verifierCharge40
    apply List.sum_nonneg
    intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    unfold AspisRowStarts40.rowCharge40 AspisPerStep.RowStarts.rowCharge
    have a1 := AspisPerStep.RowStarts.classCap_nonneg m
    have a2 := AspisRowStarts40.finalCap_nonneg m
    split_ifs <;> linarith
  have h3 : (0:ℚ) ≤ BinCombinedMerkleCollision.kappa (Q+1111) := by
    unfold BinCombinedMerkleCollision.kappa
    positivity
  have h4 : (0:ℚ) ≤ (Q:ℚ) * AspisPerStep.RowStarts.capMax := by positivity
  unfold ksEps
  have h5 : (0:ℚ) ≤ 1/(2:ℚ)^126 := by positivity
  have h6 : (0:ℚ) ≤ 1/(2:ℚ)^454 := by positivity
  linarith

/-- FreshKS on the erased `N`-call run, at one tape and every oracle's read budget. -/
theorem freshKS_N_pointwise {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H) :
    lazyMean (erase (genN tape C D)) FS.emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN tape C D)))) ≤
      ksEps (traceLenN n + Q_H) := by
  have hq : ∀ H : Bytes → State, (eval H (prodN tape C)).1.length ≤ traceLenN n + Q_H :=
    fun H => prodN_length tape C H Q_H (adv H)
  have ks := single_pass_KS D (prodN tape C) _ hq
  have mono := freshKS_le_single (genN tape C D) (prodN tape C) D
    (Round47.own (genN tape C D)) (fun H => gen_run_view_N tape C D H)
  have := queryScan_nonneg
  linarith

/-- The mean over injective tapes of the FreshKS score of the `N`-call run is at most the
knowledge-soundness endpoint at trace length `traceLenN n + Q_H`. -/
theorem mean_freshKS_N {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (Q_H : Nat)
    (advBudget : AdvBudgetN C Q_H) :
    mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤ ksEps (traceLenN n + Q_H) := by
  have hpt : ∀ t : Fin n → State,
      (if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) ≤ ksEps (traceLenN n + Q_H) := by
    intro t
    by_cases h : Function.Injective t
    · rw [if_pos h]
      exact freshKS_N_pointwise (extTape t) C D Q_H (fun H => advBudget t h H)
    · rw [if_neg h]
      exact ksEps_nonneg _
  exact (mean_mono hpt).trans (le_of_eq (mean_const _))

theorem traceLenN_two : traceLenN 2 = 1573014 := rfl

#print axioms gen_run_view_N
#print axioms prodN_length
#print axioms ksEps_nonneg
#print axioms freshKS_N_pointwise
#print axioms mean_freshKS_N
#print axioms traceLenN_two
end AspisRR.RoundKS1
end
