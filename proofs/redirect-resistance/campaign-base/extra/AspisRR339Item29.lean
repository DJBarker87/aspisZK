import AspisRR339Bound
import AspisRR338Law

/-! Round 339 (L1): the actual-law bound on `PrestartLeafRead`, seed-averaged, for the
item-29 instance. Statement: the mean over the seed tape of the lazy-oracle mass of the
corrected event is at most `candidatePrestartCharge Q_H k n`, that is
`(n * 262145 * totalReadBound + choose(n,2)) / 2^256`. FIXTURE SCOPE: every honest call is
at one fixed EMPTY public input, a transcript fixture, not a spend. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round339
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round324 AspisRR.Round331 AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem item29_prefix_budget {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H)
    (H' : Bytes → State) (τ : Fin n → Round196.Coord)
    (hg : Round196.GoodTape n (Round196.tapeOf τ)) (m : Fin n) :
    (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN item29Node (Round196.tapeOf τ))
      Round155.tape Round155.tape D (RoundKS14.decision RoundKS14.separatedNode) H' m.val C 0
      Round168.Fixed.initial).length ≤ totalReadBound Q_H k n := by
  have inj : Function.Injective (fun j => (τ j).1) := (Round196.goodTape_extTape _).mp hg
  have cut := Round328.item29_all_cut_count C D Q_H budget (fun j => (τ j).1) inj H'
  have len := congrArg List.length (Round72.cuts_log H'
    (genNK item29Node (Round196.extTape fun j => (τ j).1) C D
      (RoundKS14.decision RoundKS14.separatedNode)) [] [])
  simp only [List.length_map] at len
  have runEq := (blocks_run item29Node (Round196.tapeOf τ) C D
    (RoundKS14.decision RoundKS14.separatedNode) H').1
  calc _ ≤ ((blocksAt (Round196.sampleN (Round196.tapeOf τ)) (callCodeN item29Node
        (Round196.tapeOf τ)) Round155.tape Round155.tape D
        (RoundKS14.decision RoundKS14.separatedNode) H' C 0 Round168.Fixed.initial).flatMap
        KBlk.log).length :=
        preLog_length_le _ _ _ _ D _ H' m.val C 0 _
    _ = (run H' (genNK item29Node (Round196.tapeOf τ) C D
          (RoundKS14.decision RoundKS14.separatedNode))).1.length := by rw [runEq]; rfl
    _ = _ := len.symm
    _ ≤ _ := cut

theorem item29_prestart_bound {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H) :
    mean (fun t : Fin n → State =>
      Round338.item29PrestartMass (Round196.extTape t) C D) ≤
      Round338.candidatePrestartCharge Q_H k n := by
  refine le_trans (Round338.average_with_seed_collisions _
    (fun t => Round338.item29_prestart_mass_cap (Round196.extTape t) C D)) ?_
  unfold Round338.candidatePrestartCharge
  refine add_le_add ?_ (le_refl _)
  rw [Round338.item29_prestart_presampling C D]
  refine le_trans (AspisRR.Round195.lazyMean_family_bound
    (fun τ : Fin n → Round196.Coord => Round338.blockProgram
      (Round196.sampleN (Round196.tapeOf τ)) (callCodeN item29Node (Round196.tapeOf τ))
      Round155.tape Round155.tape D (RoundKS14.decision RoundKS14.separatedNode) C 0
      Round168.Fixed.initial)
    (fun τ => Round196.tabOf τ)
    (fun τ r => if Function.Injective (fun j => (τ j).1) then
      (if Round338.PrestartLeafRead item29Node 262144 r.2 then (1:ℚ) else 0) else 0)
    ((n:ℚ) * 262145 * totalReadBound Q_H k n / (2:ℚ)^256) ?_) (le_refl _)
  intro H
  have e : ∀ τ : Fin n → Round196.Coord,
      (if Function.Injective (fun j => (τ j).1) then
        (if Round338.PrestartLeafRead item29Node 262144
          (eval (complete (Round196.tabOf τ) H) (Round338.blockProgram
            (Round196.sampleN (Round196.tapeOf τ)) (callCodeN item29Node (Round196.tapeOf τ))
            Round155.tape Round155.tape D (RoundKS14.decision RoundKS14.separatedNode) C 0
            Round168.Fixed.initial)).2
          then (1:ℚ) else 0) else 0) =
      (if Round196.GoodTape n (Round196.tapeOf τ) ∧ Round338.PrestartLeafRead item29Node 262144
        (blocksAt (Round196.sampleN (Round196.tapeOf τ)) (callCodeN item29Node (Round196.tapeOf τ))
          Round155.tape Round155.tape D (RoundKS14.decision RoundKS14.separatedNode)
          (Round196.Ktau H τ) C 0 Round168.Fixed.initial) then (1:ℚ) else 0) := by
    intro τ
    have gi : Round196.GoodTape n (Round196.tapeOf τ) ↔ Function.Injective (fun j => (τ j).1) :=
      Round196.goodTape_extTape _
    rw [Round338.blockProgram_eval]
    by_cases h : Function.Injective (fun j => (τ j).1)
    · simp only [h, gi.mpr h, true_and, if_true]
      rfl
    · have : ¬ Round196.GoodTape n (Round196.tapeOf τ) := fun hg => h (gi.mp hg)
      simp only [h, this, false_and, if_false]
  rw [mean_congr e]
  refine le_trans (prestart_background_bound item29Node C D
    (RoundKS14.decision RoundKS14.separatedNode) H (totalReadBound Q_H k n)
    (fun H' τ hg m => item29_prefix_budget C D Q_H budget H' τ hg m)) (le_of_eq ?_)
  norm_num [Round196.KK]
  ring

#print axioms item29_prefix_budget
#print axioms item29_prestart_bound
end AspisRR.Round339
end
