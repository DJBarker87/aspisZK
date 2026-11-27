import AspisRR196_195Arms
import AspisRR196_Seeds
import AspisRR154Toy

/-! Round 196, item 2: `Round80.Outside2` for `N` calls, averaged over the tape and
the lazily sampled oracle, with an explicit constant, for every number of calls `n`.

`average_outside`: for every campaign `C : CampN n`, decoder `D` and budgets `Q m` on
the number of log entries (of every origin: adversary, sampler, simulator) before call
`m`, valid for every oracle and tape, the mean over the tapes with pairwise distinct
seeds of `mass (genN (extTape t) C D) (Outside2 D)` is at most
`sum_m Q m * (1 + 262144) / 2^256`. `average_outside_target` is the statement of
`Round154.AverageOutsideTarget` over all tapes, with the additional term
`C(n,2) / 2^256` for the tapes in which two calls draw the same seed (their mass is at
most 1). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- Complete-oracle form: for every background oracle `H`, the mean over the tape
and the pre-sampled answers of `Outside2`, on the tapes with distinct seeds. -/
theorem pointwise_outside {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (Q : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Q m) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Round80.Outside2 D (run (Ktau H τ) (genN (tapeOf τ) C D))
        then (1 : ℚ) else 0) ≤
      ∑ m : Fin n, ((Q m : ℚ) + (KK : ℚ) * Q m) / (2 : ℚ)^256 := by
  have sub : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Round80.Outside2 D (run (Ktau H τ) (genN (tapeOf τ) C D))
        then (1 : ℚ) else 0) ≤
        ∑ m : Fin n, (if GoodTape n (tapeOf τ) ∧ (hitA C H τ m.val ∨ hitB C H τ m)
          then (1 : ℚ) else 0) := by
    intro τ
    by_cases hh : GoodTape n (tapeOf τ) ∧
        Round80.Outside2 D (run (Ktau H τ) (genN (tapeOf τ) C D))
    · obtain ⟨hgd, out⟩ := hh
      obtain ⟨m, hm, pos, hpos, mem⟩ := outside_reduce (tapeOf τ) C D (Ktau H τ) out
      have hposK : pos < KK := by norm_num [KK] at hpos ⊢; omega
      have kt : Ktau H τ (deriveN (tapeOf τ) m pos) = (τ ⟨m, hm⟩).2 ⟨pos, hposK⟩ :=
        Ktau_at H τ hgd ⟨m, hm⟩ ⟨pos, hposK⟩
      have good : (hitA C H τ m ∨ hitB C H τ ⟨m, hm⟩) := by
        by_cases hA : hitA C H τ m
        · exact Or.inl hA
        · right
          have nh : ∀ e ∈ (What C H τ m).1, ¬ inD τ m e.1 := fun e he hin => hA ⟨e, he, hin⟩
          have eqv := view_eq_of_no_hit C D H τ m nh
          rw [eqv, kt] at mem
          exact ⟨⟨pos, hposK⟩, mem⟩
      rw [if_pos ⟨hgd, out⟩]
      have one := Finset.single_le_sum (f := fun m' : Fin n =>
        (if GoodTape n (tapeOf τ) ∧ (hitA C H τ m'.val ∨ hitB C H τ m') then (1 : ℚ) else 0))
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ (⟨m, hm⟩ : Fin n))
      simp only [] at one
      rw [if_pos ⟨hgd, good⟩] at one
      exact one
    · rw [if_neg hh]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have msum : mean (fun τ : Fin n → Coord => ∑ m : Fin n,
      (if GoodTape n (tapeOf τ) ∧ (hitA C H τ m.val ∨ hitB C H τ m) then (1 : ℚ) else 0)) =
      ∑ m : Fin n, mean (fun τ : Fin n → Coord =>
        (if GoodTape n (tapeOf τ) ∧ (hitA C H τ m.val ∨ hitB C H τ m) then (1 : ℚ) else 0)) := by
    simp only [mean, Finset.sum_div]
    rw [Finset.sum_comm]
  calc _ ≤ mean (fun τ : Fin n → Coord => ∑ m : Fin n,
          (if GoodTape n (tapeOf τ) ∧ (hitA C H τ m.val ∨ hitB C H τ m) then (1 : ℚ) else 0)) :=
        FS.mean_mono sub
    _ = _ := msum
    _ ≤ _ := Finset.sum_le_sum (fun m _ =>
        arms_bound C H m (Q m) (fun H' t => budget H' t m m.isLt))

theorem goodTape_extTape {n : Nat} (t : Fin n → State) :
    GoodTape n (extTape t) ↔ Function.Injective t := by
  unfold GoodTape
  constructor
  · intro h a b e
    exact h a b (by rw [extTape_at, extTape_at]; exact e)
  · intro h a b e
    rw [extTape_at, extTape_at] at e
    exact h e

/-- Item 2: `Outside2` for any number of calls, averaged over the tapes with distinct
seeds and the lazily sampled oracle. -/
theorem average_outside {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Q m) :
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then
        Round154.mass (genN (extTape t) C D) (Round80.Outside2 D) else 0) ≤
      ∑ m : Fin n, ((Q m : ℚ) + (KK : ℚ) * Q m) / (2 : ℚ)^256 :=
  average_mass_le C D (Round80.Outside2 D) _ (fun H => pointwise_outside C D H Q budget)

/-- The statement of `Round154.AverageOutsideTarget` on the `N`-call trees, over all
tapes, for every `n`: the Outside term plus the seed-collision term `C(n,2)/2^256`. -/
theorem average_outside_target {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Q m) :
    Round154.AverageOutsideTarget (fun t : Fin n → State => genN (extTape t) C D) D
      ((∑ m : Fin n, ((Q m : ℚ) + (KK : ℚ) * Q m) / (2 : ℚ)^256) +
        (n.choose 2 : ℚ) / (2 : ℚ)^256) := by
  unfold Round154.AverageOutsideTarget Round154.averageMass
  have pt : ∀ t : Fin n → State,
      Round154.mass (genN (extTape t) C D) (Round80.Outside2 D) ≤
        (if GoodTape n (extTape t) then
          Round154.mass (genN (extTape t) C D) (Round80.Outside2 D) else 0) +
        (if Function.Injective t then (0 : ℚ) else 1) := by
    intro t
    by_cases hg : Function.Injective t
    · have hg' : GoodTape n (extTape t) := (goodTape_extTape t).mpr hg
      rw [if_pos hg', if_pos hg]
      linarith
    · have hg' : ¬ GoodTape n (extTape t) := fun h => hg ((goodTape_extTape t).mp h)
      rw [if_neg hg', if_neg hg]
      have := Round154.Toy.mass_le_one (genN (extTape t) C D) (Round80.Outside2 D)
      linarith
  calc _ ≤ mean (fun t : Fin n → State =>
          (if GoodTape n (extTape t) then
            Round154.mass (genN (extTape t) C D) (Round80.Outside2 D) else 0) +
          (if Function.Injective t then (0 : ℚ) else 1)) := FS.mean_mono pt
    _ = mean (fun t : Fin n → State =>
          (if GoodTape n (extTape t) then
            Round154.mass (genN (extTape t) C D) (Round80.Outside2 D) else 0)) +
        mean (fun t : Fin n → State => (if Function.Injective t then (0 : ℚ) else 1)) :=
        mean_add' _ _
    _ ≤ _ := add_le_add (average_outside C D Q budget) (seeds_not_injective n)

#print axioms pointwise_outside
#print axioms goodTape_extTape
#print axioms average_outside
#print axioms average_outside_target
end AspisRR.Round196
end
