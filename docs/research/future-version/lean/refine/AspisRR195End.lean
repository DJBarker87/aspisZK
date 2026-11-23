import AspisRR195Arms

/-! Round 195, item 3: `Round80.Outside2` for `N` calls, averaged over the tape and
the lazily sampled oracle, with an explicit constant, and its use in round 191's
consumer `RR_end_collision_partition_N`.

`average_outside`: for `n <= 256` calls, every campaign `C : CampN n`, decoder `D`
and budgets `Q m` on the number of log entries (of every origin: adversary,
sampler, simulator) before call `m`, valid for every oracle and tape,
`mean_t mass (genN (extTape t) C D) (Outside2 D) <= sum_m Q m * (1 + 262144) / 2^256`.
The count includes the honest entries of the earlier calls because the
pre-sampled answers at call `m`'s derivation addresses are compared with every
entry of the view; no lemma is proved that honest simulator reads are never
derivation addresses. `average_outside_target` is the same statement as
`Round154.AverageOutsideTarget`. `RR_end_collision_partition_N_average` is round
191's consumer averaged over the tape, with the Outside term replaced by this
bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round195
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round193 AspisRR.Round194
attribute [local instance] Classical.propDecidable

/-- Complete-oracle form: for every background oracle `H`, the mean over the tape
and the pre-sampled answers of `Outside2`. -/
theorem pointwise_outside {n : Nat} (hn : n ≤ 256) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (Q : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Q m) :
    mean (fun τ : Fin n → Coord =>
      if Round80.Outside2 D (run (Ktau H τ) (genN (tapeOf τ) C D)) then (1 : ℚ) else 0) ≤
      ∑ m : Fin n, ((Q m : ℚ) + (KK : ℚ) * Q m) / (2 : ℚ)^256 := by
  have sub : ∀ τ : Fin n → Coord,
      (if Round80.Outside2 D (run (Ktau H τ) (genN (tapeOf τ) C D)) then (1 : ℚ) else 0) ≤
        ∑ m : Fin n, (if (hitA C H τ m.val ∨ hitB C H τ m) then (1 : ℚ) else 0) := by
    intro τ
    by_cases out : Round80.Outside2 D (run (Ktau H τ) (genN (tapeOf τ) C D))
    · obtain ⟨m, hm, pos, hpos, mem⟩ := outside_reduce (tapeOf τ) C D (Ktau H τ) out
      have hposK : pos < KK := by norm_num [KK] at hpos ⊢; omega
      have kt : Ktau H τ (deriveN (tapeOf τ) m pos) = (τ ⟨m, hm⟩).2 ⟨pos, hposK⟩ :=
        Ktau_at hn H τ ⟨m, hm⟩ ⟨pos, hposK⟩
      have good : (hitA C H τ m ∨ hitB C H τ ⟨m, hm⟩) := by
        by_cases hA : hitA C H τ m
        · exact Or.inl hA
        · right
          have nh : ∀ e ∈ (What C H τ m).1, ¬ inD τ m e.1 := fun e he hin => hA ⟨e, he, hin⟩
          have eqv := view_eq_of_no_hit C D H τ m nh
          rw [eqv, kt] at mem
          exact ⟨⟨pos, hposK⟩, mem⟩
      rw [if_pos out]
      have one := Finset.single_le_sum (f := fun m' : Fin n =>
        (if (hitA C H τ m'.val ∨ hitB C H τ m') then (1 : ℚ) else 0))
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ (⟨m, hm⟩ : Fin n))
      simp only [] at one
      rw [if_pos good] at one
      exact one
    · rw [if_neg out]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have msum : mean (fun τ : Fin n → Coord => ∑ m : Fin n,
      (if (hitA C H τ m.val ∨ hitB C H τ m) then (1 : ℚ) else 0)) =
      ∑ m : Fin n, mean (fun τ : Fin n → Coord =>
        (if (hitA C H τ m.val ∨ hitB C H τ m) then (1 : ℚ) else 0)) := by
    simp only [mean, Finset.sum_div]
    rw [Finset.sum_comm]
  calc _ ≤ mean (fun τ : Fin n → Coord => ∑ m : Fin n,
          (if (hitA C H τ m.val ∨ hitB C H τ m) then (1 : ℚ) else 0)) := FS.mean_mono sub
    _ = _ := msum
    _ ≤ _ := Finset.sum_le_sum (fun m _ =>
        arms_bound hn C H m (Q m) (fun H' t => budget H' t m m.isLt))

/-- Item 3: `Outside2` for `n <= 256` calls, averaged over the tape and the lazily
sampled oracle. -/
theorem average_outside {n : Nat} (hn : n ≤ 256) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Q m) :
    mean (fun t : Fin n → State => Round154.mass (genN (extTape t) C D) (Round80.Outside2 D)) ≤
      ∑ m : Fin n, ((Q m : ℚ) + (KK : ℚ) * Q m) / (2 : ℚ)^256 :=
  average_mass_le hn C D (Round80.Outside2 D) _ (fun H => pointwise_outside hn C D H Q budget)

/-- The same statement as `Round154.AverageOutsideTarget` on the `N`-call trees. -/
theorem average_outside_target {n : Nat} (hn : n ≤ 256) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Q m) :
    Round154.AverageOutsideTarget (fun t : Fin n → State => genN (extTape t) C D) D
      (∑ m : Fin n, ((Q m : ℚ) + (KK : ℚ) * Q m) / (2 : ℚ)^256) := by
  unfold Round154.AverageOutsideTarget Round154.averageMass
  exact average_outside hn C D Q budget

#print axioms pointwise_outside
#print axioms average_outside
#print axioms average_outside_target
end AspisRR.Round195
end
