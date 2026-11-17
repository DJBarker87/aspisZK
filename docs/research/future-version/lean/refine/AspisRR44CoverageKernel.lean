import AspisRR33CoverageKernel
import AspisRR42InstanceProvenance
import AspisRR40FixedObserver

/-! Round 44: conditional kernels with the historical 264*k envelope.
These are finite counting results. They do not identify accepted reuse with
an envelope, or supply the chronological Q22/label laws of VisitTrace. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.Round44
open FS FS2 AspisRR.RootCoverage
attribute [local irreducible] Nat.choose

/-- k counts actual saving calls for one instance, not roots or attempts. -/
def coverage (k : Nat) : ℚ :=
  (Nat.choose (264*k) 22 : ℚ) / Nat.choose 262144 22

attribute [local irreducible] coverage Rat.add Rat.div Rat.ofInt

theorem coverage_nonneg (k : Nat) : 0 ≤ coverage k := by
  unfold coverage
  positivity

/-- Pointwise monotonicity in the historical union cardinality. -/
theorem coverage_le (k : Nat) (opened : Finset (Fin 262144))
    (cap : opened.card ≤ 264*k) :
    ((covered 22 opened).card : ℚ) / (choices (Pos := Fin 262144) 22).card ≤
      coverage k := by
  rw [reused_root_coverage]
  unfold coverage
  simp only [Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose 22 cap

/-- Arbitrary pre-candidate histories, normalized separately for each
candidate. The selected root and its union are fixed before the Q22 draw. -/
theorem conditional_coverage {History Root : Type} [Fintype History]
    (k : Nat) (weight : History → ℚ) (nonnegative : ∀ h, 0 ≤ weight h)
    (normalized : ∑ h, weight h = 1)
    (chosen : History → Root) (opened : History → Root → Finset (Fin 262144))
    (cap : ∀ h, (opened h (chosen h)).card ≤ 264*k) :
    (∑ h, weight h *
      ((covered 22 (opened h (chosen h))).card : ℚ) /
        (choices (Pos := Fin 262144) 22).card) ≤ coverage k := by
  calc
    _ = ∑ h, weight h *
        (((covered 22 (opened h (chosen h))).card : ℚ) /
          (choices (Pos := Fin 262144) 22).card) := by
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ ∑ h, weight h * coverage k := Finset.sum_le_sum
      (fun h _ => mul_le_mul_of_nonneg_left
        (coverage_le k _ (cap h)) (nonnegative h))
    _ = coverage k := by rw [← Finset.sum_mul, normalized, one_mul]

/-- Generalization of Round33.coverage_campaign. Candidate-count and law
attachment to a concrete execution remain separate from this finite sum. -/
theorem coverage_campaign {Candidate History Root : Type} [Fintype History]
    (k : Nat) (candidates : Finset Candidate) (Q_H : Nat)
    (count : candidates.card ≤ Q_H+1)
    (weight : Candidate → History → ℚ)
    (nonnegative : ∀ i h, 0 ≤ weight i h)
    (normalized : ∀ i, ∑ h, weight i h = 1)
    (chosen : Candidate → History → Root)
    (opened : Candidate → History → Root → Finset (Fin 262144))
    (cap : ∀ i h, (opened i h (chosen i h)).card ≤ 264*k) :
    (∑ i ∈ candidates, ∑ h, weight i h *
      ((covered 22 (opened i h (chosen i h))).card : ℚ) /
        (choices (Pos := Fin 262144) 22).card) ≤ ((Q_H:ℚ)+1)*coverage k := by
  calc
    _ ≤ ∑ _i ∈ candidates, coverage k := Finset.sum_le_sum (fun i _ =>
      conditional_coverage k (weight i) (nonnegative i) (normalized i)
        (chosen i) (opened i) (cap i))
    _ = (candidates.card:ℚ)*coverage k := by simp
    _ ≤ ((Q_H:ℚ)+1)*coverage k := mul_le_mul_of_nonneg_right
      (by exact_mod_cast count) (coverage_nonneg k)

/-- SHA-256 only: ONE uniform missing label in one history. This uses the
existing opening-envelope bound, and does not model Poseidon2 labels. -/
theorem sha256_envelope (k Q : Nat) (opened : Finset (Fin 262144))
    (G : Finset (Fin (2^256))) (guesses : G.card ≤ Q)
    (cap : opened.card ≤ 264*k) :
    ((openingEnvelope 22 opened G).card : ℚ) /
      ((choices (Pos := Fin 262144) 22).card * ((2:ℚ)^256)) ≤
      coverage k + (Q:ℚ)/(2:ℚ)^256 := by
  have bound := aspis_reused_root_opening_bound Q opened G guesses
  have mono : (Nat.choose opened.card 22 : ℚ) / Nat.choose 262144 22 ≤ coverage k := by
    unfold coverage
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_choose 22 cap
  calc
    _ ≤ (Nat.choose opened.card 22 : ℚ) / Nat.choose 262144 22 +
        (Q:ℚ)/(2:ℚ)^256 := bound
    _ ≤ coverage k + (Q:ℚ)/(2:ℚ)^256 :=
      add_le_add_right mono ((Q:ℚ)/(2:ℚ)^256)

/-- Actual fixed-observer accepted reuse yields a parsed tree and a receipt
in an actual VisitTrace invocation. This proves receipt attachment only;
no save-instance or coverage conclusion is inserted as a premise. -/
theorem accepted_reuse_receipt
    (T : AspisRR.VisitTrace.Trace PVSim.Round23.Run (AspisRR.Outcome × Bool))
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (coins : AspisRR.HonestIdeal.Coins)
    (accepted : AspisRR.RootSplit.ReusedAccept (AspisRR.Round40.own T)
      (AspisV8R19.MemoizedProgramLaw.eval H (AspisRR.VisitTrace.erase T)) coins) :
    ∃ p, AspisOneTx.parseSummed
        (AspisV8R19.MemoizedProgramLaw.eval H (AspisRR.VisitTrace.erase T)).2.1.forgery.stored = some p ∧
      ∃ tree < 3, ∃ v ∈ (AspisRR.VisitTrace.run H T).2.2.2,
        AspisR1.OraclePortBatchDraft.committedRoot p tree ∈
          (PVSim.Round23.drawn v.publicInput v.history v.call).roots := by
  obtain ⟨p, parsed, tree, bound, member⟩ := accepted.2.2
  change AspisR1.OraclePortBatchDraft.committedRoot p tree ∈
    AspisRR.Round37.produced T PVSim.Round23.drawn
      (AspisV8R19.MemoizedProgramLaw.eval H (AspisRR.VisitTrace.erase T)) at member
  rw [AspisRR.Round37.produced_at] at member
  obtain ⟨v, invoked, receipt⟩ := List.mem_flatMap.mp member
  exact ⟨p, parsed, tree, bound, v, invoked, receipt⟩

#print axioms accepted_reuse_receipt
#check @accepted_reuse_receipt
#print axioms coverage_nonneg
#print axioms coverage_le
#print axioms conditional_coverage
#print axioms coverage_campaign
#print axioms sha256_envelope
#check @coverage_nonneg
#check @coverage_le
#check @conditional_coverage
#check @coverage_campaign
#check @sha256_envelope
end AspisRR.Round44
end
