import AspisRRKSDomainInput
import AspisRRScopePrefetch
import R1VerifierCallBudget

/-! A diagnostic for the exact event required by the proposed charge split.
Removing the chronology condition from selectedInputConflict makes a different
event: ordinary duplex chaining satisfies it with probability one. This is
not a counterexample to a KS bound for a concretely restricted simulator. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisRR.ScopePrefetch
attribute [local instance] Classical.propDecidable

/-- Literal input-state overlap, WITHOUT the chronology violation required
by selectedInputConflict. Both origins still occur in the complete log. -/
def selectedInputOverlap {O : Type}
    (sim final : View Bytes State O → List (Bytes × State))
    (r : View Bytes State O) : Prop :=
  ∃ b ∈ sim r, ∃ a ∈ final r,
    b ∈ r.1 ∧ a ∈ r.1 ∧ b.1.take 32 = bytes a.2

/-- The last read of the three-read transcript consumes the second answer.
The selectors are evaluated only on the completed run. -/
theorem prefetch_input_overlap (H : Bytes → State) (pub : Bytes) (root : State) :
    selectedInputOverlap (fun r => r.1.drop 2) (fun r => r.1.take 2)
      (eval H (prefetch pub root)) := by
  let u := H (RawTranscriptFrameBytes.publicInit pub root)
  let v := H (RawTranscriptFrameBytes.rowZero u)
  let w := H (squeeze (bytes v))
  rw [prefetch_trace]
  refine ⟨(squeeze (bytes v),w), ?_, (RawTranscriptFrameBytes.rowZero u,v), ?_, ?_, ?_, ?_⟩
  · simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false]
    rfl
  · simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (Or.inl rfl)
  · simp [squeeze, bytes_length]

/-- All three reads are counted; no suffix, cached query or materialization
is omitted. This is far below the proposed Q_H+Q_S+1111 budget. -/
theorem prefetch_total_budget (pub : Bytes) (root : State) (H : Bytes → State) :
    firstReads emptyTable (eval H (prefetch pub root)).1 ≤ 0 + 3 + 1111 := by
  have h := VerifierCallBudget.firstReads_le_length emptyTable
    (eval H (prefetch pub root)).1
  rw [prefetch_trace] at h
  exact h.trans (by norm_num)

/-- The literal overlap union has mass one, not a birthday-sized mass. -/
theorem prefetch_overlap_mass (pub : Bytes) (root : State) :
    lazyMean (prefetch pub root) emptyTable (fun r => indicator
      (selectedInputOverlap (fun r => r.1.drop 2) (fun r => r.1.take 2) r)) = 1 := by
  apply le_antisymm
  · apply le_trans (AllAddressFiatShamir.lazyMean_mono_of_eval
      (prefetch pub root) _ (fun _ => 1) ?_) (by rw [lazyMean_const])
    intro H
    simp only [indicator, if_pos (prefetch_input_overlap H pub root)]
    exact le_refl _
  · apply le_trans (b := lazyMean (prefetch pub root) emptyTable (fun _ => 1))
    · rw [lazyMean_const]
    · apply AllAddressFiatShamir.lazyMean_mono_of_eval
      intro H
      simp only [indicator, if_pos (prefetch_input_overlap H pub root)]
      exact le_refl _

/-- Thus the unqualified input-overlap union cannot be bounded by the
round-13 kappa term, even under its full-log budget. A source-derived scope
and cross-statement separation argument is necessary before that step. -/
theorem input_overlap_not_bounded_by_kappa (pub : Bytes) (root : State) :
    ¬ lazyMean (prefetch pub root) emptyTable (fun r => indicator
      (selectedInputOverlap (fun r => r.1.drop 2) (fun r => r.1.take 2) r)) ≤
        BinCombinedMerkleCollision.kappa (0 + 3 + 1111) := by
  rw [prefetch_overlap_mass]
  norm_num [BinCombinedMerkleCollision.kappa]

/-- A consistent, budgeted oracle run exhibits ordinary overlap OUTSIDE
Coll. This refutes unrestricted overlap-to-Coll containment itself, without
assuming any random-oracle injectivity or simulator conformance contract. -/
theorem overlap_outside_collision (iv : State) (pub : Bytes) (root : State) :
    ∃ H : Bytes → State,
      selectedInputOverlap (fun r => r.1.drop 2) (fun r => r.1.take 2)
        (eval H (prefetch pub root)) ∧
      ¬ BinCombinedMerkleCollision.Coll iv (0 + 3 + 1111)
        (eval H (prefetch pub root)) := by
  by_contra missing
  apply input_overlap_not_bounded_by_kappa pub root
  apply le_trans _ (BinCombinedMerkleCollision.mass iv _ (prefetch pub root)
    (prefetch_total_budget pub root))
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  have coll : BinCombinedMerkleCollision.Coll iv (0 + 3 + 1111)
      (eval H (prefetch pub root)) := by
    by_contra outside
    exact missing ⟨H, prefetch_input_overlap H pub root, outside⟩
  simp only [indicator, if_pos (prefetch_input_overlap H pub root), if_pos coll]
  exact le_refl _

#check @overlap_outside_collision
#print axioms overlap_outside_collision
#check @prefetch_input_overlap
#print axioms prefetch_input_overlap
#check @prefetch_total_budget
#print axioms prefetch_total_budget
#check @prefetch_overlap_mass
#print axioms prefetch_overlap_mass
#check @input_overlap_not_bounded_by_kappa
#print axioms input_overlap_not_bounded_by_kappa
end AspisRR.KSDomain
end
