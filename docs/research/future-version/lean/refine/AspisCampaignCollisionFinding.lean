import AspisCollisionConsistency
import AspisSecondFoldConflict
import BinCombinedMerkleCollision

/-! A payload disagreement is not, by itself, a collision. The witness below
uses the exact charged event, and logs both disagreeing leaf preimages.
This is a model-level boundary finding, not an admitted InputImage execution. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.CollisionFinding
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open OraclePortCompactDraft OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

/-- Only the relevant physical opening bytes are needed for this boundary test. -/
def conflicting : Parsed :=
  ⟨List.replicate 10055 0 ++ List.replicate 832 0 ++
    (List.replicate 672 0 ++ (1 :: List.replicate 159 0)), []⟩

 theorem conflicting_openings :
    opening conflicting 0 = List.replicate 832 0 ∧
    opening conflicting 1 = List.replicate 672 0 ++ (1 :: List.replicate 159 0) := by
  constructor
  · change (((List.replicate 10055 (0 : Fin 256) ++ List.replicate 832 0) ++
        (List.replicate 672 0 ++ (1 :: List.replicate 159 0))).drop 10055).take 832 = _
    rw [List.append_assoc, List.drop_left' (List.length_replicate ..)]
    exact List.take_left' (List.length_replicate ..)
  · change (((List.replicate 10055 (0 : Fin 256) ++ List.replicate 832 0) ++
        (List.replicate 672 0 ++ (1 :: List.replicate 159 0))).drop 10887).take 832 = _
    rw [List.drop_left' (show (List.replicate 10055 (0 : Fin 256) ++
      List.replicate 832 0).length = 10887 by
        simp only [List.length_append, List.length_replicate])]
    apply List.take_of_length_le
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega


 theorem conflicting_payloads :
    slice (opening conflicting 0) 672 128 ≠ slice (opening conflicting 1) 672 128 := by
  rw [conflicting_openings.1, conflicting_openings.2]
  have left : slice (List.replicate 832 (0 : Fin 256)) 672 128 =
      List.replicate 128 0 := by
    simp only [slice, List.drop_replicate, List.take_replicate, Nat.reduceSub,
      Nat.min_eq_left (by omega : 128 ≤ 160)]
  have right : slice (List.replicate 672 (0 : Fin 256) ++ (1 :: List.replicate 159 0))
      672 128 = 1 :: List.replicate 127 0 := by
    simp only [slice, List.drop_append, List.length_replicate, List.drop_replicate,
      Nat.sub_self, List.replicate_zero, List.nil_append, List.drop_zero,
      List.take_succ_cons, List.take_replicate, Nat.min_eq_left (by omega : 127 ≤ 159)]
  rw [left, right]
  intro eq
  have heads := congrArg List.head? eq
  simp only [show List.replicate 128 (0 : Fin 256) = 0 :: List.replicate 127 0 from
    List.replicate_succ, List.head?_cons, Option.some.injEq] at heads
  exact (by decide : (0 : Fin 256) ≠ 1) heads


/-- Both full preimages are actually queried, even though they name the same
parent. A hash interface does not enforce Merkle authentication. -/
def pairProgram : Program Bytes State Unit :=
  .ask (leaf conflicting 2 0) fun _ =>
    .ask (leaf conflicting 2 1) fun _ => .done ()

 theorem pair_budget (H : Bytes → State) :
    firstReads emptyTable (eval H pairProgram).1 ≤ 2 := by
  simp [pairProgram, eval, firstReads]
  split_ifs <;> omega

/-- The existing collision mass theorem itself guarantees a collision-free
oracle for these two literal reads. This does not assume collision resistance. -/
 theorem pair_clean_exists : ∃ H : Bytes → State,
    ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv 2
      (eval H pairProgram) := by
  by_contra absent
  have all : ∀ H : Bytes → State,
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv 2
        (eval H pairProgram) := by
    simpa only [not_exists, not_not] using absent
  have lower : (1 : ℚ) ≤ lazyMean pairProgram emptyTable
      (fun v => indicator (BinCombinedMerkleCollision.Coll
        SelectedTranscriptParams.params.iv 2 v)) := by
    rw [← lazyMean_const pairProgram emptyTable (1 : ℚ)]
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    simp [all H, indicator]
  have upper := BinCombinedMerkleCollision.mass SelectedTranscriptParams.params.iv
    2 pairProgram pair_budget
  have strict : BinCombinedMerkleCollision.kappa 2 < 1 := by
    norm_num [BinCombinedMerkleCollision.kappa]
  exact (not_le_of_gt strict) (lower.trans upper)

/-- No premises: injective sibling queries, unequal physical payloads, and
both literal leaf reads on a log outside the campaign's actual collision
predicate. No successful authentication or complete caller is claimed. -/
 theorem inconsistent_pair_without_charged_collision :
    Function.Injective AspisRefine.secondSiblingQueries ∧
    index AspisRefine.secondSiblingQueries 2 0 = index AspisRefine.secondSiblingQueries 2 1 ∧
    slice (opening conflicting 0) 672 128 ≠ slice (opening conflicting 1) 672 128 ∧
    ∃ H : Bytes → State,
      Read (eval H pairProgram).1 (leaf conflicting 2 0) ∧
      Read (eval H pairProgram).1 (leaf conflicting 2 1) ∧
      ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv 2
        (eval H pairProgram) := by
  refine ⟨AspisRefine.second_sibling_injective, rfl, conflicting_payloads, ?_⟩
  obtain ⟨H,clean⟩ := pair_clean_exists
  refine ⟨H,?_,?_,clean⟩ <;> simp [Read, pairProgram, eval]

set_option pp.fullNames true
#check @conflicting_openings
#print axioms conflicting_openings
#check @conflicting_payloads
#print axioms conflicting_payloads
#check @pair_budget
#print axioms pair_budget
#check @pair_clean_exists
#print axioms pair_clean_exists
#check @inconsistent_pair_without_charged_collision
#print axioms inconsistent_pair_without_charged_collision
end AspisCampaign.CollisionFinding
end
