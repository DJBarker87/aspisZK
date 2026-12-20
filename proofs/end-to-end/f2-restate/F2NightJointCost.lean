import F2NightCloseCost

/-! Count the expansions of the initial-lane merge before support filtering
and deduplication. The counted merge returns the original ordered list. -/
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisR1.FiniteListCandidateMerge (advance run)
open AspisWide.GSRuntimeInitialDistanceEncoderBridge (initialRuntimeEncoder initialRuntimeEncoder_eq_released)
open AspisWide.GSRuntimeInitialJointKeepCore (runtimeKeep runtimeCandidates runtimeCandidates_length_le_100)
open AspisWide.GSConcreteInitialRuntimeJointCandidates (jointCandidates)

abbrev InitialTuple := Fin 29 → InitialMessage WideExact

def countAdvance (keep : Finset (Fin 29) → InitialTuple → Bool)
    (S : Finset (Fin 29)) (lane : Fin 29) (family : List InitialTuple)
    (decoded : List (InitialMessage WideExact)) : List InitialTuple × Nat :=
  let expanded := family.flatMap fun t => decoded.map (Function.update t lane)
  ((expanded.filter (keep (insert lane S))).dedup, expanded.length)

theorem countAdvance_length (keep : Finset (Fin 29) → InitialTuple → Bool)
    (S : Finset (Fin 29)) (lane : Fin 29) (family : List InitialTuple)
    (decoded : List (InitialMessage WideExact)) :
    (countAdvance keep S lane family decoded).2 = family.length * decoded.length := by
  induction family with
  | nil => simp only [countAdvance, List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons head tail ih =>
    simp only [countAdvance] at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

def countMerge (keep : Finset (Fin 29) → InitialTuple → Bool)
    (decoded : Fin 29 → List (InitialMessage WideExact))
    (S : Finset (Fin 29)) (family : List InitialTuple) :
    List (Fin 29) → List InitialTuple × Nat
  | [] => (family, 0)
  | lane :: rest =>
    let row := countAdvance keep S lane family (decoded lane)
    let next := countMerge keep decoded (insert lane S) row.1 rest
    (next.1, row.2 + next.2)

theorem countMerge_result (keep : Finset (Fin 29) → InitialTuple → Bool)
    (decoded : Fin 29 → List (InitialMessage WideExact)) (S : Finset (Fin 29))
    (family : List InitialTuple) (lanes : List (Fin 29)) :
    (countMerge keep decoded S family lanes).1 = run keep decoded S family lanes := by
  induction lanes generalizing S family with
  | nil => rfl
  | cons lane rest ih =>
    simp only [countMerge, ih, run]
    rfl

private theorem merge_append (keep : Finset (Fin 29) → InitialTuple → Bool)
    (decoded : Fin 29 → List (InitialMessage WideExact))
    (S : Finset (Fin 29)) (family : List InitialTuple) (before after : List (Fin 29)) :
    run keep decoded S family (before ++ after) =
      run keep decoded (S ∪ before.toFinset) (run keep decoded S family before) after := by
  induction before generalizing S family with
  | nil => simp [run]
  | cons lane rest ih =>
    simp only [List.cons_append, run, ih, List.toFinset_cons]
    rw [Finset.union_insert, Finset.insert_union]

abbrev releasedKeep := runtimeKeep initialRuntimeEncoder

theorem countMerge_from_prefix_le (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) (cap : Nat)
    (hcap : ∀ lane, (decoded lane).length ≤ cap) (before after : List (Fin 29)) :
    (countMerge (releasedKeep W) decoded before.toFinset
      (runtimeCandidates initialRuntimeEncoder W decoded before) after).2 ≤
        after.length * (100 * cap) := by
  induction after generalizing before with
  | nil => simp only [countMerge, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons lane rest ih =>
    have he : runtimeCandidates initialRuntimeEncoder W decoded (before ++ [lane]) =
        advance (releasedKeep W) before.toFinset lane
          (runtimeCandidates initialRuntimeEncoder W decoded before) (decoded lane) := by
      simp only [runtimeCandidates, merge_append, Finset.empty_union, run]
    have hs : (before ++ [lane]).toFinset = insert lane before.toFinset := by
      simp [List.toFinset_append]
    have hnext := ih (before ++ [lane])
    rw [he, hs] at hnext
    have hrow := runtimeCandidates_length_le_100 initialRuntimeEncoder initialRuntimeEncoder_eq_released
      W decoded before
    simp only [countMerge, countAdvance_length, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hrow (hcap lane)) hnext |>.trans_eq (Nat.add_comm _ _)

def countJoint (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) : List InitialTuple × Nat :=
  countMerge (releasedKeep W) decoded ∅ [0] (List.finRange 29)

theorem countJoint_result (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) :
    (countJoint W decoded).1 = jointCandidates W decoded :=
  countMerge_result _ _ _ _ _

private theorem countMerge_initial_le (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) (cap : Nat)
    (hcap : ∀ lane, (decoded lane).length ≤ cap) (lane : Fin 29) (rest : List (Fin 29)) :
    (countMerge (releasedKeep W) decoded ∅ [0] (lane :: rest)).2 ≤
      cap + rest.length * (100 * cap) := by
  have h := countMerge_from_prefix_le W decoded cap hcap [lane] rest
  simp only [List.toFinset_cons, List.toFinset_nil, runtimeCandidates, run] at h
  simp only [countMerge, countAdvance_length, List.length_singleton, Nat.one_mul]
  exact Nat.add_le_add (hcap lane) h

theorem countJoint_work (W : Fin 29 → InitialWord WideExact)
    (decoded : Fin 29 → List (InitialMessage WideExact)) (cap : Nat)
    (hcap : ∀ lane, (decoded lane).length ≤ cap) :
    (countJoint W decoded).2 ≤ 2801 * cap := by
  have hl : (List.finRange 29).length = 29 := List.length_finRange
  unfold countJoint
  generalize List.finRange 29 = lanes at hl ⊢
  cases lanes with
  | nil => contradiction
  | cons lane rest =>
    have hr : rest.length = 28 := by simpa using hl
    have h := countMerge_initial_le W decoded cap hcap lane rest
    rw [hr] at h
    exact h.trans_eq (by omega)

/-- A duplicate contributes twice before the filter and deduplication. -/
theorem countMerge_duplicates (W : Fin 29 → InitialWord WideExact)
    (lane : Fin 29) (m : InitialMessage WideExact) :
    (countMerge (releasedKeep W) (fun _ => [m, m]) ∅ [0] [lane]).2 = 2 := by
  simp only [countMerge, countAdvance_length, List.length_cons, List.length_nil]

#print axioms countAdvance_length
#print axioms countMerge_result
#print axioms countMerge_from_prefix_le
#print axioms countJoint_result
#print axioms countJoint_work
#print axioms countMerge_duplicates

end AspisE2E.F2Night
