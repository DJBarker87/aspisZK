import AspisRR175Reference
import AspisRR174Guards

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round176
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Each guard decodes one candidate per query. Coordinates may overlap:
only their marginal uniformity is used by the union estimate. -/
def coordinateHit {M G : Nat} (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (values : Fin M → State) (input : Bytes) : Prop :=
  ∃ i, bytes (values (pick i)) = Round123.seedSuffix (decode i input)

theorem projected_guesses (M G : Nat) (pick : Fin G → Fin M)
    (queries : Fin G → List Bytes) (Q : Nat) (cap : ∀ i, (queries i).length ≤ Q) :
    mean (fun values : Fin M → State =>
      if ∃ i q, q ∈ queries i ∧ bytes (values (pick i)) = Round123.seedSuffix q
        then (1:ℚ) else 0) ≤ (Q:ℚ)*G/(2:ℚ)^256 := by
  have union := Round123.finite_union (fun (values : Fin M → State) (i : Fin G) =>
    ∃ q ∈ queries i, bytes (values (pick i)) = Round123.seedSuffix q)
  have first : mean (fun values : Fin M → State =>
      if ∃ i q, q ∈ queries i ∧ bytes (values (pick i)) = Round123.seedSuffix q
        then (1:ℚ) else 0) ≤
      ∑ i : Fin G, mean (fun values : Fin M → State =>
        if ∃ q ∈ queries i, bytes (values (pick i)) = Round123.seedSuffix q
          then (1:ℚ) else 0) := by
    convert union using 1
    · apply mean_congr
      intro values
      by_cases hit : ∃ i q, q ∈ queries i ∧
          bytes (values (pick i)) = Round123.seedSuffix q <;> simp [hit]
    · apply Finset.sum_congr rfl
      intro i _
      apply mean_congr
      intro values
      by_cases hit : ∃ q ∈ queries i, bytes (values (pick i)) = Round123.seedSuffix q <;>
        simp [hit]
  apply le_trans first
  calc
    _ = ∑ i : Fin G, mean (fun value : State =>
        if ∃ q ∈ queries i, bytes value = Round123.seedSuffix q then (1:ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      convert Round123.mean_coordinate (pick i) (fun value : State =>
        if ∃ q ∈ queries i, bytes value = Round123.seedSuffix q then (1:ℚ) else 0)
        using 1 <;> congr 1
    _ ≤ ∑ _i : Fin G, (Q:ℚ)/(2:ℚ)^256 := by
      apply Finset.sum_le_sum
      intro i _
      apply (Round123.list_seed_guess (queries i)).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast cap i
    _ = _ := by simp; ring

/-- A fixed reference log, with one decoder at each guarded coordinate. -/
theorem fixed_touch_bound (M G : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (log : List (Bytes × State)) :
    mean (fun values : Fin M → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ coordinateHit pick decode values input
        then (1:ℚ) else 0) ≤ (log.length:ℚ)*G/(2:ℚ)^256 := by
  have same (values : Fin M → State) :
      (∃ input answer, (input,answer) ∈ log ∧ coordinateHit pick decode values input) ↔
      (∃ i q, q ∈ log.map (fun av => decode i av.1) ∧
        bytes (values (pick i)) = Round123.seedSuffix q) := by
    constructor
    · rintro ⟨input,answer,mem,i,eq⟩
      exact ⟨i,decode i input,List.mem_map.mpr ⟨(input,answer),mem,rfl⟩,eq⟩
    · rintro ⟨i,q,mem,eq⟩
      obtain ⟨⟨input,answer⟩,member,rfl⟩ := List.mem_map.mp mem
      exact ⟨input,answer,member,i,eq⟩
  simp_rw [same]
  exact projected_guesses M G pick _ log.length (fun _ => by rw [List.length_map])

/-- This bound includes adaptive queries and cache hits of an unrestricted
reference program; its cache is fixed independently of the sampled values. -/
theorem reference_touch_bound {O : Type} (M G Q : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (p : Program Bytes State O)
    (base : Table Bytes State)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ coordinateHit pick decode values input
        then (1:ℚ) else 0)) ≤ (Q:ℚ)*G/(2:ℚ)^256 := by
  rw [← lazyMean_mean]
  apply Round102.lazyMean_bound
  intro H
  apply (fixed_touch_bound M G pick decode _).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast queries H

/-- Full-guard transport as an unnormalized submass. The good predicate may
include the original Collision exclusion; it is never conditioned upon.
Only honest cache-write addresses, rather than suffix behavior, are constrained. -/
theorem guarded_touch_transport {O : Type} (M G Q : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (p : Program Bytes State O)
    (base : Table Bytes State) (entries : (Fin M → State) → List (Bytes × State))
    (shape : ∀ values entry, entry ∈ entries values → coordinateHit pick decode values entry.1)
    (good : (Fin M → State) → View Bytes State O → Prop)
    (queries : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun values : Fin M → State =>
      lazyMean p (Round167.cacheWrites (entries values) base) (fun r =>
        if good values r ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
          coordinateHit pick decode values input then (1:ℚ) else 0)) ≤
      (Q:ℚ)*G/(2:ℚ)^256 := by
  apply le_trans (mean_mono (fun values => ?_))
    (reference_touch_bound M G Q pick decode p base queries)
  apply le_trans (show lazyMean p (Round167.cacheWrites (entries values) base) (fun r =>
      if good values r ∧ ∃ input answer, (input,answer) ∈ r.1 ∧
        coordinateHit pick decode values input then (1:ℚ) else 0) ≤
      lazyMean p (Round167.cacheWrites (entries values) base) (fun r =>
        if ∃ input answer, (input,answer) ∈ r.1 ∧ coordinateHit pick decode values input
          then (1:ℚ) else 0) from ?_)
  · exact le_of_eq (Round167.cache_first_bad_law _ _ base (shape values) p)
  · apply Round164.table_score_mono
    intro H
    by_cases hit : good values (eval (complete (Round167.cacheWrites (entries values) base) H) p) ∧
        ∃ input answer, (input,answer) ∈
          (eval (complete (Round167.cacheWrites (entries values) base) H) p).1 ∧
          coordinateHit pick decode values input
    · rw [if_pos hit,if_pos hit.2]
    · rw [if_neg hit]; split <;> norm_num

/-- The same honest-write certificate constructs Round132's coverage for
every suffix and for every sample, before the first touch. -/
theorem guarded_touch_coverage {O : Type} {M G : Nat} (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (p : Program Bytes State O)
    (base : Table Bytes State) (entries : (Fin M → State) → List (Bytes × State))
    (shape : ∀ values entry, entry ∈ entries values → coordinateHit pick decode values entry.1)
    (values : Fin M → State) :
    Round132.StoppedCoverage (fun a b e => a = b ∧ e = Equiv.refl State)
      (Round167.stopBefore (coordinateHit pick decode values) p)
      (Round167.stopBefore (coordinateHit pick decode values) p)
      (Round167.cacheWrites (entries values) base) base :=
  Round175.guarded_cache_coverage _ _ base (shape values) p

#print axioms projected_guesses
#print axioms fixed_touch_bound
#print axioms reference_touch_bound
#print axioms guarded_touch_transport
#print axioms guarded_touch_coverage
end AspisRR.Round176
end
