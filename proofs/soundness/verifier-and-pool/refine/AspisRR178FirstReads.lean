import AspisRR177Kernel
import AspisRR177Logical

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round178
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- One test per distinct issued address, including addresses installed before
this suffix. The answer component is immaterial to all three tests. -/
def distinctLog (log : List (Bytes × State)) : List (Bytes × State) :=
  (log.map Prod.fst).toFinset.toList.map (fun input => (input,default))

theorem distinct_test (log : List (Bytes × State)) (test : Bytes → Prop) :
    (∃ input answer, (input,answer) ∈ log ∧ test input) ↔
      (∃ input answer, (input,answer) ∈ distinctLog log ∧ test input) := by
  constructor
  · rintro ⟨input,answer,mem,hit⟩
    refine ⟨input,default,List.mem_map.mpr ⟨input,?_,rfl⟩,hit⟩
    exact Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,mem,rfl⟩))
  · rintro ⟨input,answer,mem,hit⟩
    obtain ⟨key,mem,eq⟩ := List.mem_map.mp mem
    obtain ⟨entry,member,keyEq⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_toList.mp mem))
    have same : entry.1 = input := keyEq.trans (congrArg Prod.fst eq)
    exact ⟨entry.1,entry.2,member,by simpa only [same] using hit⟩

theorem distinct_length (log : List (Bytes × State)) :
    (distinctLog log).length = firstReads emptyTable log := by
  rw [AllAddressCollisionTrace.firstReads_eq_card_finiteSupport]
  simp [distinctLog,emptyTable]

/-- END counts first reads from its original empty table. Repeated queries
add no candidates, even if their answers come from a pre-sampled table. -/
theorem fixed_first_touch (M G : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (log : List (Bytes × State)) :
    mean (fun values : Fin M → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ Round176.coordinateHit pick decode values input
        then (1:ℚ) else 0) ≤ (firstReads emptyTable log:ℚ)*G/(2:ℚ)^256 := by
  simp_rw [distinct_test log]
  simpa only [distinct_length] using Round176.fixed_touch_bound M G pick decode (distinctLog log)

/-- Both seed matches and salt/child touches are instances of this kernel. -/
theorem reference_first_touch {O : Type} (M G Q : Nat) (pick : Fin G → Fin M)
    (decode : Fin G → Bytes → Bytes) (p : Program Bytes State O) (base : Table Bytes State)
    (queries : ∀ H, firstReads emptyTable (eval (complete base H) p).1 ≤ Q) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ Round176.coordinateHit pick decode values input
        then (1:ℚ) else 0)) ≤ (Q:ℚ)*G/(2:ℚ)^256 := by
  rw [← lazyMean_mean]
  apply Round102.lazyMean_bound
  intro H
  apply (fixed_first_touch M G pick decode _).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast queries H

/-- The window ledger can also remove repeats without losing any hit. -/
def distinctW (log : List (Bytes × State)) : Nat :=
  Round133.W (Round167.inputReads (distinctLog log))

theorem fixed_first_windows (M B : Nat) (pick : Fin B → Fin M)
    (log : List (Bytes × State)) :
    mean (fun values : Fin M → State =>
      if ∃ input answer, (input,answer) ∈ log ∧ Round177.projectedWindow pick values input
        then (1:ℚ) else 0) ≤ (distinctW log:ℚ)*B/(2:ℚ)^256 := by
  simp_rw [distinct_test log]
  exact Round177.projected_fixed_windows M B pick (distinctLog log)

theorem reference_first_windows {O : Type} (M B W : Nat) (pick : Fin B → Fin M)
    (p : Program Bytes State O) (base : Table Bytes State)
    (windows : ∀ H, distinctW (eval (complete base H) p).1 ≤ W) :
    mean (fun values : Fin M → State => lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ Round177.projectedWindow pick values input
        then (1:ℚ) else 0)) ≤ (W:ℚ)*B/(2:ℚ)^256 := by
  rw [← lazyMean_mean]
  apply Round102.lazyMean_bound
  intro H
  apply (fixed_first_windows M B pick _).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast windows H

/-- A suffix-relative miss count alone loses a test of an installed address.
The END count starts at emptyTable, so it includes this address once. -/
theorem suffix_relative_count_counterexample (value : State) :
    let base := put (emptyTable : Table Bytes State) [] value
    let log := [([],value),([],value)]
    firstReads base log = 0 ∧ firstReads emptyTable log = 1 ∧
      ∃ input answer, (input,answer) ∈ log ∧
        Round176.coordinateHit (fun i : Fin 1 => i) (fun _ _ => bytes value)
          (fun _ => value) input := by
  refine ⟨by simp [firstReads,put],by simp [firstReads,emptyTable,put],[],value,by simp,0,?_⟩
  exact (Round176.suffix_bytes value).symm

#print axioms distinct_test
#print axioms distinct_length
#print axioms fixed_first_touch
#print axioms reference_first_touch
#print axioms fixed_first_windows
#print axioms reference_first_windows
#print axioms suffix_relative_count_counterexample
end AspisRR.Round178
end
