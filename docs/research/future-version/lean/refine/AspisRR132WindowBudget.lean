import AspisRR131HiddenQueryCounting

/-! Exact work accounting, independent of any hidden-label law. All reads,
including repeated cached reads, are charged. No bound on input length. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round132
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- ceil((n+9)/64), including the padding block(s). -/
def compressionCalls (n : Nat) : Nat := (n + 72) / 64

def W_H (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  ((reads.filter (fun r => Round80.NonHonest r.1)).map
    (fun r => r.2.length - 31)).sum

/-- Named SHA-256 compression-call budget, distinct from read count. -/
def C_H (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  ((reads.filter (fun r => Round80.NonHonest r.1)).map
    (fun r => compressionCalls r.2.length)).sum

theorem windows_le_compressions (n : Nat) :
    n - 31 ≤ 64 * compressionCalls n := by
  unfold compressionCalls
  omega

theorem read_le_compressions (n : Nat) : 1 ≤ compressionCalls n := by
  unfold compressionCalls
  omega

/-- The exact chronological window count is bounded by the named work
budget. The proof charges every non-honest read, irrespective of cache hits. -/
theorem W_H_le_64_C_H (reads : List (VisitTrace.Origin × Bytes)) :
    W_H reads ≤ 64 * C_H reads := by
  induction reads with
  | nil => simp [W_H,C_H]
  | cons r reads ih =>
    by_cases nonhonest : Round80.NonHonest r.1
    · have head := windows_le_compressions r.2.length
      simp only [W_H,C_H,List.filter_cons_of_pos nonhonest,List.map_cons,
        List.sum_cons] at ih ⊢
      omega
    · simpa [W_H,C_H,nonhonest] using ih

/-- Non-honest input windows, with overlaps and duplicates retained. -/
def queryWindows (reads : List (VisitTrace.Origin × Bytes)) : List Bytes :=
  (reads.filter (fun r => Round80.NonHonest r.1)).flatMap
    (fun r => Round125.windows r.2)

theorem queryWindows_length (reads : List (VisitTrace.Origin × Bytes)) :
    (queryWindows reads).length = W_H reads := by
  induction reads with
  | nil => simp [queryWindows,W_H]
  | cons r reads ih =>
    by_cases nonhonest : Round80.NonHonest r.1
    · simp [queryWindows,W_H,nonhonest,Round125.windows_length] at ih ⊢
      exact ih
    · simpa [queryWindows,W_H,nonhonest] using ih

/-- Pure fixed-history counting kernel. This does not assume that an
adaptive honest history is independent of its hidden labels. -/
theorem fixed_windows (B : Nat) (reads : List (VisitTrace.Origin × Bytes)) :
    mean (fun labels : Fin B → State =>
      if ∃ i input origin, (origin,input) ∈ reads ∧ Round80.NonHonest origin ∧
        Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0) ≤
      (W_H reads : ℚ)*B/(2:ℚ)^256 := by
  have equivalence (labels : Fin B → State) :
      (∃ i input origin, (origin,input) ∈ reads ∧ Round80.NonHonest origin ∧
        Round56.SuppliedLabel input (labels i)) ↔
      (∃ i q, q ∈ queryWindows reads ∧ bytes (labels i) = Round123.seedSuffix q) := by
    constructor
    · rintro ⟨i,input,origin,mem,nh,hit⟩
      refine ⟨i,bytes (labels i),List.mem_flatMap.mpr
        ⟨(origin,input),List.mem_filter.mpr ⟨mem,by simpa using nh⟩,
          (Round125.supplied_iff input (labels i)).mp hit⟩,?_⟩
      simp [Round123.seedSuffix,bytes_length]
    · rintro ⟨i,q,mem,eq⟩
      obtain ⟨⟨origin,input⟩,hr,hw⟩ := List.mem_flatMap.mp mem
      obtain ⟨mem,nh⟩ := List.mem_filter.mp hr
      have len := Round125.window_width input q hw
      have suffix : Round123.seedSuffix q = q := by simp [Round123.seedSuffix,len]
      rw [suffix] at eq
      refine ⟨i,input,origin,mem,by simpa using nh,
        (Round125.supplied_iff input (labels i)).mpr ?_⟩
      rw [eq]; exact hw
  have same : (fun labels : Fin B → State =>
      if ∃ i input origin, (origin,input) ∈ reads ∧ Round80.NonHonest origin ∧
        Round56.SuppliedLabel input (labels i) then (1:ℚ) else 0) =
      (fun labels : Fin B → State =>
      if ∃ i q, q ∈ queryWindows reads ∧ bytes (labels i) = Round123.seedSuffix q
        then (1:ℚ) else 0) := by
    funext labels
    simp only [equivalence]
  rw [same]
  simpa only [queryWindows_length] using
    Round123.campaign_seed_guess (a := B) (queryWindows reads)

#print axioms windows_le_compressions
#print axioms read_le_compressions
#print axioms W_H_le_64_C_H
#print axioms queryWindows_length
#print axioms fixed_windows
end AspisRR.Round132
