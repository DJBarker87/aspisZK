import AspisGenericGuessingView
import AspisRR128TreeControl
import AspisRR133HiddenLabelQuery
import AspisRR132WindowBudget

/-! Concrete counting and independent-vector kernel. This file does not
claim that the actual chronological game has an independent public view. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round138
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- C_H counts adversary/sampler SHA compression calls, not query count.
S_h counts honest saves; the vector has all 16*3*2^18 leaf slots per save. -/
def B (S_h : Nat) : Nat := 16*S_h*3*2^18
def W_total (C_H k : Nat) : Nat := 64*(C_H+k*2276439)+k*55815

def epsilon12 (S_h C_H k : Nat) (duplicate seedGuess coll : ℚ) : ℚ :=
  duplicate + (W_total C_H k : ℚ)*B S_h/((2:ℚ)^256-W_total C_H k) + seedGuess + coll

/-- Includes verifier origin as required by Round133. -/
def queryWindows (reads : List (VisitTrace.Origin × Bytes)) : List Bytes :=
  (reads.filter (fun r => Round133.QueryOrigin r.1)).flatMap
    (fun r => Round125.windows r.2)
def queryCompressions (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  ((reads.filter (fun r => Round133.QueryOrigin r.1)).map
    (fun r => Round132.compressionCalls r.2.length)).sum

theorem query_windows_bound (reads : List (VisitTrace.Origin × Bytes)) :
    (queryWindows reads).length ≤ 64*queryCompressions reads := by
  induction reads with
  | nil => simp [queryWindows,queryCompressions]
  | cons r reads ih =>
    by_cases origin : Round133.QueryOrigin r.1
    · have head := Round132.windows_le_compressions r.2.length
      simp [queryWindows,queryCompressions,origin,Round125.windows_length] at ih ⊢
      omega
    · simpa [queryWindows,queryCompressions,origin] using ih

/-- Counting only. The campaign compression budget is NOT proved here.
The submitted proofs satisfy the existing model parser, retaining duplicates. -/
theorem total_windows_bound (reads : List (VisitTrace.Origin × Bytes))
    (proofs : List Bytes) (C_H k : Nat)
    (work : queryCompressions reads ≤ C_H+k*2276439)
    (count : proofs.length ≤ k)
    (parsed : ∀ stored ∈ proofs, ∃ p, AspisOneTx.parseSummed stored = some p) :
    (queryWindows reads ++ proofs.flatMap Round125.windows).length ≤ W_total C_H k := by
  have hq := query_windows_bound reads
  have hp := Round125.campaign_windows proofs parsed
  have hwork := Nat.mul_le_mul_left 64 work
  have hcount := Nat.mul_le_mul_right 55815 count
  simp only [List.length_append,W_total]
  omega

/-- The entire honest leaf vector changes jointly. This proves CONTROL only;
no full-cache coverage or actual historical sampling assertion is hidden. -/
theorem joint_honest_build_control (S_h : Nat) (kind : PVSim.Round23.Provenance.Tree)
    (place : (Fin (B S_h) → State) → Nat → State)
    (v w : Fin (B S_h) → State) :
    ControlOblivious Round128.NodeSubstitution
      (Round128.nodes (Round89.treeHeight kind) (place v) 0)
      (Round128.nodes (Round89.treeHeight kind) (place w) 0) :=
  Round128.source_height_control kind (place v) (place w) 0

/-- Exact requested constants in the independent-view guessing experiment.
No conclusion about HiddenLabelQuery's actual history follows without its
joint transport, inventory, and guess-execution attachment. -/
theorem honest_vector_guessing (S_h C_H k : Nat)
    (choose : List State → Option State)
    (range : W_total C_H k < 2^256) :
    mean (fun labels : Fin (B S_h) → State =>
      if AspisGeneric.hits choose labels (W_total C_H k) = true then (1:ℚ) else 0) ≤
      (W_total C_H k : ℚ)*B S_h/((2:ℚ)^256-W_total C_H k) := by
  apply AspisGeneric.adaptive_guessing_256
    (by simp [State,AspisV8R19.DuplexFrames.Byte]) (B S_h) (W_total C_H k) choose range

#print axioms query_windows_bound
#print axioms total_windows_bound
#print axioms joint_honest_build_control
#print axioms honest_vector_guessing
end AspisRR.Round138
