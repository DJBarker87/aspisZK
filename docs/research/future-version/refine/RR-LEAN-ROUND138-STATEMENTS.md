# Round 138 — complete source statements and definitions

Partial kernels only; obligation 12 remains open. All results are model theorems. Read the record for retained hypotheses and limitations.

## AspisRR138GuessingInstance.lean

SHA256: 55617d5b1923366959ab59dba0b646e6a3a059fe686589e2639df3b6159fedaf

```lean
   1: import AspisGenericGuessingView
   2: import AspisRR128TreeControl
   3: import AspisRR133HiddenLabelQuery
   4: import AspisRR132WindowBudget
   5:
   6: /-! Concrete counting and independent-vector kernel. This file does not
   7: claim that the actual chronological game has an independent public view. -/
   8: set_option autoImplicit false
   9: noncomputable section
  10: namespace AspisRR.Round138
  11: open FS FS2 AspisV8PairedCommitment AspisR1
  12: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  13: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
  14: open PVSim.Round23.Provenance
  15: attribute [local instance] Classical.propDecidable
  16:
  17: /-- C_H counts adversary/sampler SHA compression calls, not query count.
  18: S_h counts honest saves; the vector has all 16*3*2^18 leaf slots per save. -/
  19: def B (S_h : Nat) : Nat := 16*S_h*3*2^18
  20: def W_total (C_H k : Nat) : Nat := 64*(C_H+k*2276439)+k*55815
  21:
  22: def epsilon12 (S_h C_H k : Nat) (duplicate seedGuess coll : ℚ) : ℚ :=
  23:   duplicate + (W_total C_H k : ℚ)*B S_h/((2:ℚ)^256-W_total C_H k) + seedGuess + coll
  24:
  25: /-- Includes verifier origin as required by Round133. -/
  26: def queryWindows (reads : List (VisitTrace.Origin × Bytes)) : List Bytes :=
  27:   (reads.filter (fun r => Round133.QueryOrigin r.1)).flatMap
  28:     (fun r => Round125.windows r.2)
  29: def queryCompressions (reads : List (VisitTrace.Origin × Bytes)) : Nat :=
  30:   ((reads.filter (fun r => Round133.QueryOrigin r.1)).map
  31:     (fun r => Round132.compressionCalls r.2.length)).sum
  32:
  33: theorem query_windows_bound (reads : List (VisitTrace.Origin × Bytes)) :
  34:     (queryWindows reads).length ≤ 64*queryCompressions reads := by
  35:   induction reads with
  36:   | nil => simp [queryWindows,queryCompressions]
  37:   | cons r reads ih =>
  38:     by_cases origin : Round133.QueryOrigin r.1
  39:     · have head := Round132.windows_le_compressions r.2.length
  40:       simp [queryWindows,queryCompressions,origin,Round125.windows_length] at ih ⊢
  41:       omega
  42:     · simpa [queryWindows,queryCompressions,origin] using ih
  43:
  44: /-- Counting only. The campaign compression budget is NOT proved here.
  45: The submitted proofs satisfy the existing model parser, retaining duplicates. -/
  46: theorem total_windows_bound (reads : List (VisitTrace.Origin × Bytes))
  47:     (proofs : List Bytes) (C_H k : Nat)
  48:     (work : queryCompressions reads ≤ C_H+k*2276439)
  49:     (count : proofs.length ≤ k)
  50:     (parsed : ∀ stored ∈ proofs, ∃ p, AspisOneTx.parseSummed stored = some p) :
  51:     (queryWindows reads ++ proofs.flatMap Round125.windows).length ≤ W_total C_H k := by
  52:   have hq := query_windows_bound reads
  53:   have hp := Round125.campaign_windows proofs parsed
  54:   have hwork := Nat.mul_le_mul_left 64 work
  55:   have hcount := Nat.mul_le_mul_right 55815 count
  56:   simp only [List.length_append,W_total]
  57:   omega
  58:
  59: /-- The entire honest leaf vector changes jointly. This proves CONTROL only;
  60: no full-cache coverage or actual historical sampling assertion is hidden. -/
  61: theorem joint_honest_build_control (S_h : Nat) (kind : PVSim.Round23.Provenance.Tree)
  62:     (place : (Fin (B S_h) → State) → Nat → State)
  63:     (v w : Fin (B S_h) → State) :
  64:     ControlOblivious Round128.NodeSubstitution
  65:       (Round128.nodes (Round89.treeHeight kind) (place v) 0)
  66:       (Round128.nodes (Round89.treeHeight kind) (place w) 0) :=
  67:   Round128.source_height_control kind (place v) (place w) 0
  68:
  69: /-- Exact requested constants in the independent-view guessing experiment.
  70: No conclusion about HiddenLabelQuery's actual history follows without its
  71: joint transport, inventory, and guess-execution attachment. -/
  72: theorem honest_vector_guessing (S_h C_H k : Nat)
  73:     (choose : List State → Option State)
  74:     (range : W_total C_H k < 2^256) :
  75:     mean (fun labels : Fin (B S_h) → State =>
  76:       if AspisGeneric.hits choose labels (W_total C_H k) = true then (1:ℚ) else 0) ≤
  77:       (W_total C_H k : ℚ)*B S_h/((2:ℚ)^256-W_total C_H k) := by
  78:   apply AspisGeneric.adaptive_guessing_256
  79:     (by simp [State,AspisV8R19.DuplexFrames.Byte]) (B S_h) (W_total C_H k) choose range
  80:
  81: #print axioms query_windows_bound
  82: #print axioms total_windows_bound
  83: #print axioms joint_honest_build_control
  84: #print axioms honest_vector_guessing
  85: end AspisRR.Round138
```
