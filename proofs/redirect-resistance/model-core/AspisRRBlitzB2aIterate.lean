import AspisRRBlitzB2aRows

/-! Complete generic row step, then induction over the transcript rows. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2a
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
attribute [local irreducible] Q22.scanOut QuerySampler.chain

theorem query_row_step {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (H : Addr L → State) (seen : Addr L → Prop)
    (P : UnifiedSampler.Prefix M Cv L) (msg : M)
    (reads : ∀ q ∈ (eval H (UnifiedSampler.samp p hD 31 P (.payload msg)).toProgram).1.map Prod.fst, seen q)
    (incoming : Seen H seen (UnifiedSampler.stateOf p P)) :
    (∀ q ∈ (eval H (UnifiedSampler.samp p hD 31 P (.payload msg)).toProgram).1.map Prod.fst,
      Initial P.statement q ∨ Linked H seen q) ∧
      Seen H seen (eval H (UnifiedSampler.samp p hD 31 P (.payload msg)).toProgram).2.2 := by
  let a := UnifiedSampler.absorb p 31 P msg
  let out := UnifiedSampler.liftQuery (Cv := Cv)
  let s := QuerySampler.state p H (H a)
  change (∀ q ∈ (eval H (QuerySamplerBridge.sampler p a out).toProgram).1.map Prod.fst, seen q) at reads
  change (∀ q ∈ (eval H (QuerySamplerBridge.sampler p a out).toProgram).1.map Prod.fst,
      Initial P.statement q ∨ Linked H seen q) ∧
    Seen H seen (eval H (QuerySamplerBridge.sampler p a out).toProgram).2.2
  have stateSeen (k : Nat) (hk : k < 8) : Seen H seen (s k) := by
    obtain ⟨b, hb, he⟩ := query_squeeze_predecessor p H a out k hk
    exact ⟨b, reads b hb, he⟩
  constructor
  · intro q hq
    change q ∈ a :: (eval H (QuerySampler.chain p
      (fun bs xs => out (Q22.scanOut 8 Q22.q0 bs xs (H a))) 8 (H a) [] []).toProgram).1.map Prod.fst at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inr (linked_of_seen H seen _ incoming _ 4 (AspisRR.RoundKS112.absorb_target p _ _ _ _))
    · obtain ⟨k, hk, he⟩ := query_read_cases p H _ 8 (H a) [] [] q hq
      rcases he with rfl | rfl
      · exact Or.inr (linked_of_seen H seen _ (stateSeen k hk) _ 4 (squeeze_target p _))
      · exact Or.inr (linked_of_seen H seen _ (stateSeen k hk) _ 4 (AspisRR.RoundKS112.advance_target p _))
  · rw [QuerySamplerBridge.output]
    change Seen H seen (QueryFirstRead.result p H s).2
    have selected : (QueryFirstRead.result p H s).2 ∈ (List.range 8).map (fun k => s (k+1)) :=
      QueryContinuation.eight_pair_continuation (QueryStateList.blocks p H s 8)
        (QueryStateList.advances s 8) (s 0)
        (by simp [QueryStateList.blocks]) (by simp [QueryStateList.advances])
    obtain ⟨k, hk, he⟩ := List.mem_map.mp selected
    refine ⟨advanceA p (s k), reads _ ((QuerySamplerBridge.reads_pairs p H a out k
      (List.mem_range.mp hk)).2), ?_⟩
    exact he

/-- A single step covers every row number; only 0, 26, and 31 need distinct
samplers. No concrete transcript or 40-row verifier reduction occurs. -/
theorem row_step {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (H : Addr L → State) (seen : Addr L → Prop)
    (row : Nat) (P : UnifiedSampler.Prefix M Cv L) (m : TranscriptView.Message M)
    (valid : UnifiedSampler.messageValid row m)
    (reads : ∀ q ∈ (eval H (UnifiedSampler.samp p hD row P m).toProgram).1.map Prod.fst, seen q)
    (incoming : row ≠ 0 → Seen H seen (UnifiedSampler.stateOf p P)) :
    (∀ q ∈ (eval H (UnifiedSampler.samp p hD row P m).toProgram).1.map Prod.fst,
      Initial P.statement q ∨ Linked H seen q) ∧
      Seen H seen (eval H (UnifiedSampler.samp p hD row P m).toProgram).2.2 := by
  by_cases h : row = 31
  · subst row
    cases m with
    | initial root => contradiction
    | payload msg => exact query_row_step p hD H seen P msg reads (incoming (by omega))
  · exact nonquery_row_step p hD H seen row P m valid h reads incoming

/-- Iterate the local step along any actual prefix recurrence. This applies
to 40 rows without expanding 40 calls, including the Q22 selected exit. -/
theorem iterate_rows {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (H : Addr L → State) (seen : Addr L → Prop)
    (P : Nat → UnifiedSampler.Prefix M Cv L) (m : Nat → TranscriptView.Message M)
    (next : ∀ j, P (j+1) = (P j).ext (m j)
      (eval H (UnifiedSampler.samp p hD j (P j) (m j)).toProgram).2)
    (n : Nat)
    (valid : ∀ j, j < n → UnifiedSampler.messageValid j (m j))
    (reads : ∀ j, j < n → ∀ q ∈
      (eval H (UnifiedSampler.samp p hD j (P j) (m j)).toProgram).1.map Prod.fst, seen q) :
    (∀ j, j < n → ∀ q ∈ (eval H (UnifiedSampler.samp p hD j (P j) (m j)).toProgram).1.map Prod.fst,
      Initial (P 0).statement q ∨ Linked H seen q) ∧
      (n ≠ 0 → Seen H seen (UnifiedSampler.stateOf p (P n))) := by
  have statement (j : Nat) : (P j).statement = (P 0).statement := by
    induction j with
    | zero => rfl
    | succ j ih => rw [next]; exact ih
  induction n with
  | zero => exact ⟨fun j hj => (by omega), fun hn => (hn rfl).elim⟩
  | succ n ih =>
    have past := ih (fun j hj => valid j (by omega)) (fun j hj => reads j (by omega))
    have step := row_step p hD H seen n (P n) (m n) (valid n (by omega))
      (reads n (by omega)) past.2
    constructor
    · intro j hj q hq
      by_cases h : j < n
      · exact past.1 j h q hq
      · have e : j = n := by omega
        subst j
        have h := step.1 q hq
        rw [statement n] at h
        exact h
    · intro _
      rw [next, UnifiedSampler.stateOf_ext]
      exact step.2

end AspisRR.BlitzB2a
#check AspisRR.BlitzB2a.query_row_step
#print axioms AspisRR.BlitzB2a.query_row_step
#check AspisRR.BlitzB2a.row_step
#print axioms AspisRR.BlitzB2a.row_step
#check AspisRR.BlitzB2a.iterate_rows
#print axioms AspisRR.BlitzB2a.iterate_rows
