import AspisAcceptedQueryBlocks

/-! Row-31 specialization. H is a function throughout, including repeated
addresses. The good-block test is computed from its actual squeeze answers. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.AcceptedQuery
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.TranscriptView
open R0C.V3
variable {M Cv : Type} {L : Nat}

def rowBlocks (p : Params M Cv L) (H : Addr L → State)
    (P : UnifiedSampler.Prefix M Cv L) (m : M) : List State :=
  QueryStateList.blocks p H
    (QuerySampler.state p H (H (UnifiedSampler.absorb p 31 P m))) 8

theorem row31_success_iff (p : Params M Cv L) (hD : 5 ≤ p.D)
    (H : Addr L → State) (P : UnifiedSampler.Prefix M Cv L) (m : M) :
    (∃ is s, (eval H (UnifiedSampler.samp p hD 31 P (.payload m)).toProgram).2 =
      (.queries (.ok is), s) ∧ is.length = 22 ∧ is.Nodup ∧
      (∀ x ∈ is, x < 262144)) ↔ GoodBlocks (rowBlocks p H P m) := by
  rw [UnifiedSampler.row_query, QuerySamplerBridge.output]
  unfold QueryFirstRead.result UnifiedSampler.liftQuery
  have hx : 8 ≤ (QueryStateList.advances
      (QuerySampler.state p H (H (UnifiedSampler.absorb p 31 P m))) 8).length := by
    simp [QueryStateList.advances]
  rw [← blocks_success_iff _ _
    (QuerySampler.state p H (H (UnifiedSampler.absorb p 31 P m)) 0) hx]
  dsimp only [rowBlocks]
  constructor
  · rintro ⟨is, s, he, hl, hn, hb⟩
    exact ⟨is, Value.queries.inj (congrArg Prod.fst he), hl, hn, hb⟩
  · rintro ⟨is, he, hl, hn, hb⟩
    exact ⟨is, _, by rw [he], hl, hn, hb⟩

/-- The all-zero oracle is a genuine function, with consistent repeats. -/
theorem row31_zero_error (p : Params M Cv L) (hD : 5 ≤ p.D)
    (P : UnifiedSampler.Prefix M Cv L) (m : M) :
    (eval (fun _ => (fun _ => 0 : State))
      (UnifiedSampler.samp p hD 31 P (.payload m)).toProgram).2.1 = .queries (.error 1) := by
  rw [UnifiedSampler.row_query, QuerySamplerBridge.output]
  change Value.queries (QueryFirstRead.result p (fun _ => (fun _ => 0 : State)) _).1 = _
  unfold QueryFirstRead.result
  have hb (s : Nat → State) :
      QueryStateList.blocks p (fun _ => (fun _ => 0 : State)) s 8 =
        List.replicate 8 (fun _ => 0) := by
    simp [QueryStateList.blocks, List.map_const']
  rw [hb, zero_blocks_error]
  simp [QueryStateList.advances]

#print axioms row31_success_iff
#print axioms row31_zero_error
end AspisRefine.AcceptedQuery
end
