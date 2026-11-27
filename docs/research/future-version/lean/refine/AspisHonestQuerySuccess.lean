import AspisHonestQueryScan

/-! The chosen blocks really pass the unchanged capped sampler and are the
actual eight blocks of the explicit oracle, for every row-31 prefix/message. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestQuerySuccess
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.SamplerWords
open AspisV8R19.Q22WordScan AspisV8R19.MemoizedProgramLaw
open FS FS2 FS2.Duplex AspisR1 HonestQueryWords HonestQueryScan AcceptedQuery
open HonestOracleRows


theorem words_segment (b : Fin 8) : words 18 (block b) = HonestQueryScan.segment (8*b.val) 8 := by
  rw [words_read]
  simp only [HonestQueryScan.segment, List.range'_eq_map_range]

theorem collect_three (rest : List State) :
    collect 8 R0C.V3.Q22.q0 (block 0 :: block 1 :: block 2 :: rest) = ⟨queryPrefix 22,22⟩ := by
  have h0 : scan R0C.V3.Q22.q0 (words 18 (block 0)) = (⟨queryPrefix 8,8⟩,false) := by
    rw [words_segment]
    exact grow 0 8 (by omega)
  have h1 : scan ⟨queryPrefix 8,8⟩ (words 18 (block 1)) = (⟨queryPrefix 16,16⟩,false) := by
    rw [words_segment]
    exact grow 8 8 (by omega)
  have h2 : scan ⟨queryPrefix 16,16⟩ (words 18 (block 2)) = (⟨queryPrefix 22,22⟩,true) := by
    rw [words_segment]
    exact third_block
  rw [collect]
  simp only [show R0C.V3.Q22.q0.draws < 64 from by decide, ite_true, h0, Bool.false_eq_true, ite_false]
  rw [collect]
  simp only [show (8:Nat)<64 from by omega, ite_true, h1, Bool.false_eq_true, ite_false]
  rw [collect]
  simp only [show (16:Nat)<64 from by omega, ite_true, h2]

/-- Expand only the three outer block constructors, never the word scanner. -/
theorem chosen_good : GoodBlocks (List.ofFn block) := by
  have outer : List.ofFn block = block 0 :: block 1 :: block 2 ::
      List.ofFn (fun j : Fin 5 => block ⟨j.val+3, by omega⟩) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    rfl
  rw [GoodBlocks, outer, collect_three, queryPrefix_length]

/-- This is GoodBlocks on H's actual blocks, not on an independent vector. -/
theorem actual_good
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    GoodBlocks (AcceptedQuery.rowBlocks SelectedTranscriptParams.params (bounded block) P m) := by
  rw [row31_blocks]
  exact chosen_good


theorem actual_success
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    ∃ is st, (eval (bounded block) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) 31 P (.payload m)).toProgram).2 =
      (.queries (.ok is),st) ∧ is.length=22 ∧ is.Nodup ∧ (∀ x ∈ is, x<262144) :=
  (row31_success_iff _ _ _ P m).mpr (actual_good P m)

#print axioms words_segment
#print axioms collect_three
#print axioms chosen_good
#print axioms actual_good
#print axioms actual_success
end AspisRefine.HonestQuerySuccess
