import E2EHarvestRichAuthReached
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

theorem enough_sibling (nodes : Bytes) (h : 32 ≤ nodes.length) :
    ∃ v, SemanticRecordCodec.decodeState (nodes.take 32) = some v := by
  have len : (nodes.take 32).length = 32 := by simp [h]
  simp [SemanticRecordCodec.decodeState,len]

theorem level_available (fuel : Nat) (H : Oracle) (live : Live) (nodes : Bytes)
    (h : 32 * (countLevel fuel (live.map Prod.fst)).2 ≤ nodes.length) :
    ∃ out rest, (eval H (runLevel fuel live nodes)).2 = some (out,rest) := by
  induction fuel generalizing live nodes with
  | zero => exact ⟨_,_,rfl⟩
  | succ fuel ih =>
    rcases live with _ | ⟨⟨i,v⟩,tail⟩
    · exact ⟨_,_,rfl⟩
    cases tail with
    | nil =>
      simp only [List.map_cons,List.map_nil,countLevel,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨d,hd⟩ := enough_sibling nodes (by omega)
      obtain ⟨xs,ys,ht⟩ := ih [] (nodes.drop 32) (by simp)
      simp [runLevel,hd,eval,eval_bind,ht]
    | cons a tail =>
      obtain ⟨j,w⟩ := a
      by_cases hp : paired i j
      · simp only [List.map_cons,countLevel,hp,decide_true,↓reduceIte,List.drop_succ_cons,List.drop_zero,Nat.add_zero] at h
        obtain ⟨xs,ys,ht⟩ := ih tail nodes h
        simp [runLevel,hp,eval,eval_bind,ht]
      · simp only [List.map_cons,countLevel,hp,decide_false,Bool.false_eq_true,↓reduceIte] at h
        obtain ⟨d,hd⟩ := enough_sibling nodes (by omega)
        obtain ⟨xs,ys,ht⟩ := ih ((j,w)::tail) (nodes.drop 32) (by
          simp only [List.map_cons,List.length_drop]; omega)
        simp [runLevel,hp,hd,eval,eval_bind,ht]

theorem levels_available (height : Nat) (H : Oracle) (live : Live) (nodes : Bytes)
    (h : 32 * nodeCount height (live.map Prod.fst) ≤ nodes.length) :
    ∃ out rest, (eval H (runLevels height live nodes)).2 = some (out,rest) := by
  induction height generalizing live nodes with
  | zero => exact ⟨_,_,rfl⟩
  | succ n ih =>
    simp only [nodeCount,List.length_map] at h
    obtain ⟨xs,ys,ht⟩ := level_available live.length H live nodes (by omega)
    obtain ⟨idx,rem⟩ := runLevel_count live.length H live nodes xs ys ht
    simp only [runLevels,eval_bind,ht]
    exact ih xs ys (by rw [idx,rem,List.length_drop]; omega)

#print axioms levels_available

end AspisE2E.PortH.G1.Labelled
