import AspisHonestQuerySuccess
import AspisHonestMergedOrder

/-! The actual successful sampler returns exactly the vector authenticated by
all three constructed merged slots, preserving its original query order. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestQueryDecode
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.Q22WordScan
open FS FS2 FS2.Duplex AspisR1
open HonestQueryWords HonestQueryScan HonestQuerySuccess HonestOracleRows AcceptedQuery
attribute [local instance] Classical.propDecidable

theorem collected : collect 8 R0C.V3.Q22.q0 (List.ofFn block) = ⟨queryPrefix 22,22⟩ := by
  have outer : List.ofFn block = block 0 :: block 1 :: block 2 ::
      List.ofFn (fun j : Fin 5 => block ⟨j.val+3, by omega⟩) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    rfl
  rw [outer, collect_three]

theorem actual_result
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded block) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) 31 P (.payload m)).toProgram).2.1 =
      .queries (.ok (queryPrefix 22)) := by
  rw [UnifiedSampler.row_query, QuerySamplerBridge.output]
  change TranscriptView.Value.queries (QueryFirstRead.result SelectedTranscriptParams.params (bounded block) _).1 = _
  unfold QueryFirstRead.result
  rw [scanOut_finish _ _ _ _ _ (by simp [QueryStateList.advances])]
  change TranscriptView.Value.queries (finish (collect 8 R0C.V3.Q22.q0
    (AcceptedQuery.rowBlocks SelectedTranscriptParams.params (bounded block) P m))) = _
  rw [row31_blocks, collected]
  simp only [finish, queryPrefix_length, ite_true]

theorem chosen_enumeration :
    List.ofFn (fun j : Fin 22 => (HonestMergedOrder.queries j).val) = queryPrefix 22 := by
  have hr : List.range 22 = List.ofFn (fun j : Fin 22 => j.val) := by
    symm
    exact List.ofFn_getElem (xs := List.range 22)
  simp only [queryPrefix, hr, List.map_ofFn, Function.comp_def, HonestMergedOrder.queries]

theorem decode_chosen : LiteralQueryRead.decode (queryPrefix 22) = some HonestMergedOrder.queries := by
  have nd : (queryPrefix 22).Nodup := by
    unfold queryPrefix
    exact List.Nodup.map (by intro a b h; change 4*a=4*b at h; omega) (List.nodup_range)
  have shape : (queryPrefix 22).Nodup ∧ (queryPrefix 22).length = 22 ∧
      ∀ x ∈ queryPrefix 22, x < 262144 := by
    refine ⟨nd,queryPrefix_length 22,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hj
    omega
  cases hd : LiteralQueryRead.decode (queryPrefix 22) with
  | none => simp only [LiteralQueryRead.decode, dif_pos shape, reduceCtorEq] at hd
  | some q =>
    have en := (LiteralQueryRead.decode_success _ q hd).1
    have he : q = HonestMergedOrder.queries := by
      funext j
      apply Fin.ext
      exact congrFun (List.ofFn_injective (en.trans chosen_enumeration.symm)) j
    exact congrArg some he

#print axioms collected
#print axioms actual_result
#print axioms chosen_enumeration
#print axioms decode_chosen
end AspisRefine.HonestQueryDecode
