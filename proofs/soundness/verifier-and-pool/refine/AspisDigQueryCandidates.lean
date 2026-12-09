import AspisDigWords

set_option autoImplicit false
namespace AspisRefine.QueryCandidates
open Aeneas Aeneas.Std AspisX1

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

theorem rank_closure (b : DigestBytes) (i : Usize) (hi : i.val<8) :
    aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut b i =
      .ok (SamplerWords.word b ⟨i.val,hi⟩,b) := by
  have h0 := SamplerBounds.word_offset i hi
  have h1 := SamplerBounds.word_byte_offset i 1#usize hi (by simp)
  have h2 := SamplerBounds.word_byte_offset i 2#usize hi (by simp)
  have h3 := SamplerBounds.word_byte_offset i 3#usize hi (by simp)
  simp only [aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut,
    lift, bind_ok]
  rw [SamplerWords.index32 b _ (by rw [h0]; omega),
    SamplerWords.index32 b _ (by rw [h1.1]; exact h1.2),
    SamplerWords.index32 b _ (by rw [h2.1]; exact h2.2),
    SamplerWords.index32 b _ (by rw [h3.1]; exact h3.2)]
  simp only [bind_ok, h0, h1.1, h2.1, h3.1, SamplerWords.word]
  rfl

def ranked (b : DigestBytes) : SamplerDivision.Words :=
  Array.from (List.ofFn (SamplerWords.word b)) (by simp)

theorem block_rank_total (b : DigestBytes) :
    aspis_core.r0_transcript.block_rank b = .ok (ranked b) := by
  have hs := core.array.from_fn.spec 8#usize
    aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 b
    (fun _ g => g=b) (fun j v => ∃ hj : j<8, v=SamplerWords.word b ⟨j,hj⟩) rfl
    (by intro i g hi hg; subst g; simp [rank_closure b i hi]; exact hi)
  obtain ⟨a,he,ha⟩ := result_of_spec _ _ hs
  rw [aspis_core.r0_transcript.block_rank, he]
  congr 1
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp [ranked]
  · intro j hj hj'
    obtain ⟨h8,hval⟩ := ha j hj
    simpa only [ranked, Array.from_val, List.getElem_ofFn] using hval

def mask (w : U32) : U32 := w &&& 262143#u32

theorem mask_closure (rank : SamplerDivision.Words) (i : Usize) (hi : i.val < 8) :
    aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut rank i =
      .ok (mask (rank.val[i.val]'(by have := rank.property; scalar_tac)), rank) := by
  have hidx : Array.index_usize rank i = .ok (rank.val[i.val]'(by have := rank.property; scalar_tac)) := by
    simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by have := rank.property; scalar_tac : i.val < rank.val.length)]
  simp only [aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut,
    hidx, aspis_core.r0_transcript.QUERY_BOUND, bind_ok]
  have hs : (1#u32 <<< 18#i32) = Result.ok 262144#u32 := by
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
    rfl
  rw [hs]
  simp only [bind_ok, lift]
  rfl

def candidates (b : DigestBytes) : SamplerDivision.Words :=
  Array.from ((ranked b).val.map mask) (by simp)

theorem query_words_total (b : DigestBytes) :
    aspis_core.r0_transcript.query_words b = .ok (candidates b) := by
  rw [aspis_core.r0_transcript.query_words, block_rank_total]
  simp only [bind_ok]
  have hs := core.array.from_fn.spec 8#usize
    aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 (ranked b)
    (fun _ g => g = ranked b)
    (fun j v => ∃ hj : j < 8, v = mask ((ranked b).val[j]'(by simp [ranked]; exact hj))) rfl
    (by intro i g hi hg; subst g; simp [mask_closure (ranked b) i hi]; exact hi)
  obtain ⟨a, he, ha⟩ := result_of_spec _ _ hs
  rw [he]
  congr 1
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp [candidates, ranked]
  · intro j hj hj'
    obtain ⟨h8, hval⟩ := ha j hj
    simpa only [candidates, Array.from_val, List.getElem_map] using hval

theorem query_words_model (s : AspisV8R19.SourceDuplexStep.State) :
    (candidates (bytesOf s)).val.map UScalar.val = AspisV8R19.SamplerWords.words 18 s := by
  simp only [candidates, Array.from_val, ranked, List.map_map, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  change (SamplerWords.word (bytesOf s) j).val &&& 262143 = _
  rw [SamplerWords.word_model]
  rfl

#print axioms rank_closure
#print axioms block_rank_total
#print axioms mask_closure
#print axioms query_words_total
#print axioms query_words_model
end AspisRefine.QueryCandidates
