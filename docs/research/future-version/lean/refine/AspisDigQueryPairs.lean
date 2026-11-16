import AspisDigQueryCandidates
import AspisDigQueryLoop
import AspisDigQueriesSource
import AspisV8R19.Q22SamplerProgram

set_option autoImplicit false
namespace AspisRefine.QueryPairs
open Aeneas Aeneas.Std AspisX1
open AspisV8R19 AspisV8R19.SourceDuplexStep
open QueryScan

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a, rfl, by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

theorem next_some (i : Usize) (hi : i.val<8) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start:=i, «end»:=8#usize} =
      .ok (some i, {start:=Usize.wrapping_add i 1#usize, «end»:=8#usize}) := by
  have hs := core.iter.range.IteratorRange.next_UScalar_some_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro x; rfl) (by intro a b; rfl) ({start:=i, «end»:=8#usize}) hi
  obtain ⟨⟨o,r⟩,he,ho,hstart,hend⟩ := result_of_spec _ _ hs
  subst o
  have hr : r = ({start:=Usize.wrapping_add i 1#usize, «end»:=8#usize} : core.ops.range.Range Usize) := by
    cases r
    simp only at hstart hend
    congr
    · apply UScalar.val_eq_imp
      rw [SamplerBounds.small_increment i (by omega)]
      exact hstart
  simpa only [hr] using he

theorem next_none (i : Usize) (hi : i.val=8) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start:=i, «end»:=8#usize} =
      .ok (none, {start:=i, «end»:=8#usize}) := by
  have hs := core.iter.range.IteratorRange.next_UScalar_none_spec
    (ty := UScalarTy.Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (by intro a b; rfl) ({start:=i, «end»:=8#usize}) (by change (8 : Nat) ≤ i.val; omega)
  obtain ⟨⟨o,r⟩,he,ho,hr⟩ := result_of_spec _ _ hs
  subst o
  subst r
  exact he

def blocks (H : Oracle) (a : State) : Array DigestBytes 8#usize :=
  Array.from (List.ofFn fun k : Fin 8 => bytesOf (step H (Transcript.queryStates H a k.val)).1) (by simp)

def advances (H : Oracle) (a : State) : Array DigestBytes 8#usize :=
  Array.from (List.ofFn fun k : Fin 8 => bytesOf (Transcript.queryStates H a (k.val+1))) (by simp)

theorem index_blocks (H : Oracle) (a : State) (i : Usize) (hi : i.val<8) :
    Array.index_usize (blocks H a) i =
      .ok (bytesOf (step H (Transcript.queryStates H a i.val)).1) := by
  have hl : i.val < (blocks H a).val.length := by simpa using hi
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl]
  simp only [blocks, Array.from_val, List.getElem_ofFn]

theorem index_advances (H : Oracle) (a : State) (i : Usize) (hi : i.val<8) :
    Array.index_usize (advances H a) i =
      .ok (bytesOf (Transcript.queryStates H a (i.val+1))) := by
  have hl : i.val < (advances H a).val.length := by simpa using hi
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl]
  simp only [advances, Array.from_val, List.getElem_ofFn]

theorem scan_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (s : S) (h : Invariant s) (b : State) :
    ∃ stop out, aspis_core.r0_transcript.QueryScan.scan s (bytesOf b) = .ok (stop,out) ∧
      Invariant out ∧ (absScan out,stop) = Q22WordScan.scan (absScan s) (SamplerWords.words 18 b) := by
  obtain ⟨stop,out,he,ho,hm⟩ := loop_refines 8 (QueryCandidates.candidates (bytesOf b)) s 0#usize (by simp) h
  refine ⟨stop,out,?_,ho,?_⟩
  · rw [aspis_core.r0_transcript.QueryScan.scan, QueryCandidates.query_words_total contract]
    simpa only [bind_ok] using he
  · simpa only [show (0#usize).val=0 from rfl, List.drop_zero, QueryCandidates.query_words_model] using hm

/-- The emitted pair loop and the existing lazy query model have equal values.
The eager wrapper's longer digest log is intentionally a separate statement. -/
theorem loop_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (a : State) (n : Nat) (i : Usize) (s : S)
    (hi : i.val+n=8) (hs : Invariant s) (hd : (absScan s).draws=8*i.val) :
    ∃ out st,
      aspis_core.r0_transcript.queries_from_pairs_loop
        {start:=i, «end»:=8#usize} (blocks H a) (advances H a) s
          (bytesOf (Transcript.queryStates H a 8)) = .ok (out,bytesOf st) ∧
      Invariant out ∧
      (Q22WordScan.finish (absScan out),st) =
        (Q22SamplerProgram.loopRun H n (Transcript.queryStates H a i.val) (absScan s)).2 := by
  induction n generalizing i s with
  | zero =>
    have hi8 : i.val=8 := by omega
    refine ⟨s,Transcript.queryStates H a 8,?_,hs,?_⟩
    · rw [aspis_core.r0_transcript.queries_from_pairs_loop, loop]
      simp [bind_tc_eq, aspis_core.r0_transcript.queries_from_pairs_loop.body, next_none i hi8, bind_ok]
    · simp only [Q22SamplerProgram.loopRun, hi8]
  | succ n ih =>
    have hi8 : i.val<8 := by omega
    have hic := SamplerBounds.small_increment i (by omega)
    have hdraw : (absScan s).draws<64 := by omega
    obtain ⟨stop,out,hscan,hout,hmodel⟩ := scan_model contract s hs
      (step H (Transcript.queryStates H a i.val)).1
    cases hstop : stop with
    | true =>
      refine ⟨out,Transcript.queryStates H a (i.val+1),?_,hout,?_⟩
      · rw [aspis_core.r0_transcript.queries_from_pairs_loop, loop]
        simp [bind_tc_eq, aspis_core.r0_transcript.queries_from_pairs_loop.body, next_some i hi8,
          bind_ok, index_blocks H a i hi8, hscan, hstop, ite_true, index_advances H a i hi8]
      · have hm := hmodel.symm
        rw [hstop] at hm
        simp only [Q22SamplerProgram.loopRun, if_pos hdraw, hm, ite_true,
          Transcript.queryStates]
    | false =>
      have hprogress := Q22WordScan.scan_progress (absScan s)
        (SamplerWords.words 18 (step H (Transcript.queryStates H a i.val)).1)
      rw [←hmodel, hstop] at hprogress
      have hnext : (absScan out).draws=8*(Usize.wrapping_add i 1#usize).val := by
        have hp := hprogress rfl
        rw [SamplerWords.words_length] at hp
        dsimp only at hp
        rw [hic]
        omega
      obtain ⟨last,st,he,hl,hm⟩ := ih (Usize.wrapping_add i 1#usize) out
        (by rw [hic]; omega) hout hnext
      refine ⟨last,st,?_,hl,?_⟩
      · rw [aspis_core.r0_transcript.queries_from_pairs_loop, loop]
        simp [bind_tc_eq, aspis_core.r0_transcript.queries_from_pairs_loop.body, next_some i hi8,
          bind_ok, index_blocks H a i hi8, hscan, hstop, Bool.false_eq_true, ite_false]
        exact he
      · rw [hic] at hm
        simpa only [Q22SamplerProgram.loopRun, if_pos hdraw, ←hmodel, hstop,
          Bool.false_eq_true, ite_false, Transcript.queryStates] using hm

#print axioms next_some
#print axioms next_none
#print axioms index_blocks
#print axioms index_advances
#print axioms scan_model
#print axioms loop_model
end AspisRefine.QueryPairs
