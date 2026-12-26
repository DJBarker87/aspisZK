import QueryRequests
import LineScan
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

open Observed V2.Sound.RO.Exchange.Strict
theorem blocks_logged (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (k : ℕ) (hi : iter.val+k = 8) (hd : draws.val+8*k = 64) (ok : Good a n) :
    ∃ u v p, Returns H (TranscriptF5_queries_loop0 s a n draws buf old d iter)
      (u,v,afterBlocks H p d) (queryCalls H p d) ∧ Good u v ∧ p ≤ k ∧ (0 < k → 0 < p) ∧
      (p < k → v.val = 21) ∧
      readWords (8*k) (outputs H p d) (seen a n).toFinset = some (seen u v).toFinset := by
  induction k generalizing a n draws iter buf old d with
  | zero =>
    have e : iter = 8#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst iter
    refine ⟨a,n,0,?_,ok,le_rfl,by simp,by simp,?_⟩
    · unfold TranscriptF5_queries_loop0
      apply returns_done h
      simp only [TranscriptF5_queries_loop0_body,lt_self_iff_false,↓reduceIte,returns_pure,
        afterBlocks,queryCalls,and_self]
    · simp [readWords,Partial.scan]
  | succ k ih =>
    have live : iter.val < 8 := by omega
    obtain ⟨u,v,w,stop,run,g,post,scan⟩ :=
      words_loop (H (suffix d 1)) a n draws 0#usize 8 ok (by omega) (by simp)
    obtain ⟨buf',step⟩ := block_requests H h s a n draws iter buf old d live u v w stop run
    unfold TranscriptF5_queries_loop0
    cases stop with
    | true =>
      have eq : v.val = 21 := post
      refine ⟨u,v,1,?_,g,by omega,by omega,fun _ => eq,?_⟩
      · apply returns_done h
        exact step
      rw [show 8*(k+1) = 8+8*k by omega,outputs,outputs,scan,read_full _ _ _ ((count_seen g).trans eq)]
    | false =>
      have eq : w.val = draws.val+8 := post
      have next : (inc iter).val = iter.val+1 := next_val iter 8#usize live
      obtain ⟨a',n',p,e,g',le,_,full,res⟩ := ih u v w (inc iter) buf' (H (suffix d 1))
        (H (suffix d 2)) (by omega) (by omega) g
      refine ⟨a',n',p+1,?_,g',by omega,by omega,fun lt => full (by omega),?_⟩
      · change Returns _ _ _ ([suffix d 1,suffix d 2] ++ queryCalls H p (H (suffix d 2)))
        exact returns_cont h _ _ step e
      rw [show 8*(k+1) = 8+8*k by omega,outputs,scan,res]


theorem query_schedule (H : Bytes → Block) (h : SHA H) (st : State) (data : Slice U8)
    (len : data.val.length < 2^32) :
    let key := absorbKey st 34#u8 data
    let d := H key
    ∃ u v, ∃ last : Fin 8, let p := last.val + 1
      Returns H (TranscriptF5_queries st 34#u8 data)
        (queryResult u v,{st with state := afterBlocks H p d}) (key :: queryCalls H p d) ∧
      Good u v ∧ (v.val < 21 → p = 8) ∧
      readWords 64 (outputs H p d) ∅ = some (seen u v).toFinset := by
  intro key d
  let a := Array.repeat 21#usize 0#u32
  have ok : Good a 0#usize := by simp [Good,seen]
  obtain ⟨u,v,p,e,g,le,pos,full,r⟩ := blocks_logged H h st.hash a 0#usize 0#usize 0#usize
    (Array.repeat 33#usize 0#u8) (Array.repeat 32#usize 0#u8) d 8 (by simp) (by simp) ok
  cases p with
  | zero => exact (Nat.lt_irrefl 0 (pos (by decide))).elim
  | succ p =>
    refine ⟨u,v,⟨p,le⟩,?_,g,fun hv => le_antisymm le (le_of_not_gt (fun lt => hv.ne (full lt))),?_⟩
    · unfold TranscriptF5_queries
      have init : Returns H (TranscriptF5_absorb st 34#u8 data) {st with state := d} [key] :=
        ⟨by rw [back_TranscriptF5_absorb]; exact absorb H h _ _ _ len,absorb_requests H _ _ _ len⟩
      rw [← List.append_nil (queryCalls H _ _)]
      change Returns _ _ _ ([key] ++ (queryCalls H (p+1) d ++ []))
      apply returns_seq h init
      apply returns_seq h e
      simp only [queryResult,QUERIES]
      split <;> exact returns_pure.mpr ⟨rfl,rfl⟩
    · simpa only [seen,UScalar.ofNatCore_val_eq,List.take_zero,List.toFinset_nil] using r

#print axioms blocks_logged
#print axioms query_schedule
end
end V2.Refine
