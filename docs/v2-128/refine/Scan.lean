import Query

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem query_step_bound (b : Block) (a : Keys) (n draws i : Usize)
    (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8) :
    let c := queryWord b i
    ∃ a' n', TranscriptF5.queries_loop0_loop0.body b a n draws i =
      Result.ok (.cont (a',n',inc draws,inc i)) ∧
      n'.val ≤ 21 ∧ seen a' n' = (if c ∈ seen a n then seen a n else seen a n ++ [c]) := by
  have lt : i < 8#usize := hi
  have ne : n ≠ QUERIES := by rw [QUERIES]; exact ne_of_lt (show n < 21#usize from hn)
  have nd : draws ≠ 64#usize := ne_of_lt (show draws < 64#usize from hd)
  let j := Usize.wrapping_mul 4#usize i
  have small : 32 < 2^UScalarTy.Usize.numBits := (32#usize).hBounds
  have hj : j.val = 4*i.val := by
    unfold j
    rw [Usize.wrapping_mul_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have j1 : (Usize.wrapping_add j 1#usize).val = 4*i.val+1 := by
    rw [Usize.wrapping_add_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq,hj,Nat.mod_eq_of_lt (by omega)]
  have j2 : (Usize.wrapping_add j 2#usize).val = 4*i.val+2 := by
    rw [Usize.wrapping_add_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq,hj,Nat.mod_eq_of_lt (by omega)]
  have j3 : (Usize.wrapping_add j 3#usize).val = 4*i.val+3 := by
    rw [Usize.wrapping_add_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq,hj,Nat.mod_eq_of_lt (by omega)]
  have read0 := block_at b j (by omega)
  have read1 := block_at b (Usize.wrapping_add j 1#usize) (by omega)
  have read2 := block_at b (Usize.wrapping_add j 2#usize) (by omega)
  have read3 := block_at b (Usize.wrapping_add j 3#usize) (by omega)
  rw [hj] at read0
  rw [j1] at read1
  rw [j2] at read2
  rw [j3] at read3
  have dup := duplicate a n (queryWord b i) 0#usize hn.le
  rw [UScalar.ofNatCore_val_eq,List.drop_zero] at dup
  have upd := put_ok a n (queryWord b i) hn
  unfold j at read0 read1 read2 read3
  unfold queryWord chunk at dup upd
  simp only [TranscriptF5.queries_loop0_loop0.body,lt,ne,nd,↓reduceIte,bind_lift,
    read0,read1,read2,read3,bind_ok,dup,decide_eq_true_eq,upd]
  by_cases h : queryWord b i ∈ seen a n
  · refine ⟨a,n,?_,hn.le,by rw [ite_eq_left h]⟩
    unfold queryWord chunk at h
    simp only [h,↓reduceIte,bind_ok,Aeneas.Std.uncurry,inc]
  · refine ⟨put a n (queryWord b i),inc n,?_,by rw [inc,next_val n 21#usize hn]; omega,?_⟩
    · unfold queryWord chunk at h ⊢
      simp only [h,↓reduceIte,bind_ok,Aeneas.Std.uncurry,inc]
    · rw [ite_eq_right h,seen,seen,inc,next_val n 21#usize hn,put,Aeneas.Std.Array.set_val_eq,
        List.take_succ_eq_append_getElem (by simp [hn]),List.take_set_of_le le_rfl,List.getElem_set_self]

theorem query_step (b : Block) (a : Keys) (n draws i : Usize)
    (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8) :
    let c := queryWord b i
    ∃ a' n', TranscriptF5.queries_loop0_loop0.body b a n draws i =
      Result.ok (.cont (a',n',inc draws,inc i)) ∧
      seen a' n' = (if c ∈ seen a n then seen a n else seen a n ++ [c]) := by
  obtain ⟨a',n',e,_,r⟩ := query_step_bound b a n draws i hn hd hi
  exact ⟨a',n',e,r⟩

theorem scan_step (b : Block) (a : Keys) (n draws i : Usize)
    (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8)
    {m : ℕ} (x : Fin (m+1) → Option U32) (hx : x 0 = some (queryWord b i)) :
    ∃ a' n', TranscriptF5.queries_loop0_loop0.body b a n draws i =
      Result.ok (.cont (a',n',inc draws,inc i)) ∧
      Partial.scan (m+1) x (seen a n).toFinset =
        Partial.scan m (Fin.tail x) (seen a' n').toFinset := by
  obtain ⟨a',n',e,r⟩ := query_step b a n draws i hn hd hi
  have lt : (seen a n).toFinset.card < 21 :=
    lt_of_le_of_lt (List.toFinset_card_le _) (by rw [seen,List.length_take]; exact lt_of_le_of_lt (min_le_left _ _) hn)
  refine ⟨a',n',e,?_⟩
  rw [Partial.scan,ite_eq_right lt.ne,hx,r]
  split
  · rename_i h
    simp
    congr 1
    ext v
    simp
    grind
  · simp
    congr 1
    ext v
    simp

theorem word_boundary (b : Block) (a : Keys) (n draws : Usize) :
    TranscriptF5.queries_loop0_loop0.body b a n draws 8#usize =
      Result.ok (.done (a,n,draws,false)) := by
  simp [TranscriptF5.queries_loop0_loop0.body]

theorem full_before_word (b : Block) (a : Keys) (draws i : Usize) (hi : i.val < 8) :
    TranscriptF5.queries_loop0_loop0.body b a 21#usize draws i =
      Result.ok (.done (a,21#usize,draws,true)) := by
  simp only [TranscriptF5.queries_loop0_loop0.body,QUERIES,
    show i < 8#usize from hi,↓reduceIte]

#print axioms query_step_bound
#print axioms query_step
#print axioms scan_step
#print axioms word_boundary
#print axioms full_before_word
end
end V2.Refine
