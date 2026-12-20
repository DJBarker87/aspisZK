import Path
import P10.Prefix

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def seen (a : Keys) (n : Usize) := a.val.take n.val

theorem duplicate (a : Keys) (n : Usize) (c : U32) (k : Usize) (hn : n.val ≤ 21) :
    TranscriptF5.queries_loop0_loop0_loop0 a n c k =
      Result.ok (decide (c ∈ (seen a n).drop k.val)) := by
  generalize he : n.val - k.val = m
  have len : (seen a n).length = n.val := by
    rw [seen,List.length_take,a.property,UScalar.ofNatCore_val_eq,Nat.min_eq_left hn]
  induction m generalizing k with
  | zero =>
    have hg : ¬ k < n := Nat.not_lt.mpr (by omega)
    unfold TranscriptF5.queries_loop0_loop0_loop0
    rw [loop,List.drop_eq_nil_of_le (by omega)]
    simp only [TranscriptF5.queries_loop0_loop0_loop0.body,hg,↓reduceIte,bind_ok]
    simp
  | succ m ih =>
    have hg : k < n := by change k.val < n.val; omega
    have hl : k.val < 21 := lt_of_lt_of_le hg hn
    have hk : k.val < (seen a n).length := by rw [len]; exact hg
    have hget : (seen a n)[k.val] = get21 a k := by
      have h : k.val < a.val.length := by rw [a.property]; exact hl
      simp [seen,get21,List.getElem?_eq_getElem h]
    have rec' := ih (inc k) (by rw [inc,next_val k n hg]; omega)
    unfold TranscriptF5.queries_loop0_loop0_loop0 at rec' ⊢
    unfold inc at rec'
    rw [loop,List.drop_eq_getElem_cons hk,hget]
    by_cases e : get21 a k = c
    · simp only [TranscriptF5.queries_loop0_loop0_loop0.body,hg,↓reduceIte,
        get_ok _ _ hl,bind_ok,e,List.mem_cons,eq_self,true_or,decide_true]
    · simp only [TranscriptF5.queries_loop0_loop0_loop0.body,hg,↓reduceIte,get_ok _ _ hl,
        bind_ok,e,bind_lift,List.mem_cons,Ne.symm e,false_or]
      rw [next_val k n hg] at rec'
      simpa only [TranscriptF5.queries_loop0_loop0_loop0.body,bind_lift] using rec'

def queryWord (b : Block) (i : Usize) :=
  chunk (Array.to_slice b) (4*i.val) &&& U32.wrapping_sub
    (U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS)) 1#u32

theorem query_val (b : Block) (i : Usize) :
    (queryWord b i).val = Payload.word (bytes b.val) (4*i.val) % 2^21 := by
  rw [queryWord,UScalar.val_and,chunk_val,Array.val_to_slice]
  have e : (U32.wrapping_sub
      (U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS)) 1#u32).val = 2^21-1 := by
    have he : UScalar.cast .U32 TREE_LEVELS = 21#u32 := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [TREE_LEVELS]; decide),TREE_LEVELS]
      rfl
    rw [he]
    decide
  rw [e,Nat.and_two_pow_sub_one_eq_mod]

theorem block_at (b : Block) (i : Usize) (hi : i.val < 32) :
    Array.index_usize b i = Result.ok (atByte (Array.to_slice b) i.val) := by
  have h : i.val < b.val.length := by rw [b.property]; exact hi
  simp [Array.index_usize,atByte,List.getElem?_eq_getElem h]

#print axioms duplicate
#print axioms query_val
#print axioms block_at
end
end V2.Refine
