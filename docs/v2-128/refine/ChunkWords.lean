import PartialChunks
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

def firstWords (x : Bytes) (n : ℕ) := ∀ i < n, Payload.word x (4*i) < p

theorem full_words (s : Slice U8) (k : Usize) (d n : ℕ) (pos : 0 < d)
    (width : k.val = 4*d) (h : k.val*n ≤ s.val.length ∧ s.val.length < k.val*(n+1)) :
    ∃ xs rem, core.slice.Slice.chunks_exact s k = Result.ok ⟨xs,rem⟩ ∧
      (∀ b ∈ xs, b.val.length = k.val) ∧
      ((∀ b ∈ xs, wordsOK (bytes b.val) k.val) ↔ firstWords (bytes s.val) (d*n)) := by
  obtain ⟨xs,rem,ev,cnt,part⟩ := full_list s k (by omega) n h
  have size (b : Slice U8) (hb : b ∈ xs) : b.val.length = k.val := by
    obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp hb
    exact (part j b e).1
  refine ⟨xs,rem,ev,size,?_⟩
  have oneword (j : ℕ) (b : Slice U8) (e : xs[j]? = some b) (i : ℕ) (hi : i < d) :
      Payload.word (bytes b.val) (4*i) = Payload.word (bytes s.val) (4*(d*j+i)) := by
    rw [(part _ _ e).2,slice_word _ _ _ _ (by omega),width,Nat.mul_add 4,Nat.mul_assoc]
  constructor
  · intro all r hr
    have lt : r/d < n := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm n])
    have e := List.getElem?_eq_getElem (show r/d < xs.length by omega)
    have a := (all _ (List.getElem_mem (show r/d < xs.length by omega))).2 (r%d)
      (by have := Nat.mod_lt r pos; omega)
    rwa [oneword _ _ e _ (Nat.mod_lt r pos),Nat.div_add_mod] at a
  · intro all b hb
    refine ⟨by rw [bytes_length,size b hb],fun i hi => ?_⟩
    obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp hb
    have lt := (List.getElem?_eq_some_iff.mp e).choose
    have le := Nat.mul_le_mul_left d (show j+1 ≤ n by omega)
    rw [Nat.mul_succ] at le
    rw [oneword _ _ e _ (by omega)]
    exact all _ (by omega)

#print axioms full_words
end
end V2.Refine
