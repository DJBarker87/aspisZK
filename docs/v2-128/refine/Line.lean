import Queries
import SampleRead
import P10.Prefix

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format


def raw32 (b : Block) (i : Fin 8) : Fin (2^32) :=
  ⟨(chunk b.to_slice (4*i.val)).val,UScalar.hBounds _⟩

def digits32 (d : Digest) : Fin 8 → Fin (2^32) :=
  (finFunctionFinEquiv (m := 2^32) (n := 8)).symm d

theorem digest_words (b : Block) :
    digits32 (value b) = raw32 b := by
  let v : Fin ((2^32)^8) := ⟨(value b).val,(value b).isLt⟩
  change (finFunctionFinEquiv (m := 2^32) (n := 8)).symm v = _
  apply (finFunctionFinEquiv (m := 2^32) (n := 8)).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change (value b).val = _
  rw [← raw_number,finFunctionFinEquiv_apply]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.reduceAdd,Finset.univ_eq_empty,
    Finset.sum_empty,number,rawWords,raw,U32.cast_U64_val_eq,raw32,Nat.reduceMul]
  ring

def lineIndex : Line₁ ↪ U32 where
  toFun j := UScalar.ofNatCore (line j).val (by have := (line j).isLt; change _ < 2^32; omega)
  inj' := by
    intro x y h
    exact line.injective (Fin.ext (congrArg UScalar.val h))

theorem low_index (v : Line₁ × Fin 2048) : (word v).val % 2^21 = (line v.1).val := by
  change ((line v.1).val + 2^21 * v.2.val) % 2^21 = _
  simp

theorem query_line (b : Block) (j : Fin 8) (i : Usize) (hi : i.val = j.val) :
    lineIndex (word.symm (digits32 (value b) j)).1 =
      queryWord b i := by
  apply UScalar.val_eq_imp
  rw [digest_words,query_val,hi]
  change (line (word.symm (raw32 b j)).1).val = _
  rw [← low_index,Equiv.apply_symm_apply]
  simp only [raw32,chunk_val,Array.val_to_slice]

#print axioms digest_words
#print axioms low_index
#print axioms query_line
end
end V2.Refine
