import AspisDigWords
import R0C.ModuloField

set_option autoImplicit false
namespace AspisRefine.SamplerWords
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep
open SamplerDivision

theorem fill_low (b : DigestBytes) (n i j : Nat) (h : i+n ≤ 8) (a : Words)
    (hj : j < i) (h8 : j < 8) :
    SamplerDecode.limb (fill b n i h a) ⟨j,h8⟩ = SamplerDecode.limb a ⟨j,h8⟩ := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    simp only [fill]
    rw [ih (i+1) (by omega) _ (by omega)]
    simp only [SamplerDecode.limb, Array.from_val]
    rw [List.getElem_set_ne (by omega)]

theorem fill_digit (b : DigestBytes) (n i j : Nat) (h : i+n ≤ 8) (a : Words)
    (hij : i ≤ j) (hjn : j < i+n) :
    SamplerDecode.limb (fill b n i h a) ⟨j,by omega⟩ = word b ⟨j,by omega⟩ := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    by_cases he : j=i
    · subst j
      simp only [fill]
      rw [fill_low b n (i+1) i (by omega) _ (by omega)]
      simp only [SamplerDecode.limb, Array.from_val]
      rw [List.getElem_set_self]
    · simp only [fill]
      exact ih (i+1) (by omega) _ (by omega) (by omega)

def loaded (b : DigestBytes) : Words := Array.from (List.ofFn (word b)) (by simp)

theorem loaded_limb (b : DigestBytes) (i : Fin 8) :
    SamplerDecode.limb (loaded b) i = word b i := by
  simp only [SamplerDecode.limb, loaded, Array.from_val, List.getElem_ofFn]

theorem filled (b : DigestBytes) :
    fill b 8 0 (by omega) (Array.repeat 8#usize 0#u32) = loaded b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have h8 : j < 8 := by simpa using hj
    exact (fill_digit b 8 0 j (by omega) _ (by omega) h8).trans
      (loaded_limb b ⟨j,h8⟩).symm

theorem load_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.qm31_digits_loop0 b (Array.repeat 8#usize 0#u32) 0#usize =
      .ok (loaded b) := by
  exact (loop_fill b 8 _ 0#usize (by simp)).trans
    (congrArg Result.ok (by simpa only [show (0#usize).val = 0 from rfl] using filled b))

theorem value_ofFn {n : Nat} (w : Fin n → U32) :
    value (List.ofFn w) = ∑ j : Fin n, (w j).val * B^j.val := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp only [List.ofFn_succ, value, ih, Fin.sum_univ_succ, Fin.val_zero,
      Fin.val_succ, pow_zero, Nat.mul_one, pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Only the fixed 32-term positional polynomial is expanded; the long-division
recurrence is never reduced. All bytes remain symbolic. -/
theorem loaded_rank (s : State) : prefixValue (loaded (bytesOf s)) 8 =
    (R0C.ModuloField.blockRank s).val := by
  rw [R0C.ModuloField.blockRank_value]
  change value ((List.ofFn (word (bytesOf s))).take 8) = _
  rw [List.take_of_length_le (by simp), value_ofFn]
  simp only [word_model, AspisV8R19.SamplerWords.word, B, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num only [Fin.succ, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow]
  simp only [Fin.mk_zero]
  ring

#print axioms fill_low
#print axioms fill_digit
#print axioms filled
#print axioms value_ofFn
#print axioms load_total
#print axioms loaded_limb
#print axioms loaded_rank
end AspisRefine.SamplerWords
