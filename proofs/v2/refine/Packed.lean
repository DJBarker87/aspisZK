import Line
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format


open scoped Classical

theorem scan_map {A B : Type} (e : A ↪ B) (n : ℕ) (x : Fin n → Option A) (s : Finset A) :
    Partial.scan n (fun i => (x i).map e) (s.map e) =
      (Partial.scan n x s).map (Finset.map e) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Partial.scan,Partial.scan,Finset.card_map]
    by_cases h : s.card = 21
    · simp [h]
    rw [ite_eq_right h,ite_eq_right h]
    cases a : x 0 with
    | none => simp [a]
    | some u =>
      simp only [a,Option.map_some,Option.bind_eq_bind,Option.bind_some,Finset.map_insert,
        Fin.tail]
      have h' := ih (Fin.tail x) (insert u s)
      rw [Finset.map_insert] at h'
      exact h'

theorem word_length (d : Block) (k : ℕ) (i : Usize) : (words d i k).length = k := by
  induction k generalizing i <;> simp_all [words]

theorem word_position (d : Block) (k : ℕ) (i : Usize) (j : Fin 8)
    (lo : i.val ≤ j.val) (hi : j.val < i.val+k) :
    (words d i k)[j.val-i.val]? = some (lineIndex (word.symm (digits32 (value d) j)).1) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [words]
    by_cases h : i.val = j.val
    · rw [h,Nat.sub_self,List.getElem?_cons_zero,query_line d j i h]
    have next : (inc i).val = i.val+1 := next_val i 8#usize (lo.trans_lt j.isLt)
    rw [show j.val-i.val = j.val-(inc i).val+1 by omega,List.getElem?_cons_succ]
    exact ih _ (by omega) (by omega)

def probeBlock (H : Bytes → Block) (p : ℕ) (d : Block) (i : ℕ) :=
  if i < p then some (value (H (suffix (afterBlocks H i d) 1))) else none

theorem output_position (H : Bytes → Block) (p : ℕ) (d : Block) (i : ℕ) (j : Fin 8) :
    (outputs H p d)[j.val + 8*i]? =
      (probeBlock H p d i).map (fun u => lineIndex (word.symm (digits32 u j)).1) := by
  induction p generalizing i d with
  | zero => simp [outputs,probeBlock]
  | succ p ih =>
    rw [outputs]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [word_length]; omega)]
      simpa [probeBlock,afterBlocks] using word_position (H (suffix d 1)) 8 0#usize j (by simp) (by simp)
    | succ i =>
      rw [List.getElem?_append_right (by rw [word_length]; omega),word_length,
        show j.val+8*(i+1)-8 = j.val+8*i by omega,ih]
      simp [probeBlock,afterBlocks]

theorem unpack_position (H : Bytes → Block) (p : ℕ) (d : Block) (i : Fin 64) :
    (outputs H p d)[i.val]? =
      (Partial.unpack (fun j => probeBlock H p d j.val) i).map lineIndex := by
  let e := finProdFinEquiv (m := 8) (n := 8)
  obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective i
  change (outputs H p d)[(e (u,v)).val]? = ((probeBlock H p d (e.symm (e (u,v))).1.val).map
    (fun t => (word.symm (digits32 t (e.symm (e (u,v))).2)).1)).map lineIndex
  rw [e.symm_apply_apply]
  rw [Option.map_map]
  exact output_position H p d u.val v

#print axioms scan_map
#print axioms word_length
#print axioms word_position
#print axioms output_position
#print axioms unpack_position
end
end V2.Refine
