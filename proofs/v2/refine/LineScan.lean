import Packed
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format


open scoped Classical

theorem scan_extend {A : Type} (m : ℕ) (x y : Fin m → Option A) (s : Finset A)
    (agree : ∀ i v, x i = some v → y i = some v) (u : Finset A)
    (ok : Partial.scan m x s = some u) :
    Partial.scan m y s = some u := by
  induction m generalizing s with
  | zero => exact ok
  | succ m ih =>
    rw [Partial.scan] at ok ⊢
    by_cases h : s.card = 21
    · simpa [h] using ok
    rw [ite_eq_right h] at ok ⊢
    cases hx : x 0 with
    | none => simp [hx] at ok
    | some a =>
      rw [hx] at ok
      rw [agree 0 a hx]
      exact ih (Fin.tail x) (Fin.tail y) (insert a s) (fun i => agree i.succ) ok

theorem line_scan (H : Bytes → Block) (p : ℕ) (d : Block) (s : Finset U32)
    (scan : readWords 64 (outputs H p d) ∅ = some s)
    (probe : Fin 8 → Option Digest)
    (record : ∀ j : Fin 8, j.val < p → probe j = some (value (H (suffix (afterBlocks H j.val d) 1)))) :
    ∃ lines : Finset Line₁, Partial.scan 64 (Partial.unpack probe) ∅ = some lines ∧
      lines.map lineIndex = s := by
  let x := fun j : Fin 8 => probeBlock H p d j.val
  have ok := scan_map lineIndex 64 (Partial.unpack x) ∅
  rw [Finset.map_empty,show (fun i => (Partial.unpack x i).map lineIndex) =
      (fun i : Fin 64 => (outputs H p d)[i.val]?) from funext (fun i => (unpack_position H p d i).symm)] at ok
  rw [readWords] at scan
  obtain ⟨lines,r,e⟩ := Option.map_eq_some_iff.mp (ok.symm.trans scan)
  refine ⟨lines,scan_extend 64 _ _ _ ?_ _ r,e⟩
  intro i v h
  let j := (finProdFinEquiv (m := 8) (n := 8)).symm i
  have view (z : Fin 8 → Option Digest) : Partial.unpack z i =
      (z j.1).map (fun a => (word.symm (digits32 a j.2)).1) := rfl
  rw [view] at h ⊢
  by_cases lt : j.1.val < p
  · rw [record _ lt]
    simpa only [x,probeBlock,lt,↓reduceIte] using h
  · simp [x,probeBlock,lt] at h

theorem query_lines (H : Bytes → Block) (h : SHA H) (st : State) (data : Slice U8)
    (len : data.val.length < 2^32) :
    let d := H (absorbKey st 34#u8 data)
    ∃ u v, ∃ last : Fin 8, let p := last.val+1
      TranscriptF5.queries sha st 34#u8 data =
        Result.ok (queryResult u v,{st with state := afterBlocks H p d}) ∧
      Good u v ∧ (v.val < 21 → p = 8) ∧
      ∀ probe : Fin 8 → Option Digest,
        (∀ j : Fin 8, j.val < p → probe j = some (value (H (suffix (afterBlocks H j.val d) 1)))) →
        ∃ lines : Finset Line₁, Partial.scan 64 (Partial.unpack probe) ∅ = some lines ∧
          lines.map lineIndex = (seen u v).toFinset ∧ lines.card = v.val := by
  intro d
  obtain ⟨u,v,last,run,good,limit,scan,_⟩ := queries H h st data len
  refine ⟨u,v,last,run,good,limit,?_⟩
  intro probe log
  obtain ⟨lines,r,e⟩ := line_scan H (last.val+1) d _ scan probe log
  exact ⟨lines,r,e,by rw [← Finset.card_map (f := lineIndex),e,count_seen good]⟩

#print axioms scan_extend
#print axioms line_scan
#print axioms query_lines
end
end V2.Refine
