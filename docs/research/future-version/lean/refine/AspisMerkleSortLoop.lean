import AspisMerkleSortInvariant
import Aeneas
import Mathlib.Data.List.Sort

/-! The complete emitted outer sorting loop preserves the key multiset and
produces ascending numeric packed keys. Key construction/model decoding are
separate joins. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP

abbrev KeyRange := core.ops.range.Range Usize

def SortInv (original : Keys) (s : KeyRange × Keys) : Prop :=
  s.1.end = 22#usize ∧ s.1.start.val ≤ 22 ∧
  PrefixOrdered s.2 s.1.start.val ∧ s.2.val.Perm original.val

theorem sorting_loop (original keys : Keys) (iter : KeyRange)
    (inv : SortInv original (iter, keys)) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1 iter keys
      ⦃ out => PrefixOrdered out 22 ∧ out.val.Perm original.val ⦄ := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1
  apply loop.spec_decr_nat (fun s => 22 - s.1.start.val) (SortInv original)
    (fun out => PrefixOrdered out 22 ∧ out.val.Perm original.val)
  · rintro ⟨range, current⟩ ⟨hend, hbound, horder, hperm⟩
    dsimp only at hend hbound horder hperm
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1.body
    step
    rename_i next
    have hend' : next.end = 22#usize := r_post1.trans hend
    by_cases hlt : range.start.val < 22
    · have hi : range.start.val < 22 := hlt
      simp only [hend] at r_post
      simp only [show range.start.val < (22#usize).val by simpa using hlt,
        ↓reduceIte] at r_post
      rcases r_post with ⟨rfl, hstart⟩
      dsimp only
      rw [insertion_loop current range.start hi]
      simp only [bind_ok, spec_ok]
      dsimp only [SortInv]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact hend'
      · omega
      · rw [hstart]
        exact (insertion_extends_order current range.start hi horder).2
      · exact (insertPass_perm current range.start.val hi).trans hperm
      · omega
    · simp only [hend] at r_post
      simp only [show ¬range.start.val < (22#usize).val by simpa using hlt,
        ↓reduceIte] at r_post
      rcases r_post with ⟨rfl, hstart⟩
      simp only [spec_ok]
      have heq : range.start.val = 22 := by omega
      exact ⟨by simpa only [heq] using horder, hperm⟩
  · exact inv

theorem sorting_all (keys : Keys) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1
      { start := 1#usize, «end» := 22#usize } keys
      ⦃ out => PrefixOrdered out 22 ∧ out.val.Perm keys.val ⦄ := by
  apply sorting_loop keys keys _
  refine ⟨rfl, ?_, ?_, List.Perm.refl _⟩
  · scalar_tac
  · intro a b hab hb
    have : b < 1 := by simpa using hb
    omega

theorem prefixOrdered_pairwise (keys : Keys) (ordered : PrefixOrdered keys 22) :
    (keys.val.map UScalar.val).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_map] at ha hb
  have h := ordered a b hab (by simpa using hb)
  simpa only [keyAt, getElem!_pos keys.val a ha, getElem!_pos keys.val b hb,
    List.getElem_map] using h

/-- The complete source sorting loop returns the canonical sorted multiset,
with repeated numeric keys retained. -/
theorem sorting_all_values (keys : Keys) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1
      { start := 1#usize, «end» := 22#usize } keys
      ⦃ out => out.val.map UScalar.val =
        (keys.val.map UScalar.val).mergeSort (fun a b => decide (a ≤ b)) ⦄ := by
  apply spec_mono (sorting_all keys)
  intro out hout
  have perm := (hout.2.map UScalar.val).trans
    (List.mergeSort_perm (keys.val.map UScalar.val) (fun a b => decide (a ≤ b))).symm
  exact perm.eq_of_pairwise' (prefixOrdered_pairwise out hout.1)
    (List.pairwise_mergeSort' (· ≤ ·) _)

#print axioms prefixOrdered_pairwise
#print axioms sorting_all_values

#print axioms sorting_loop
#print axioms sorting_all
end AspisRefine.Merkle
