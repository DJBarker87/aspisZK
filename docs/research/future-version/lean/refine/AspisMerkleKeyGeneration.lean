import AspisMerkleSortLoop

/-! Exact emitted packed-key construction, before sorting. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
abbrev Queries := Aeneas.Std.Array U32 22#usize

def queryKeyValue (queries : Queries) (folded : Bool) (pos : Nat) : Nat :=
  (if folded then queries.val[pos]!.val / 4 else queries.val[pos]!.val) * 256 + pos

def KeyGenInv (queries : Queries) (folded : Bool) (s : KeyRange × Keys) : Prop :=
  s.1.end = 22#usize ∧ s.1.start.val ≤ 22 ∧
    ∀ pos, pos < s.1.start.val → keyAt s.2 pos = queryKeyValue queries folded pos

theorem query_index (queries : Queries) (folded : Bool) (pos : Usize)
    (bound : pos.val < 22) :
    (if folded then do
        let i ← Array.index_usize queries pos
        i / 4#u32
      else Array.index_usize queries pos)
      ⦃ index => index.val =
        if folded then queries.val[pos.val]!.val / 4 else queries.val[pos.val]!.val ⦄ := by
  cases folded
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step
    simp [getElem!_pos, *]
  · simp only [↓reduceIte]
    step
    step
    simp [getElem!_pos, *]

theorem key_generation_loop (queries : Queries) (folded : Bool)
    (keys : Keys) (iter : KeyRange) (inv : KeyGenInv queries folded (iter, keys)) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop0 iter queries folded keys
      ⦃ out => ∀ pos, pos < 22 → keyAt out pos = queryKeyValue queries folded pos ⦄ := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop0
  apply loop.spec_decr_nat (fun s => 22-s.1.start.val) (KeyGenInv queries folded)
    (fun out => ∀ pos, pos < 22 → keyAt out pos = queryKeyValue queries folded pos)
  · rintro ⟨range, current⟩ ⟨hend, hbound, hkeys⟩
    dsimp only at hend hbound hkeys
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop0.body
    step
    rename_i next
    have hend' : next.end = 22#usize := r_post1.trans hend
    simp only [hend] at r_post
    by_cases hlt : range.start.val < 22
    · simp only [show range.start.val < (22#usize).val by simpa using hlt,
        ↓reduceIte] at r_post
      rcases r_post with ⟨rfl, hstart⟩
      dsimp only
      apply spec_bind (query_index queries folded range.start hlt)
      intro index hindex
      simp only [lift, bind_ok]
      change (do
        let out ← Array.update current range.start (packKey index range.start)
        Result.ok (ControlFlow.cont (next, out) : ControlFlow (KeyRange × Keys) Keys)) ⦃ _ ⦄
      step
      dsimp only [KeyGenInv]
      refine ⟨⟨hend', by omega, ?_⟩, by omega⟩
      intro pos hp
      have hp22 : pos < 22 := by omega
      rw [out_post]
      by_cases he : pos = range.start.val
      · subst pos
        simp only [keyAt, Array.set_val_eq]
        rw [getElem!_pos _ _ (by simp; omega)]
        simp only [List.getElem_set_self]
        rw [packKey_val index range.start hlt]
        simp only [queryKeyValue, hindex]
      · have hold := hkeys pos (by omega)
        simpa [keyAt, Array.set_val_eq, List.getElem?_set, he, Ne.symm he] using hold
    · simp only [show ¬range.start.val < (22#usize).val by simpa using hlt,
        ↓reduceIte] at r_post
      rcases r_post with ⟨rfl, hstart⟩
      simp only [spec_ok]
      have heq : range.start.val = 22 := by omega
      simpa only [heq] using hkeys
  · exact inv

theorem key_generation_all (queries : Queries) (folded : Bool) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop0
      { start := 0#usize, «end» := 22#usize } queries folded (Array.repeat 22#usize 0#u64)
      ⦃ out => ∀ pos, pos < 22 → keyAt out pos = queryKeyValue queries folded pos ⦄ := by
  apply key_generation_loop
  refine ⟨rfl, ?_, ?_⟩
  · scalar_tac
  · intro pos hp
    have : pos < 0 := by simpa using hp
    omega

theorem key_generation_values (queries : Queries) (folded : Bool) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop0
      { start := 0#usize, «end» := 22#usize } queries folded (Array.repeat 22#usize 0#u64)
      ⦃ out => out.val.map UScalar.val =
        (List.range 22).map (queryKeyValue queries folded) ⦄ := by
  apply spec_mono (key_generation_all queries folded)
  intro out hout
  apply List.ext_getElem
  · simp
  · intro pos hp hp'
    have hb : pos < 22 := by simpa using hp
    have he := hout pos hb
    simpa only [List.getElem_map, List.getElem_range, keyAt,
      getElem!_pos out.val pos (by simpa using hb)] using he

/-- Complete source merged_keys semantics for arbitrary u32 query arrays. -/
theorem merged_keys_values (queries : Queries) (folded : Bool) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys queries folded
      ⦃ out => out.val.map UScalar.val =
        ((List.range 22).map (queryKeyValue queries folded)).mergeSort
          (fun a b => decide (a ≤ b)) ⦄ := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys
  apply spec_bind (key_generation_values queries folded)
  intro keys hkeys
  apply spec_mono (sorting_all_values keys)
  intro out hout
  simpa only [hkeys] using hout

#print axioms key_generation_values
#print axioms merged_keys_values

#print axioms query_index
#print axioms key_generation_loop
#print axioms key_generation_all
end AspisRefine.Merkle
