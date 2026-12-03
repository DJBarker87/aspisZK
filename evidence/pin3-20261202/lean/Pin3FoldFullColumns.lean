import Pin3FoldBase

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

private theorem full_columns_loop_spec
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (n : Nat) (ok1 : Bool) (lane : Usize) (hn : lane.val + n = 29) :
    ∃ b : Bool, host_sumcheck.full_columns_loop columns ok1 lane = ok b ∧
      (b = true ↔ ok1 = true ∧ ∀ l, lane.val ≤ l → l < 29 → (columns.val[l]!).val.length = 1024) := by
  induction n generalizing ok1 lane with
  | zero =>
    have hge : ¬ (lane < 29#usize) := by
      intro h; have : lane.val < 29 := h; omega
    have hbody : host_sumcheck.full_columns_loop.body columns ok1 lane = ok (.done ok1) := by
      unfold host_sumcheck.full_columns_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨ok1, ?_, ?_⟩
    · unfold host_sumcheck.full_columns_loop
      exact loop_done_step _ _ _ hbody
    · constructor
      · intro h; exact ⟨h, fun l h1 h2 => by omega⟩
      · intro h; exact h.1
  | succ n ih =>
    have hlt : lane < 29#usize := by
      change lane.val < 29; omega
    have hclen : columns.val.length = 29 := by simpa using columns.property
    have hlen : lane.val < columns.val.length := by omega
    have hidx : Array.index_usize columns lane = ok (columns.val[lane.val]!) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hlen]
    have h1val : (1#usize).val = 1 := rfl
    have hstep_val : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_val lane 1#usize (by omega)
    set v := columns.val[lane.val]!
    set ok2 : Bool := if alloc.vec.Vec.len v != 1024#usize then false else ok1
    have hbody : host_sumcheck.full_columns_loop.body columns ok1 lane =
        ok (.cont (ok2, Usize.wrapping_add lane 1#usize)) := by
      unfold host_sumcheck.full_columns_loop.body
      simp only [hlt, ↓reduceIte, hidx, lift, bind_ok]
      by_cases hne : alloc.vec.Vec.len v != 1024#usize
      · simp [ok2, hne, bind_ok]
      · simp [ok2, hne, bind_ok]
    obtain ⟨b, hrec, hb⟩ := ih ok2 (Usize.wrapping_add lane 1#usize) (by omega)
    refine ⟨b, ?_, ?_⟩
    · unfold host_sumcheck.full_columns_loop
      refine loop_cont_step _ _ _ _ hbody ?_
      simpa [host_sumcheck.full_columns_loop] using hrec
    · have hne_iff : (alloc.vec.Vec.len v != 1024#usize) = true ↔ v.val.length ≠ 1024 := by
        simp only [bne_iff_ne, ne_eq]
        constructor
        · intro h hlen1024
          apply h
          apply UScalar.eq_of_val_eq
          simpa [alloc.vec.Vec.len] using hlen1024
        · intro h heq
          apply h
          have := congrArg UScalar.val heq
          simpa [alloc.vec.Vec.len] using this
      rw [hb]
      by_cases hv : v.val.length = 1024
      · have hne_false : (alloc.vec.Vec.len v != 1024#usize) = false := by
          cases h : (alloc.vec.Vec.len v != 1024#usize)
          · rfl
          · exfalso; exact (hne_iff.mp h) hv
        have hok2 : ok2 = ok1 := by simp [ok2, hne_false]
        rw [hok2]
        constructor
        · rintro ⟨h1, hall⟩
          refine ⟨h1, fun l hl1 hl2 => ?_⟩
          by_cases heq : l = lane.val
          · subst heq; exact hv
          · exact hall l (by omega) hl2
        · rintro ⟨h1, hall⟩
          exact ⟨h1, fun l hl1 hl2 => hall l (by omega) hl2⟩
      · have hne_true : (alloc.vec.Vec.len v != 1024#usize) = true := hne_iff.mpr hv
        have hok2 : ok2 = false := by simp [ok2, hne_true]
        rw [hok2]
        constructor
        · rintro ⟨hfalse, _⟩; cases hfalse
        · rintro ⟨_, hall⟩; exact absurd (hall lane.val (le_refl _) (by omega)) hv

theorem full_columns_spec
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) :
    ∃ b : Bool, host_sumcheck.full_columns columns = ok b ∧
      (b = true ↔ ColumnShape columns) := by
  unfold host_sumcheck.full_columns
  obtain ⟨b, h, hb⟩ := full_columns_loop_spec columns 29 true 0#usize (by decide)
  refine ⟨b, h, ?_⟩
  rw [hb]
  constructor
  · rintro ⟨_, hall⟩ lane hl; exact hall lane (Nat.zero_le _) hl
  · intro hall; exact ⟨rfl, fun lane _ hl => hall lane hl⟩

theorem full_columns_true
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns) :
    host_sumcheck.full_columns columns = ok true := by
  obtain ⟨b, h, hb⟩ := full_columns_spec columns
  have : b = true := hb.mpr hcols
  simpa [this] using h

theorem full_columns_false
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ¬ ColumnShape columns) :
    host_sumcheck.full_columns columns = ok false := by
  obtain ⟨b, h, hb⟩ := full_columns_spec columns
  cases b
  · exact h
  · exact absurd (hb.mp rfl) hcols

#print axioms full_columns_spec
#print axioms full_columns_true
#print axioms full_columns_false

end Pin3Fold
