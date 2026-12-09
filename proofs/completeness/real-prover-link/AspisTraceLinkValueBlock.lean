import AspisTraceLinkValue
import AspisTraceLinkOccupancyRow
import AspisTraceLinkBlock

/-! Emitted `write_value_block` (outer loop + partial rows 6, 7) and `write_aux_block`
(value block + occupancy rows 9, 10) for the pinned `ProverAspis` extraction. -/
set_option autoImplicit false

namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result ProverAspis.aspis_r0_writer_copies

theorem pval_w : (ProverAspis.aspis_r0_writer_copies.P : U32).val = 2147483647 := by
  rw [ProverAspis.aspis_r0_writer_copies.P]; simp

/-- Exact spec of emitted `m31_sub`: total for all U32, and canonical difference mod P for canonical inputs. -/
theorem m31_sub_ok (a b : U32) :
    ∃ r, m31_sub a b = ok r ∧
      (a.val < 2147483647 → b.val < 2147483647 →
        r.val = (a.val + 2147483647 - b.val) % 2147483647 ∧ r.val < 2147483647) := by
  unfold m31_sub
  simp only [lift, bind_ok]
  set i := U32.wrapping_add a ProverAspis.aspis_r0_writer_copies.P
  set s := U32.wrapping_sub i b
  by_cases h : s ≥ ProverAspis.aspis_r0_writer_copies.P
  · refine ⟨U32.wrapping_sub s ProverAspis.aspis_r0_writer_copies.P, by rw [if_pos h], fun ha hb => ?_⟩
    have hi : i.val = a.val + 2147483647 := by
      change (U32.wrapping_add a ProverAspis.aspis_r0_writer_copies.P).val = _
      rw [U32.wrapping_add_val_eq, pval_w]
      exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; simp; omega)
    have hs : s.val = a.val + 2147483647 - b.val := by
      change (U32.wrapping_sub i b).val = _
      rw [U32.wrapping_sub_val_eq, hi]
      have hge : b.val ≤ a.val + 2147483647 := by omega
      have hlt : a.val + 2147483647 - b.val < 2 ^ 32 := by omega
      have hsz : UScalarTy.U32.numBits = 32 := rfl
      rw [UScalar.size_def, hsz]
      omega
    have hge : 2147483647 ≤ s.val := by
      have : ProverAspis.aspis_r0_writer_copies.P.val ≤ s.val := by simpa [UScalar.le_equiv] using h
      rwa [pval_w] at this
    have hsub : (U32.wrapping_sub s ProverAspis.aspis_r0_writer_copies.P).val = s.val - 2147483647 := by
      rw [U32.wrapping_sub_val_eq, pval_w]
      have hsz : UScalarTy.U32.numBits = 32 := rfl
      rw [UScalar.size_def, hsz]
      omega
    rw [hsub, hs]
    constructor <;> omega
  · refine ⟨s, by rw [if_neg h], fun ha hb => ?_⟩
    have hi : i.val = a.val + 2147483647 := by
      change (U32.wrapping_add a ProverAspis.aspis_r0_writer_copies.P).val = _
      rw [U32.wrapping_add_val_eq, pval_w]
      exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; simp; omega)
    have hs : s.val = a.val + 2147483647 - b.val := by
      change (U32.wrapping_sub i b).val = _
      rw [U32.wrapping_sub_val_eq, hi]
      have hsz : UScalarTy.U32.numBits = 32 := rfl
      rw [UScalar.size_def, hsz]
      omega
    have hlt : s.val < 2147483647 := by
      have : ¬ ProverAspis.aspis_r0_writer_copies.P.val ≤ s.val := by simpa [UScalar.le_equiv] using h
      rw [pval_w] at this; omega
    rw [hs]
    constructor <;> omega

/-- Value cell specification for one entry j ∈ {0, 1, 2} (base = 2*j). -/
def valEntryCell (values : Array U32 3#usize) (j k : Nat) : Option Nat :=
  if InRows (2 * j) k then some ((values.val[j]!).val / 2 ^ tOf (2 * j) k % 2)
  else if k = 2 * j * 16 + 10 then some (values.val[j]!).val
  else none

/-- Disjointness of value entries for distinct j₁, j₂ < 3. -/
theorem valEntry_disjoint (j₁ j₂ k : Nat) (h1 : j₁ < 3) (h2 : j₂ < 3) (hne : j₁ ≠ j₂) :
    ¬ ((InRows (2 * j₁) k ∨ k = 2 * j₁ * 16 + 10) ∧ (InRows (2 * j₂) k ∨ k = 2 * j₂ * 16 + 10)) := by
  have hj1 : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 := by omega
  have hj2 : j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2 := by omega
  rcases hj1 with rfl | rfl | rfl <;> rcases hj2 with rfl | rfl | rfl <;>
    simp [InRows, xr] at hne ⊢ <;> omega

/-- Combined specification of the three value entries j = 0, 1, 2. -/
def valLoopCell (values : Array U32 3#usize) (j0 k : Nat) : Option Nat :=
  if j0 ≤ 0 ∧ (InRows 0 k ∨ k = 10) then valEntryCell values 0 k
  else if j0 ≤ 1 ∧ (InRows 2 k ∨ k = 42) then valEntryCell values 1 k
  else if j0 ≤ 2 ∧ (InRows 4 k ∨ k = 74) then valEntryCell values 2 k
  else none

theorem value_outer (values : Array U32 3#usize) :
    ∀ (n : Nat) (j : Usize) (block : Array U32 256#usize), j.val + n = 3 →
      ∃ b', write_value_block_loop0 values block j = ok b' ∧
        ∀ k, (b'.val[k]!).val = (valLoopCell values j.val k).getD (block.val[k]!).val
  | 0, j, block, h => by
      refine ⟨block, ?_, fun k => ?_⟩
      · rw [write_value_block_loop0, loop]
        simp only [write_value_block_loop0.body]
        rw [if_neg (by rw [UScalar.lt_equiv]; scalar_tac)]
        simp only [bind_ok]
      · unfold valLoopCell
        have hj : j.val = 3 := by omega
        simp [hj]
  | n + 1, j, block, h => by
      have hlt : j < 3#usize := by rw [UScalar.lt_equiv]; scalar_tac
      have hj3 : j.val < 3 := by omega
      have hbase : (Usize.wrapping_mul 2#usize j).val = 2 * j.val := umul _ _ (by simp; omega)
      have hb : (Usize.wrapping_mul 2#usize j).val = 0 ∨ (Usize.wrapping_mul 2#usize j).val = 2 ∨
          (Usize.wrapping_mul 2#usize j).val = 4 := by rw [hbase]; omega
      set base := Usize.wrapping_mul 2#usize j
      set raw := values.val[j.val]!
      obtain ⟨b1, hb1, hs1⟩ := value_inner raw base hb 30 0#u32 block (by simp)
      have hi16 : (Usize.wrapping_mul base 16#usize).val = 2 * j.val * 16 := by
        rw [umul _ _ (by rw [hbase]; simp; omega), hbase]; simp
      have hi10 : (Usize.wrapping_add (Usize.wrapping_mul base 16#usize) 10#usize).val =
          2 * j.val * 16 + 10 := by
        rw [uadd _ _ (by rw [hi16]; simp; omega), hi16]; simp
      have hlt256 : (Usize.wrapping_add (Usize.wrapping_mul base 16#usize) 10#usize).val <
          (256#usize).val := by rw [hi10]; simp; omega
      let b2 := b1.set (Usize.wrapping_add (Usize.wrapping_mul base 16#usize) 10#usize) raw
      have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := uadd _ _ (by scalar_tac)
      obtain ⟨b', hb', hs'⟩ := value_outer values n (Usize.wrapping_add j 1#usize) b2 (by rw [hj1]; omega)
      refine ⟨b', ?_, fun k => ?_⟩
      · rw [write_value_block_loop0, loop]
        simp only [write_value_block_loop0.body, if_pos hlt]
        rw [index_ok values j (show j.val < (3#usize).val by simpa using hj3)]
        simp only [lift, bind_ok]
        rw [hb1]
        simp only [lift, bind_ok]
        rw [update_ok b1 _ _ hlt256]
        simp only [bind_ok]
        simpa only [write_value_block_loop0, write_value_block_loop0.body, lift, bind_ok] using hb'
      · rw [hs' k, hj1]
        have hb2k : (b2.val[k]!).val =
            if k = 2 * j.val * 16 + 10 then raw.val
            else if InRows (2 * j.val) k then raw.val / 2 ^ tOf (2 * j.val) k % 2
            else (block.val[k]!).val := by
          change ((b1.set _ raw).val[k]!).val = _
          rw [set_get b1 _ _ hlt256 k, hi10]
          by_cases hk : k = 2 * j.val * 16 + 10
          · rw [if_pos hk, if_pos hk]
          · rw [if_neg hk, if_neg hk, hs1 k, hbase]
            simp only [show (0#u32 : U32).val = 0 by simp, Nat.zero_le, and_true]
        have hnot10 : ¬ InRows (2 * j.val) (2 * j.val * 16 + 10) := by
          unfold InRows xr; omega
        have hb2k' : (b2.val[k]!).val = (valEntryCell values j.val k).getD (block.val[k]!).val := by
          rw [hb2k]; unfold valEntryCell
          by_cases hi : InRows (2 * j.val) k
          · have hne : k ≠ 2 * j.val * 16 + 10 := fun e => hnot10 (e ▸ hi)
            rw [if_neg hne, if_pos hi, if_pos hi]; rfl
          · rw [if_neg hi, if_neg hi]
            by_cases hk : k = 2 * j.val * 16 + 10
            · rw [if_pos hk, if_pos hk]; rfl
            · rw [if_neg hk, if_neg hk]; rfl
        rw [hb2k']
        have hjcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hjcases with h0 | h1 | h2
        · unfold valLoopCell
          simp only [h0]
          by_cases c0 : InRows 0 k ∨ k = 10
          · have nc1 : ¬ (InRows 2 k ∨ k = 42) := fun c1 => valEntry_disjoint 0 1 k (by omega) (by omega) (by omega) ⟨c0, c1⟩
            have nc2 : ¬ (InRows 4 k ∨ k = 74) := fun c2 => valEntry_disjoint 0 2 k (by omega) (by omega) (by omega) ⟨c0, c2⟩
            simp [c0, nc1, nc2]
          · have hnone : valEntryCell values 0 k = none := by
              unfold valEntryCell; rw [if_neg (not_or.mp c0).1, if_neg (not_or.mp c0).2]
            simp [c0, hnone]
        · unfold valLoopCell
          simp only [h1]
          by_cases c1 : InRows 2 k ∨ k = 42
          · have nc2 : ¬ (InRows 4 k ∨ k = 74) := fun c2 => valEntry_disjoint 1 2 k (by omega) (by omega) (by omega) ⟨c1, c2⟩
            simp [c1, nc2]
          · have hnone : valEntryCell values 1 k = none := by
              unfold valEntryCell; rw [if_neg (not_or.mp c1).1, if_neg (not_or.mp c1).2]
            simp [c1, hnone]
        · unfold valLoopCell
          simp only [h2]
          by_cases c2 : InRows 4 k ∨ k = 74
          · simp [c2]
          · have hnone : valEntryCell values 2 k = none := by
              unfold valEntryCell; rw [if_neg (not_or.mp c2).1, if_neg (not_or.mp c2).2]
            simp [c2, hnone]

/-- Closed-form cell value of `write_value_block` given the computed partial word `p`. -/
def valueBlockCell (values : Array U32 3#usize) (p : U32) (k : Nat) : Nat :=
  if k = 96 then (values.val[0]!).val
  else if k = 97 then (values.val[1]!).val
  else if k = 98 then p.val
  else if k = 112 then p.val
  else if k = 113 then (values.val[2]!).val
  else (valLoopCell values 0 k).getD 0

theorem value_block_spec (values : Array U32 3#usize) :
    ∃ b p, write_value_block values = ok b ∧ m31_sub (values.val[0]!) (values.val[1]!) = ok p ∧
      ∀ k, (b.val[k]!).val = valueBlockCell values p k := by
  obtain ⟨b1, hb1, hs1⟩ := value_outer values 3 0#usize (Array.repeat 256#usize 0#u32) (by simp)
  obtain ⟨p, hp, _⟩ := m31_sub_ok (values.val[0]!) (values.val[1]!)
  have h60 : (Usize.wrapping_mul 6#usize 16#usize).val = 96 := umul _ _ (by simp)
  have h61 : (Usize.wrapping_add (Usize.wrapping_mul 6#usize 16#usize) 1#usize).val = 97 := by
    rw [uadd _ _ (by rw [h60]; simp), h60]; simp
  have h62 : (Usize.wrapping_add (Usize.wrapping_mul 6#usize 16#usize) 2#usize).val = 98 := by
    rw [uadd _ _ (by rw [h60]; simp), h60]; simp
  have h70 : (Usize.wrapping_mul 7#usize 16#usize).val = 112 := umul _ _ (by simp)
  have h71 : (Usize.wrapping_add (Usize.wrapping_mul 7#usize 16#usize) 1#usize).val = 113 := by
    rw [uadd _ _ (by rw [h70]; simp), h70]; simp
  let b2 := b1.set (Usize.wrapping_mul 6#usize 16#usize) (values.val[0]!)
  let b3 := b2.set (Usize.wrapping_add (Usize.wrapping_mul 6#usize 16#usize) 1#usize) (values.val[1]!)
  let b4 := b3.set (Usize.wrapping_add (Usize.wrapping_mul 6#usize 16#usize) 2#usize) p
  let b5 := b4.set (Usize.wrapping_mul 7#usize 16#usize) p
  let b6 := b5.set (Usize.wrapping_add (Usize.wrapping_mul 7#usize 16#usize) 1#usize) (values.val[2]!)
  refine ⟨b6, p, ?_, hp, fun k => ?_⟩
  · unfold write_value_block
    dsimp only
    rw [hb1]
    simp only [bind_ok]
    rw [index_ok values 0#usize (by simp)]
    simp only [bind_ok]
    rw [index_ok values 1#usize (by simp)]
    simp only [bind_ok, show (0#usize : Usize).val = 0 by simp, show (1#usize : Usize).val = 1 by simp]
    rw [hp]
    simp only [lift, bind_ok]
    rw [update_ok b1 _ _ (by rw [h60]; simp)]
    simp only [lift, bind_ok]
    rw [update_ok b2 _ _ (by rw [h61]; simp)]
    simp only [lift, bind_ok]
    rw [update_ok b3 _ _ (by rw [h62]; simp)]
    simp only [lift, bind_ok]
    rw [update_ok b4 _ _ (by rw [h70]; simp)]
    simp only [bind_ok]
    rw [index_ok values 2#usize (by simp)]
    simp only [lift, bind_ok, show (2#usize : Usize).val = 2 by simp]
    rw [update_ok b5 _ _ (by rw [h71]; simp)]
  · change (b6.val[k]!).val = valueBlockCell values p k
    dsimp only [b6, b5, b4, b3, b2]
    rw [set_get _ _ _ (by rw [h71]; simp) k, h71]
    by_cases e113 : k = 113
    · subst e113; simp [valueBlockCell]
    · rw [if_neg e113, set_get _ _ _ (by rw [h70]; simp) k, h70]
      by_cases e112 : k = 112
      · subst e112; simp [valueBlockCell]
      · rw [if_neg e112, set_get _ _ _ (by rw [h62]; simp) k, h62]
        by_cases e98 : k = 98
        · subst e98; simp [valueBlockCell]
        · rw [if_neg e98, set_get _ _ _ (by rw [h61]; simp) k, h61]
          by_cases e97 : k = 97
          · subst e97; simp [valueBlockCell]
          · rw [if_neg e97, set_get _ _ _ (by rw [h60]; simp) k, h60]
            by_cases e96 : k = 96
            · subst e96; simp [valueBlockCell]
            · rw [if_neg e96, hs1 k, rep256 k]
              simp [valueBlockCell, e96, e97, e98, e112, e113]

/-- Closed-form cell value of `write_aux_block`: rows 9 and 10 are occupancy, all others are value block. -/
def auxBlockCell (values : Array U32 3#usize) (input output : OccRecord) (p : U32) (k : Nat) : Nat :=
  if 160 ≤ k ∧ k < 176 then ((occRowCell output (k - 160)).map (·.val)).getD (valueBlockCell values p k)
  else if 144 ≤ k ∧ k < 160 then ((occRowCell input (k - 144)).map (·.val)).getD (valueBlockCell values p k)
  else valueBlockCell values p k

theorem aux_block_spec (values : Array U32 3#usize) (input output : OccRecord) :
    ∃ b p, write_aux_block values input output = ok b ∧
      m31_sub (values.val[0]!) (values.val[1]!) = ok p ∧
      ∀ k, (b.val[k]!).val = auxBlockCell values input output p k := by
  obtain ⟨b0, p, hb0, hp, hs0⟩ := value_block_spec values
  obtain ⟨b1, hb1, hs1⟩ := occ_row b0 9#usize (by simp) input
  obtain ⟨b2, hb2, hs2⟩ := occ_row b1 10#usize (by simp) output
  refine ⟨b2, p, ?_, hp, fun k => ?_⟩
  · unfold write_aux_block
    rw [hb0]; simp only [bind_ok]
    rw [hb1]; simp only [bind_ok]
    exact hb2
  · rw [hs2 k]
    simp only [show (10#usize : Usize).val * 16 = 160 by simp,
               show (10#usize : Usize).val * 16 + 16 = 176 by simp]
    unfold auxBlockCell
    by_cases h10 : 160 ≤ k ∧ k < 176
    · rw [if_pos h10, if_pos h10]
      have hb1k : (b1.val[k]!).val = valueBlockCell values p k := by
        rw [hs1 k]
        simp only [show (9#usize : Usize).val * 16 = 144 by simp,
                   show (9#usize : Usize).val * 16 + 16 = 160 by simp]
        rw [if_neg (by omega), hs0 k]
      cases hcell : occRowCell output (k - 160) with
      | none => simpa using hb1k
      | some v => simp
    · rw [if_neg h10, if_neg h10, hs1 k]
      simp only [show (9#usize : Usize).val * 16 = 144 by simp,
                 show (9#usize : Usize).val * 16 + 16 = 160 by simp]
      by_cases h9 : 144 ≤ k ∧ k < 160
      · rw [if_pos h9, if_pos h9]
        cases hcell : occRowCell input (k - 144) with
        | none => simpa using hs0 k
        | some v => simp
      · rw [if_neg h9, if_neg h9, hs0 k]

#print axioms pval_w
#print axioms m31_sub_ok
#print axioms valEntry_disjoint
#print axioms value_outer
#print axioms value_block_spec
#print axioms aux_block_spec
end AspisRefine.TraceLink
