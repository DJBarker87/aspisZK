import AspisPoolSuccess
import contracts.SdkTypeModels_poolPubkeyEq

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

private theorem repeat_true (keys : Array solana_pubkey.Pubkey 18#usize)
    (count left right : Usize) :
    processor.keys_repeat_loop keys count true left right = .ok true := by
  unfold processor.keys_repeat_loop
  rw [loop]
  simp [processor.keys_repeat_loop.body]

/-- Internal scan invariant. It is initialized below, never a caller premise. -/
def KeysScanned (keys : Array solana_pubkey.Pubkey 18#usize)
    (count left right : Usize) : Prop :=
  ∀ i j : Usize, i.val < j.val → j.val < count.val →
    (i.val < left.val ∨ (i = left ∧ j.val < right.val)) →
    ∀ a b, Array.index_usize keys i = .ok a →
      Array.index_usize keys j = .ok b → a ≠ b

private theorem scan_finish
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keys : Array solana_pubkey.Pubkey 18#usize) (count left right : Usize)
    (hc : count.val ≤ 18) (hl : left.val ≤ count.val)
    (hr : right.val ≤ count.val + 1)
    (scanned : KeysScanned keys count left right)
    (h : processor.keys_repeat_loop keys count false left right = .ok false) :
    ∀ i j : Usize, i.val < j.val → j.val < count.val →
      ∀ a b, Array.index_usize keys i = .ok a →
        Array.index_usize keys j = .ok b → a ≠ b := by
  unfold processor.keys_repeat_loop at h
  rw [loop] at h
  conv at h => lhs; arg 1; dsimp only; unfold processor.keys_repeat_loop.body
  simp only [Bool.false_eq_true, ite_false] at h
  by_cases hleft : left < count
  · rw [if_pos hleft] at h
    by_cases hright : right < count
    · rw [if_pos hright] at h
      simp only [Aeneas.Std.bind_assoc] at h
      obtain ⟨a,ha,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
      rw [eqContract] at h
      simp only [bind_ok, lift] at h
      by_cases same : a = b
      · simp only [same, decide_true, bind_ok] at h
        change processor.keys_repeat_loop keys count true left
          (Usize.wrapping_add right 1#usize) = .ok false at h
        rw [repeat_true] at h
        have bad := Result.ok_injective h
        cases bad
      · simp only [same, decide_false, bind_ok] at h
        have hn : (Usize.wrapping_add right 1#usize).val = right.val + 1 := by
          rw [Usize.wrapping_add_val_eq]
          have hb : right.val + 1 < Usize.size := by scalar_tac
          simpa using Nat.mod_eq_of_lt hb
        apply scan_finish eqContract keys count left (Usize.wrapping_add right 1#usize)
          hc hl (by rw [hn]; change right.val < count.val at hright; omega) ?_ h
        intro i j hij hj passed x y hx hy
        rcases passed with old | ⟨he,passed⟩
        · exact scanned i j hij hj (Or.inl old) x y hx hy
        · by_cases old : j.val < right.val
          · exact scanned i j hij hj (Or.inr ⟨he,old⟩) x y hx hy
          · have hjr : j = right := by apply UScalar.eq_of_val_eq; rw [hn] at passed; omega
            subst i; subst j
            have ex := Result.ok_injective (hx.symm.trans ha)
            have ey := Result.ok_injective (hy.symm.trans hb)
            exact ex ▸ ey ▸ same
    · rw [if_neg hright] at h
      simp only [lift, bind_ok] at h
      have hn : (Usize.wrapping_add left 1#usize).val = left.val + 1 := by
        rw [Usize.wrapping_add_val_eq]
        have hb : left.val + 1 < Usize.size := by scalar_tac
        simpa using Nat.mod_eq_of_lt hb
      have hn2 : (Usize.wrapping_add (Usize.wrapping_add left 1#usize) 1#usize).val = left.val + 2 := by
        rw [Usize.wrapping_add_val_eq,hn]
        have hb : left.val + 1 + 1 < Usize.size := by scalar_tac
        simpa using Nat.mod_eq_of_lt hb
      apply scan_finish eqContract keys count (Usize.wrapping_add left 1#usize)
        (Usize.wrapping_add (Usize.wrapping_add left 1#usize) 1#usize)
        hc (by rw [hn]; scalar_tac) (by rw [hn2]; scalar_tac) ?_ h
      intro i j hij hj passed a b ha hb
      apply scanned i j hij hj ?_ a b ha hb
      rcases passed with passed | ⟨he,passed⟩
      · by_cases old : i.val < left.val
        · exact Or.inl old
        · right
          refine ⟨UScalar.eq_of_val_eq (by rw [hn] at passed; omega), ?_⟩
          change ¬ right.val < count.val at hright
          omega
      · have hei := congrArg UScalar.val he
        rw [hn] at hei
        rw [hn2] at passed
        omega
  · rw [if_neg hleft] at h
    intro i j hij hj a b ha hb
    exact scanned i j hij hj (Or.inl (by change ¬left.val < count.val at hleft; omega)) a b ha hb
termination_by (count.val - left.val, count.val - right.val)
decreasing_by
  all_goals simp_wf
  all_goals
    have hs : 32 < Usize.size := by scalar_tac
    have h1 : right.val + 1 < Usize.size := by omega
    have h2 : left.val + 1 < Usize.size := by omega
    have h3 : left.val + 1 + 1 < Usize.size := by omega
    simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
    change left.val < count.val at hleft
    first | (change right.val < count.val at hright; omega) | omega

/-- Successful duplicate scan checks every distinct in-range pair. -/
theorem keys_repeat_false
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keys : Array solana_pubkey.Pubkey 18#usize) (count : Usize)
    (hc : count.val ≤ 18)
    (h : processor.keys_repeat keys count = .ok false) :
    ∀ i j : Usize, i.val < j.val → j.val < count.val →
      ∀ a b, Array.index_usize keys i = .ok a →
        Array.index_usize keys j = .ok b → a ≠ b := by
  apply scan_finish eqContract keys count 0#usize 1#usize hc (by simp) (by simp) ?_ h
  intro i j hij hj passed
  rcases passed with passed | ⟨he,passed⟩
  · simp at passed
  · have hi := congrArg UScalar.val he
    change i.val = 0 at hi
    change j.val < 1 at passed
    omega

#print axioms keys_repeat_false
end AspisRefine.Pool
