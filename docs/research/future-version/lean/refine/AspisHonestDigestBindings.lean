import AspisHonestDigestPlacement

/-! All enabled public-digest calls for the chosen withdrawal, including
reduced frozen-empty targets. This is a model digest-family theorem on the
placed trace, with no digest or copy premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestDigestBindings
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem index_zero (d : HonestSpend.Data) : (HonestSpend.statement d).nextPairIndex = 0 := rfl

theorem carry_zero : digestCarry 0 = 0 := by
  unfold digestCarry
  rw [digestTrailingOnes, ite_eq_left (show 0 &&& 1 = 0 from rfl)]

theorem bit_zero (d : HonestSpend.Data) (level : Fin 20) :
    digestBitZero (HonestSpend.statement d) level := by
  simp only [digestBitZero, index_zero, Nat.zero_shiftRight, Nat.zero_and]

/-- The node capacity half has the exact inverse tweak of the right digest. -/
theorem initial_untweak (right : Digest K) (i : Fin 8) :
    HonestNodeTrace.initial right ⟨8+i.val, by omega⟩ +
      (if i.val = 7 then (1051521018 : K) else 0) = right i := by
  by_cases hi : i.val = 7
  · have he : i = 7 := Fin.ext hi
    subst i
    change right 7 - (1051521018 : K) + (1051521018 : K) = right 7
    exact sub_add_cancel _ _
  · simp only [HonestNodeTrace.initial, Fin.val_mk,
      dite_eq_right (show ¬ (8+i.val < 8) by omega),
      ite_eq_right (show 8+i.val ≠ 15 by omega), ite_eq_right hi, add_zero]
    congr 1
    apply Fin.ext
    change 8+i.val-8 = i.val
    omega

/-- The zero append-bit branch is proved against the actual reduced target. -/
theorem frontier_target (d : HonestSpend.Data) (level : Fin 20) (i : Fin 8) :
    trace d ⟨8+i.val, by omega⟩ (g2Row ⟨34+level.val, by omega⟩ 0) =
      emptyRootRightTarget level i := by
  have hs := congrFun (append_read d ⟨34+level.val, by omega⟩ (by change 33 ≤ 34+level.val ∧ 34+level.val < 54; omega) 0)
    ⟨8+i.val, by omega⟩
  have hi := congrFun (HonestNodeTrace.initial_read (HonestSpend.statement d)
    (HonestLinkedTrace.trace d) (HonestAppendTrace.left d) HonestAppendTrace.right
    ⟨34+level.val, by omega⟩ (by
      change (4 ≤ 34+level.val ∧ 34+level.val < 25) ∨ (33 ≤ 34+level.val ∧ 34+level.val < 57); omega))
    ⟨8+i.val, by omega⟩
  have hr : HonestAppendTrace.right ⟨34+level.val, by omega⟩ =
      AppendNode.frozenEmpty level.castSucc := by
    simp only [HonestAppendTrace.right,
      dite_eq_left (show 34 ≤ 34+level.val ∧ 34+level.val < 54 by omega)]
    congr 1
    apply Fin.ext
    change 34+level.val-34 = level.val
    omega
  have he := hs.trans hi
  rw [hr] at he
  have hu := initial_untweak (AppendNode.frozenEmpty (K := K) level.castSucc) i
  have ht := AppendNode.empty_target_untweak (K := K) 2147483647 rfl level i
  apply add_right_cancel (b := if i.val = 7 then (1051521018 : K) else 0)
  exact ((congrArg (fun x => x + (if i.val = 7 then (1051521018 : K) else 0)) he).trans hu).trans ht.symm

/-- The complete production public-digest family, not only its anchor slice. -/
theorem digest_holds (d : HonestSpend.Data) :
    Holds digestFamily (HonestSpend.statement d) (trace d) := by
  rw [digest_holds_iff]
  obtain ⟨ha, hn, hc, hr, hf⟩ := output_bindings d
  refine ⟨ha, hn, ?_, hc, ?_, hr, ?_⟩
  · intro recipient he
    change none = some recipient at he
    cases he
  · intro level
    exact ⟨fun _ i => frontier_target d level i, fun h => False.elim (h (bit_zero d level))⟩
  · intro h i
    simp only [index_zero, carry_zero]
    exact hf i

#print axioms index_zero
#print axioms carry_zero
#print axioms bit_zero
#print axioms initial_untweak
#print axioms frontier_target
#print axioms digest_holds
end AspisRefine.HonestDigestBindings
