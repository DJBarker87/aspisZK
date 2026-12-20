import PublicTapeSelected

/-! Replacing the unused row coordinates preserves a joint observable
when only the chosen projection matters at each call ordinal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler

def UsesOneRow {S X Row : Type} (Value : Row → Type)
    (project : (r : Row) → S → Value r) {n : Nat} (observe : (Fin n → S) → X) : Prop :=
  ∀ (rest : Fin n → S) (k : Fin n), ∃ row,
    ∀ a b, project row a = project row b →
      observe (replaceSeed rest k a) = observe (replaceSeed rest k b)

theorem expectation_of_usesOneRow {S X Row : Type} (Value : Row → Type)
    (project : (r : Row) → S → Value r) (L M : Law S)
    (hMarginal : ∀ row (test : Value row → ℚ),
      expectation L (fun a => test (project row a)) = expectation M (fun a => test (project row a))) :
    ∀ n (observe : (Fin n → S) → X), UsesOneRow Value project observe →
    ∀ test : X → ℚ,
      expectation (tapeLaw L n) (fun tape => test (observe tape)) =
      expectation (tapeLaw M n) (fun tape => test (observe tape)) := by
  classical
  intro n
  induction n with
  | zero => intro observe h test; simp only [tapeLaw, expectation_point]
  | succ n ih =>
    intro observe h test
    have hTail (a : S) : UsesOneRow Value project (fun tail : Fin n → S => observe (Fin.cons a tail)) := by
      intro rest k
      obtain ⟨row, hk⟩ := h (Fin.cons a rest) k.succ
      exact ⟨row, fun u v huv => by simpa only [replaceSeed_cons_succ] using hk u v huv⟩
    simp only [tapeLaw, expectation_bind, expectation_push]
    calc
      _ = expectation L (fun a => expectation (tapeLaw M n)
            (fun tail => test (observe (Fin.cons a tail)))) := by
        apply congrArg (expectation L)
        funext a
        exact ih _ (hTail a) test
      _ = _ := by
        let score := fun (tail : Fin n → S) (a : S) => test (observe (Fin.cons a tail))
        change expectation L (fun a => expectation (tapeLaw M n) (fun tail => score tail a)) =
          expectation M (fun a => expectation (tapeLaw M n) (fun tail => score tail a))
        rw [expectation_comm L (tapeLaw M n), expectation_comm M (tapeLaw M n)]
        apply congrArg (expectation (tapeLaw M n))
        funext tail
        have hSeed : Nonempty S := by
          have hWeights : L.weights ≠ [] := by
            intro hn
            simpa [hn] using L.normalized
          obtain ⟨z, _, _⟩ := List.exists_cons_of_ne_nil hWeights
          exact ⟨z.1⟩
        let starter := Classical.choice hSeed
        obtain ⟨row, hRow⟩ := h (Fin.cons starter tail) 0
        let onRow := fun v : Value row =>
          if hv : ∃ a, project row a = v then score tail hv.choose else 0
        have hScore (a : S) : score tail a = onRow (project row a) := by
          have hv : ∃ b, project row b = project row a := ⟨a, rfl⟩
          have he := hRow a hv.choose hv.choose_spec.symm
          simp only [replaceSeed_cons_zero] at he
          change score tail a = dite _ _ _
          rw [dif_pos hv]
          exact congrArg test he
        simp_rw [hScore]
        exact hMarginal row onRow

#print axioms expectation_of_usesOneRow
end AspisE2E.F2Morning
