import F2NightWordMask

/-! Each visited retry word performs one mask and one comparison. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31AcceptFiber M31RetryOutputFiber

structure MaskWork where
  masks : Nat
  comparisons : Nat

def MaskWork.ofTests (tests : Nat) : MaskWork := ⟨tests, tests⟩

def scanWord32 (xs : Fin 16 → Word) : Option Value × Nat :=
  scanRetry decodeWord32 16 xs

theorem scanWord32_eq (xs : Fin 16 → Word) : scanWord32 xs = meteredRetry xs := by
  unfold scanWord32 meteredRetry
  rw [funext decodeWord32_eq]

theorem scanWord32_prefix (xs : Fin 16 → Word) :
    let out := scanWord32 xs
    let work := MaskWork.ofTests out.2
    match out.1 with
    | none =>
        work = ⟨16, 16⟩ ∧ ∀ i, decodeWord32 (xs i) = none
    | some a =>
        ∃ j : Fin 16, work = ⟨j.val + 1, j.val + 1⟩ ∧
          decodeWord32 (xs j) = some a ∧
          ∀ i : Fin 16, i.val < j.val → decodeWord32 (xs i) = none := by
  dsimp only
  simp only [scanWord32_eq, decodeWord32_eq]
  have h := meteredRetry_prefix xs
  cases he : (meteredRetry xs).1 with
  | none =>
    rw [he] at h
    exact ⟨congrArg MaskWork.ofTests h.1, h.2⟩
  | some a =>
    rw [he] at h
    obtain ⟨j, hj, ha, hp⟩ := h
    exact ⟨j, congrArg MaskWork.ofTests hj, ha, hp⟩

#print axioms scanWord32_eq
#print axioms scanWord32_prefix

end AspisE2E.F2Night
