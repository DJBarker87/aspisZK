import F2NightMaskRetry
import F2NightPackWitness

/-! Run the fixed-width decoder at each visited limb of the paired tape. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31RetryOutputFiber

def maskWide (xs : EightRetryInputs) : (Option WideExactOutput × Nat) × WidePackWork :=
  let out := scanLimbs 8 (fun i => scanWord32 (xs i))
  match out.value with
  | none => ((none, out.tests), WidePackWork.ofPacks 0)
  | some ys =>
    let packed := meteredTowerPack ys
    ((some packed.1, out.tests), packed.2)

attribute [local irreducible] scanLimbs meteredTowerPack scanWord32 meteredRetry

theorem maskWide_eq (xs : EightRetryInputs) : maskWide xs = towerRetryWide xs := by
  unfold maskWide towerRetryWide
  rw [show (fun i => scanWord32 (xs i)) = wideRetryDraw xs from
    funext (fun i => scanWord32_eq (xs i))]
  cases (scanLimbs 8 (wideRetryDraw xs)).value <;> rfl

def maskPairDraw (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    Option WidePairOutput × RetryWork :=
  if hi : i < n then
    let pair := xs ⟨i, hi⟩
    let left := maskWide pair.1
    let right := maskWide pair.2
    let value := match left.1.1, right.1.1 with
      | some a, some b => some (a, b)
      | _, _ => none
    (value, ⟨left.1.2 + right.1.2, (left.2.add right.2).wideAssemblies⟩)
  else (none, RetryWork.zero)

attribute [local irreducible] maskWide towerRetryWide

theorem maskPairDraw_eq (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    maskPairDraw n xs i = packRetryDraw n xs i := by
  by_cases hi : i < n
  · simp only [maskPairDraw, packRetryDraw, towerRetryDraw, dite_eq_left hi, maskWide_eq,
      towerRetryPair]
    cases (towerRetryWide (xs ⟨i, hi⟩).1).1.1 <;>
      cases (towerRetryWide (xs ⟨i, hi⟩).2).1.1 <;> rfl
  · simp only [maskPairDraw, packRetryDraw, towerRetryDraw, dite_eq_right hi, RetryWork.zero,
      WidePackWork.ofPacks]

def maskTape (n : Nat) (xs : ActualWidePairInputTape n) :
    (Option (ActualWidePairOutputTape n) × Nat) × MaskWork × WidePackWork :=
  let out := scanRetryTape (maskPairDraw n xs) n #[] RetryWork.zero
  ((out.1.1.map (assemblePairTape n), out.1.2), MaskWork.ofTests out.2.wordTests,
    WidePackWork.ofPacks out.2.widePacks)

attribute [local irreducible] scanRetryTape meteredPairTape

theorem maskTape_eq (n : Nat) (xs : ActualWidePairInputTape n) :
    maskTape n xs = ((meteredTowerTape n xs).1, MaskWork.ofTests (meteredTowerTape n xs).2.1,
      (meteredTowerTape n xs).2.2) := by
  simp only [maskTape, meteredTowerTape, funext (maskPairDraw_eq n xs)]

attribute [local irreducible] maskTape meteredTowerTape meteredRetryTape

theorem maskTape_cost (n : Nat) (xs : ActualWidePairInputTape n) :
    (maskTape n xs).2.1 = MaskWork.ofTests
      (sumPairWork (fun i => (pairRetryDraw n xs i).2) 0 (meteredPairTape n xs).2
        RetryWork.zero).wordTests := by
  rw [maskTape_eq, meteredTowerTape_spec, meteredRetryTape_cost]

theorem maskTape_first_refusal (n : Nat) :
    ∃ xs : ActualWidePairInputTape (n + 1),
      maskTape (n + 1) xs = ((none, 1), ⟨24, 24⟩, ⟨8, 8, 4, 2, 1⟩) := by
  obtain ⟨xs, hx⟩ := towerTape_first_refusal_one_pack n
  refine ⟨xs, ?_⟩
  rw [maskTape_eq, hx]
  rfl

#print axioms maskWide_eq
#print axioms maskPairDraw_eq
#print axioms maskTape_eq
#print axioms maskTape_cost
#print axioms maskTape_first_refusal

end AspisE2E.F2Night
