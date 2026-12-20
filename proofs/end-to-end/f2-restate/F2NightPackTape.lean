import F2NightPackTower
import F2NightRetryTape

/-! Each successful side executes the explicit retained pack. In a failed
pair the other side still runs, and its constructor charges survive. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31RetryOutputFiber

def towerRetryWide (xs : EightRetryInputs) :
    (Option WideExactOutput × Nat) × WidePackWork :=
  let out := scanLimbs 8 (wideRetryDraw xs)
  match out.value with
  | none => ((none, out.tests), WidePackWork.ofPacks 0)
  | some ys =>
    let packed := meteredTowerPack ys
    ((some packed.1, out.tests), packed.2)

attribute [local irreducible] scanLimbs outputToWideExact meteredTowerPack

theorem towerRetryWide_spec (xs : EightRetryInputs) :
    towerRetryWide xs = (((meteredWide xs).1, (meteredWide xs).2.wordTests),
      WidePackWork.ofPacks (meteredWide xs).2.widePacks) := by
  unfold towerRetryWide meteredWide
  cases h : (scanLimbs 8 (wideRetryDraw xs)).value with
  | none => simp only [h]
  | some ys => simp only [h, meteredTowerPack_spec]

def towerRetryPair (xs : WidePairInput) : (Option WidePairOutput × Nat) × WidePackWork :=
  let left := towerRetryWide xs.1
  let right := towerRetryWide xs.2
  let value := match left.1.1, right.1.1 with
    | some a, some b => some (a, b)
    | _, _ => none
  ((value, left.1.2 + right.1.2), left.2.add right.2)

attribute [local irreducible] towerRetryWide meteredWide

theorem towerRetryPair_spec (xs : WidePairInput) :
    towerRetryPair xs = (((meteredPair xs).1, (meteredPair xs).2.wordTests),
      WidePackWork.ofPacks (meteredPair xs).2.widePacks) := by
  simp only [towerRetryPair, meteredPair, towerRetryWide_spec, RetryWork.add,
    WidePackWork.ofPacks_add]
  cases (meteredWide xs.1).1 <;> cases (meteredWide xs.2).1 <;> rfl

def towerRetryDraw (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    (Option WidePairOutput × Nat) × WidePackWork :=
  if hi : i < n then towerRetryPair (xs ⟨i, hi⟩) else ((none, 0), WidePackWork.ofPacks 0)

attribute [local irreducible] towerRetryPair meteredPair

theorem towerRetryDraw_spec (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    towerRetryDraw n xs i = (((pairRetryDraw n xs i).1, (pairRetryDraw n xs i).2.wordTests),
      WidePackWork.ofPacks (pairRetryDraw n xs i).2.widePacks) := by
  by_cases hi : i < n
  · simp only [towerRetryDraw, pairRetryDraw, dite_eq_left hi, towerRetryPair_spec]
  · simp only [towerRetryDraw, pairRetryDraw, dite_eq_right hi, RetryWork.zero]

/-- Store one assembly counter in the tape loop. The other exact pack
charges are fixed multiples, as proved draw by draw. -/
def packRetryDraw (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    Option WidePairOutput × RetryWork :=
  let step := towerRetryDraw n xs i
  (step.1.1, ⟨step.1.2, step.2.wideAssemblies⟩)

attribute [local irreducible] pairRetryDraw towerRetryDraw

theorem packRetryDraw_eq (n : Nat) (xs : ActualWidePairInputTape n) (i : Nat) :
    packRetryDraw n xs i = pairRetryDraw n xs i := by
  simp only [packRetryDraw, towerRetryDraw_spec, WidePackWork.ofPacks]

def meteredTowerTape (n : Nat) (xs : ActualWidePairInputTape n) :
    (Option (ActualWidePairOutputTape n) × Nat) × Nat × WidePackWork :=
  let out := scanRetryTape (packRetryDraw n xs) n #[] RetryWork.zero
  ((out.1.1.map (assemblePairTape n), out.1.2), out.2.wordTests,
    WidePackWork.ofPacks out.2.widePacks)

attribute [local irreducible] scanRetryTape

theorem meteredTowerTape_spec (n : Nat) (xs : ActualWidePairInputTape n) :
    meteredTowerTape n xs = ((meteredRetryTape n xs).1, (meteredRetryTape n xs).2.wordTests,
      WidePackWork.ofPacks (meteredRetryTape n xs).2.widePacks) := by
  simp only [meteredTowerTape, meteredRetryTape, funext (packRetryDraw_eq n xs)]

def sumTowerDrawWork (draw : Nat → WidePackWork) : Nat → Nat → WidePackWork → WidePackWork
  | _, 0, w => w
  | start, k + 1, w => sumTowerDrawWork draw (start + 1) k (w.add (draw start))

private theorem sumTowerDrawWork_projection (draw : Nat → RetryWork)
    (start k : Nat) (w : RetryWork) :
    sumTowerDrawWork (fun i => WidePackWork.ofPacks (draw i).widePacks) start k
      (WidePackWork.ofPacks w.widePacks) =
    WidePackWork.ofPacks (sumPairWork draw start k w).widePacks := by
  induction k generalizing start w with
  | zero => rfl
  | succ k ih =>
    simp only [sumTowerDrawWork, sumPairWork]
    exact (congrArg
      (sumTowerDrawWork (fun i => WidePackWork.ofPacks (draw i).widePacks) (start + 1) k)
      (WidePackWork.ofPacks_add w.widePacks (draw start).widePacks).symm).trans (ih (start + 1) (w.add (draw start)))

attribute [local irreducible] meteredRetryTape meteredTowerTape meteredPairTape

theorem meteredTowerTape_value (n : Nat) (xs : ActualWidePairInputTape n) :
    (meteredTowerTape n xs).1 = meteredPairTape n xs := by
  rw [meteredTowerTape_spec, meteredRetryTape_value]

theorem meteredTowerTape_cost (n : Nat) (xs : ActualWidePairInputTape n) :
    (meteredTowerTape n xs).2.2 =
      sumTowerDrawWork (fun i => (towerRetryDraw n xs i).2) 0 (meteredPairTape n xs).2
        (WidePackWork.ofPacks 0) := by
  rw [meteredTowerTape_spec, meteredRetryTape_cost]
  simp only [towerRetryDraw_spec]
  exact (sumTowerDrawWork_projection (fun i => (pairRetryDraw n xs i).2) 0
    (meteredPairTape n xs).2 RetryWork.zero).symm

#print axioms towerRetryWide_spec
#print axioms towerRetryPair_spec
#print axioms towerRetryDraw_spec
#print axioms packRetryDraw_eq
#print axioms meteredTowerTape_spec
#print axioms meteredTowerTape_value
#print axioms meteredTowerTape_cost

end AspisE2E.F2Night
