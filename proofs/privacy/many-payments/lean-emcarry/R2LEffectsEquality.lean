import R2LEffectsTapeShape

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Prelude
set_option autoImplicit false

/-- Symbolic equal-length list comparison, with no unfolded concrete byte array. -/
theorem allM_zip_eq {A : Type} [DecidableEq A] (p : A × A → Result Bool)
    (hp : ∀ x y, p (x,y) = ok (decide (x=y)))
    (xs ys : List A) (size : xs.length = ys.length) :
    List.allM p (List.zip xs ys) = ok (decide (xs=ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at size
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      have hs : xs.length = ys.length := by simpa using size
      simp only [List.zip_cons_cons, List.allM, hp, bind_tc_eq, bind_ok]
      by_cases h : x = y
      · subst y
        simpa using ih ys hs
      · simp [h]
        rfl

theorem byte_eq_list (xs ys : List U8) (size : xs.length = ys.length) :
    List.allM (fun (p : U8 × U8) => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      ok (!b)) (List.zip xs ys) = ok (decide (xs=ys)) := by
  apply allM_zip_eq _ _ xs ys size
  intro x y
  simp [core.cmp.PartialEqU8, core.cmp.impls.PartialEqU8.ne, liftFun2, lift,
    bind_tc_eq, bind_ok]
  exact ⟨UScalar.eq_of_val_eq, fun h => congrArg UScalar.val h⟩

theorem byte_array_eq {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      ok (decide (a.val = b.val)) := by
  simp only [core.array.equality.PartialEqArray.eq, Array.length, Array.property, ↓reduceIte]
  exact byte_eq_list a.val b.val (a.property.trans b.property.symm)

theorem byte_array_ne {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b =
      ok (decide (a.val ≠ b.val)) := by
  simp [core.array.equality.PartialEqArray.ne, byte_array_eq, bind_tc_eq, bind_ok]

#print axioms allM_zip_eq
#print axioms byte_eq_list
#print axioms byte_array_eq
#print axioms byte_array_ne
end PTOP.R2L
end
