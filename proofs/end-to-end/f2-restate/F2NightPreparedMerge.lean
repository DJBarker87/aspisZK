import F2NightPreparedPasses

/-! Meter both charges in the same ordered merge traversal. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open scoped BigOperators

abbrev DualKeepMeter := Finset (Fin 29) → InitialTuple → Bool × Nat × Nat

def preparedMerge (test : DualKeepMeter) (decoded : Fin 29 → List (InitialMessage WideExact))
    (S : Finset (Fin 29)) (family : List InitialTuple) :
    List (Fin 29) → List InitialTuple × Nat × Nat
  | [] => (family, 0, 0)
  | lane :: rest =>
    let expanded := family.flatMap fun t => (decoded lane).map (Function.update t lane)
    let row := filterPrepared (test (insert lane S)) expanded
    let next := preparedMerge test decoded (insert lane S) row.1.dedup rest
    (next.1, row.2.1 + next.2.1, row.2.2 + next.2.2)

attribute [local irreducible] filterPrepared filterWithWork

theorem preparedMerge_projections (test : DualKeepMeter)
    (decoded : Fin 29 → List (InitialMessage WideExact)) (S : Finset (Fin 29))
    (family : List InitialTuple) (lanes : List (Fin 29)) :
    ((preparedMerge test decoded S family lanes).1, (preparedMerge test decoded S family lanes).2.1) =
      meterMerge (fun T t => ((test T t).1, (test T t).2.1)) decoded S family lanes ∧
    ((preparedMerge test decoded S family lanes).1, (preparedMerge test decoded S family lanes).2.2) =
      meterMerge (fun T t => ((test T t).1, (test T t).2.2)) decoded S family lanes := by
  induction lanes generalizing S family with
  | nil => exact ⟨rfl, rfl⟩
  | cons lane rest ih =>
    obtain ⟨hp, he⟩ := filterPrepared_projections (test (insert lane S))
      (family.flatMap fun t => (decoded lane).map (Function.update t lane))
    have hp' := congrArg (fun a : List InitialTuple × Nat => (a.1.dedup, a.2)) hp
    have he' := congrArg (fun a : List InitialTuple × Nat => (a.1.dedup, a.2)) he
    have hp1 := congrArg Prod.fst hp'
    have hp2 := congrArg Prod.snd hp'
    have he1 := congrArg Prod.fst he'
    have he2 := congrArg Prod.snd he'
    dsimp only at hp1 hp2 he1 he2
    constructor
    · simp only [preparedMerge, meterMerge, meterAdvance, ← hp1, ← hp2, ← (ih _ _).1]
    · simp only [preparedMerge, meterMerge, meterAdvance, ← he1, ← he2, ← (ih _ _).2]

#print axioms preparedMerge_projections

end AspisE2E.F2Night
