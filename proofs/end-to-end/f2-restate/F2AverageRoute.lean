import F2AverageDecision

/-! Adaptive schedule of counted salt slots. The step and continuation
are pure here. Any permutation work inside those functions is outside
the explicit query count and must be justified at instantiation. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical WitnessHardnessN1
open F2CountExt ExtractorCost IdealKeyRecovery
open F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation)
variable {S : Type}

structure Step (S : Type) where
  a : Tuple
  tape : Raw
  next : Exit × Raw → S

def scan (step : S → Option (Step S)) (k : Nat) : Nat → S → PermQ M31Exact (S × Option Tuple)
  | 0, s => .ret (s,none)
  | m+1,s =>
    match step s with
    | none => .ret (s,none)
    | some b =>
      (slot b.a k b.tape).bind fun y =>
        if y.1 = .triggered then .ret (s,some b.a)
        else scan step k m (b.next y)

theorem scan_count (F : PState → PState) (step : S → Option (Step S))
    (k m : Nat) (s : S) :
    (qs F (scan step k m s)).length ≤ 3*(m*k) := by
  induction m generalizing s with
  | zero => simp [scan,qs]
  | succ m ih =>
    rw [scan,Nat.succ_mul m k]
    cases step s with
    | none => simp [qs]
    | some b =>
      dsimp only
      rw [qs_bind,List.length_append]
      have h := (slot_cost F b.a k b.tape).1
      split
      · simp only [qs,List.length_nil]; omega
      · exact (Nat.add_le_add h (ih _)).trans (by omega)

def route (step : S → Option (Step S)) (k m : Nat) (s : S)
    (old : S → PermQ M31Exact Bool) {n : Nat} (x : Batch n) : PermQ M31Exact Bool :=
  (scan step k m s).bind fun y =>
    match y.2 with
    | none => old y.1
    | some a => (probe a.owner a.value a.asset n x).map fun out => decide (found x out)

theorem route_count (F : PState → PState) (step : S → Option (Step S))
    (k m : Nat) (s : S) (old : S → PermQ M31Exact Bool) (n : Nat) (x : Batch n)
    (q : Nat) (h : ∀ u, (qs F (old u)).length ≤ q) :
    (qs F (route step k m s old x)).length ≤ 3*(m*k) + max q (3*n) := by
  rw [route,qs_bind,List.length_append]
  apply Nat.add_le_add (scan_count _ _ _ _ _)
  cases (run F (scan step k m s)).2 with
  | none => exact (h _).trans (le_max_left _ _)
  | some a =>
    dsimp only
    rw [qs_map,probe_cost]
    exact le_max_right _ _

theorem route_run (step : S → Option (Step S)) (k m : Nat) (s : S)
    (old : S → PermQ M31Exact Bool) (n : Nat) (x : Batch n) :
    let y := run poseidonPermutation (scan step k m s)
    run poseidonPermutation (route step k m s old x) = true ↔
      if marked y then distinctCollision (tupleOf y).commit x
      else run poseidonPermutation (old y.1) = true := by
  rw [route,run_bind]
  cases run poseidonPermutation (scan step k m s) with
  | mk u tag =>
    cases tag with
    | none => simp [marked]
    | some a =>
      simp only [marked,Option.isSome_some,ite_true,run_map,decide_eq_true_eq,probe_run]
      rfl

#print axioms scan_count
#print axioms route_count
#print axioms route_run
end AspisE2E.F2Average
