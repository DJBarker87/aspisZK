import E2EHarvestStackBudget
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G3
open AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.PortH.Night.AttemptedCalls AspisE2E.PortH.G1.DepositOccurrences

/-- Relative depth in the complete physical call tree. Transaction-level
instructions start at zero. Sequence nodes do not introduce a call. -/
def levels (d : Nat) : Execution21 → List (Execution21 × Nat)
  | .atom _ _ => []
  | .seq a b => levels d a ++ levels d b
  | e@(.call _ _ _ _ _ _ body) => (e,d) :: levels (d+1) body

def allLevels (ts : List ObservedTransaction13) :=
  ts.flatMap fun t => t.1.instructions.flatMap (levels 0)

def physicalCalls (ts : List ObservedTransaction13) :=
  ts.flatMap fun t => t.1.instructions.flatMap inOrder

/-- Index before filtering, so a foreign caller and its other children
still occupy their original positions in the runtime observation. -/
def poolLevels (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :=
  (allLevels ts).zipIdx.filter (fun r => atProgram pool r.1.1)

private theorem erase (e : Execution21) (d : Nat) : (levels d e).map Prod.fst = inOrder e := by
  induction e generalizing d with
  | atom => rfl
  | seq a b ha hb => simp only [levels, inOrder, List.map_append, ha, hb]
  | call ix infos sg b a ok body ih => simp only [levels, inOrder, List.map_cons, ih]

theorem allLevels_calls (ts : List ObservedTransaction13) :
    (allLevels ts).map Prod.fst = physicalCalls ts := by
  simp only [allLevels, physicalCalls, List.map_flatMap, erase]

variable (pool : solana_pubkey.Pubkey)

private theorem selected (ts : List ObservedTransaction13) :
    (poolLevels pool ts).map Prod.fst = (allLevels ts).filter (atProgram pool ∘ Prod.fst) := by
  conv => rhs; rw [← List.zipIdx_map_fst 0 (allLevels ts), List.filter_map]
  rfl

theorem poolLevels_calls (ts : List ObservedTransaction13) :
    (poolLevels pool ts).map (fun r => r.1.1) = observedPoolAttempts pool ts := by
  have h := congrArg (List.map Prod.fst) (selected pool ts)
  rw [List.map_map, ← List.filter_map, allLevels_calls] at h
  simpa only [Function.comp_def, physicalCalls, observedPoolAttempts, List.filter_flatMap] using h

private theorem deeper (e : Execution21) (d : Nat) :
    ((levels (d+1) e).filter (atProgram pool ∘ Prod.fst)).map (fun r => decide (r.2 = 0)) =
      ((inOrder e).filter (atProgram pool)).map (fun _ => false) := by
  induction e generalizing d with
  | atom => rfl
  | seq a b ha hb => simp only [levels, inOrder, List.filter_append, List.map_append, ha, hb]
  | call ix infos sg b a ok body ih =>
    simp only [levels, inOrder, List.filter_cons, Function.comp_apply]
    split <;> simp only [List.map_cons, Nat.succ_ne_zero, decide_false, ih]

private theorem top (e : Execution21) :
    ((levels 0 e).filter (atProgram pool ∘ Prod.fst)).map (fun r => decide (r.2 = 0)) =
      topMarkers pool e := by
  induction e with
  | atom => rfl
  | seq a b ha hb => simp only [levels, topMarkers, List.filter_append, List.map_append, ha, hb]
  | call ix infos sg b a ok body ih =>
    simp only [levels, topMarkers, List.filter_cons, Function.comp_apply]
    split <;> simp only [List.map_cons, decide_true, deeper, List.singleton_append, List.nil_append]

theorem poolLevels_markers (ts : List ObservedTransaction13) :
    (poolLevels pool ts).map (fun r => decide (r.1.2 = 0)) = poolMarkers pool ts := by
  have h := congrArg (List.map (fun r : Execution21 × Nat => decide (r.2 = 0))) (selected pool ts)
  rw [List.map_map] at h
  simp only [allLevels, List.filter_flatMap, List.map_flatMap, top] at h
  exact h

#print axioms poolLevels_markers
#print axioms poolLevels_calls
#print axioms allLevels_calls
end AspisE2E.PortH.G3
