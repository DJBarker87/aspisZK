import CompilerRowPoseidonStmtPerm29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-! A list-based presentation of the same pure model, so that a concrete evaluation shares the lanes of
each round (the function-valued `permModel29` would re-evaluate every earlier lane). -/

def lane29 (l : List Nat) (j : Nat) : Nat := l.getD j 0

def roundL29 (l : List Nat) (r : Nat) : List Nat :=
  (List.range 16).map (fun i => applyRound25 (lane29 l) r i)

def iterL29 (l : List Nat) (a : Nat) : Nat → List Nat
  | 0 => l
  | n + 1 => roundL29 (iterL29 l a n) (a + n)

def extL29 (l : List Nat) : List Nat := (List.range 16).map (extLin25 (lane29 l))

def permL29 (l : List Nat) : List Nat := iterL29 (iterL29 (iterL29 (extL29 l) 0 4) 4 14) 18 4

theorem lane_map29 (f : Nat → Nat) (j : Nat) (hj : j < 16) :
    lane29 ((List.range 16).map f) j = f j := by
  unfold lane29
  simp [List.getD_eq_getElem?_getD, hj]

theorem lane_round29 (l : List Nat) (r j : Nat) (hj : j < 16) :
    lane29 (roundL29 l r) j = applyRound25 (lane29 l) r j := by
  unfold roundL29
  exact lane_map29 _ j hj

theorem lane_iter29 (l : List Nat) (a n : Nat) :
    ∀ j, j < 16 → lane29 (iterL29 l a n) j = iterR29 (lane29 l) a n j := by
  induction n with
  | zero => intro j hj; rfl
  | succ n ih =>
    intro j hj
    unfold iterL29
    rw [lane_round29 _ _ _ hj, iterR_succ29 _ _ _ _ hj]
    exact applyRound_congr25 _ _ ih _ j hj

theorem lane_ext29 (l : List Nat) (j : Nat) (hj : j < 16) : lane29 (extL29 l) j = extLin25 (lane29 l) j := by
  unfold extL29
  exact lane_map29 _ j hj

theorem lane_perm29 (l : List Nat) (j : Nat) (hj : j < 16) : lane29 (permL29 l) j = permModel29 (lane29 l) j := by
  unfold permL29 permModel29
  rw [lane_iter29 _ _ _ j hj]
  apply iterR_congr29 _ _ _ 18 4 j hj
  intro k hk
  rw [lane_iter29 _ _ _ k hk]
  apply iterR_congr29 _ _ _ 4 14 k hk
  intro m hm
  rw [lane_iter29 _ _ _ m hm]
  apply iterR_congr29 _ _ _ 0 4 m hm
  intro n hn
  rw [lane_ext29 _ _ hn]

/-- The statement-side permutation on a list of 16 words (the lane values of the emitted array). -/
def valsOf29 {n : Usize} (a : Array U32 n) : List Nat := a.val.map (fun x => x.val)

theorem lane_valsOf29 {n : Usize} (a : Array U32 n) (j : Nat) (hj : j < n.val) :
    lane29 (valsOf29 a) j = (a[j]!).val := by
  unfold lane29 valsOf29
  have hl : a.val.length = n.val := a.property
  have h1 : j < a.val.length := by omega
  obtain ⟨x, hx⟩ : ∃ x, a.val[j]? = some x := ⟨_, List.getElem?_eq_getElem h1⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem!_Nat_eq, hx]

#print axioms lane_perm29
#print axioms lane_valsOf29
end I2
