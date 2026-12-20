import JoinedRows
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def preparedSize (s : Stops) := 156 + width27 s + width34 s

def absorptionIndex (s : Stops) (test : Test) (i : ℕ) : ℕ :=
  let a := 82 + width27 s
  match test with
  | .copy => if i = 0 then 0 else 1 + 3*(i-1)
  | .theta => 13
  | .equality => 16 + 3*i
  | .mu => 46
  | .eta => 49
  | .masked => 52 + 3*i
  | .ood => 82
  | .affineBatch => a
  | .kappa => a + 60
  | .fold₀ => a + 63
  | .fold₁ => a + 67
  | .queries => a + 71
  | .residual => a + 71 + width34 s
  | .finalBatch => preparedSize s
  | .finalRounds => preparedSize s + 3 + 3*i

theorem early_index (s : Stops) (r : ℕ) (hr : r < 27) :
    absorptionIndex s (stageOf r).1 (stageOf r).2 = 1 + 3*r := by
  by_cases low : r ≤ 3
  · simp [stageOf,low,absorptionIndex]
  by_cases mid : 5 ≤ r ∧ r ≤ 14
  · simp [stageOf,low,mid,absorptionIndex]; omega
  by_cases high : 17 ≤ r ∧ r ≤ 26
  · simp [stageOf,low,mid,high,absorptionIndex]; omega
  rcases (show r = 4 ∨ r = 15 ∨ r = 16 by omega) with rfl|rfl|rfl <;> rfl

def Positions {n} (s : Stops) (j : Script n) :=
  (j .copy 0).pos.val = 0 ∧
  (∀ r < 27, (j (stageOf r).1 (stageOf r).2).pos.val = 1 + 3*r) ∧
  RowSlots j 82 (windows s) ∧ (j .finalBatch 0).pos.val = preparedSize s ∧
  ∀ i < 6, (j .finalRounds i).pos.val = preparedSize s + 3 + 3*i

theorem make_positions (s : Stops) (n : ℕ) (size : preparedSize s + 21 ≤ n)
    (fields : Test → ℕ → Digest × Digest × List (Fin n)) :
    ∃ j : Script n, Positions s j ∧ ∀ t i,
      ((j t i).prev,(j t i).root,(j t i).path) = fields t i := by
  let j : Script n := fun t i =>
    ⟨⟨min (absorptionIndex s t i) (n-1),by omega⟩,(fields t i).1,(fields t i).2.1,(fields t i).2.2⟩
  refine ⟨j,⟨min_eq_left (Nat.zero_le _),?_,?_,?_,?_⟩,fun t i => rfl⟩
  · intro r hr
    change min (absorptionIndex s (stageOf r).1 (stageOf r).2) (n-1) = _
    rw [early_index s r hr]
    unfold preparedSize at size
    omega
  · simp only [windows,RowSlots,j,absorptionIndex,show stageOf 27 = (.ood,0) by rfl,
      show stageOf 30 = (.affineBatch,0) by rfl,
      show stageOf 31 = (.kappa,0) by rfl,
      show stageOf 32 = (.fold₀,0) by rfl,
      show stageOf 33 = (.fold₁,0) by rfl,
      show stageOf 34 = (.queries,0) by rfl,
      show stageOf 35 = (.residual,0) by rfl]
    unfold preparedSize at size
    repeat' first | constructor | omega
  · exact min_eq_left (by change preparedSize s ≤ n-1; omega)
  · intro i hi
    exact min_eq_left (by change preparedSize s + 3 + 3*i ≤ n-1; omega)

#print axioms early_index
#print axioms make_positions
end
end V2.Refine
