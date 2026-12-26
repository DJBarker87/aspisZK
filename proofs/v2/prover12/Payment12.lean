import Reflect12
namespace V2.Prover12
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK3.P15
open V2.Prover7.Withdrawal (statement)
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def slot (r i : ℕ) := Slots.paymentD1Base statement r
  (scalarAt r) (scalarAt (r+1)) (scalarAt (r ^^^ 12)) i

-- Only the stated selectors can contribute in each of the four ranges.
def support (i r : ℕ) : Prop :=
  if i < 24 then r = 1017 ∨ r % 16 = 0
  else if i < 48 then r / 16 < 57 ∧ r % 16 = 12 ∨ 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1
  else if i < 84 then r = 1008 ∨ r = 1010 ∨ r = 1012 ∨ r = 1014
  else if i < 94 then r % 16 = 11 ∨ 34 ≤ r / 16 ∧ r / 16 < 54 ∧ (r % 16 = 0 ∨ r % 16 = 12)
  else r = 44 ∨ r = 508 ∨ r = 460 ∨ r = 1010

def candidates (i : ℕ) :=
  if i < 24 then 1017 :: (List.range 64).map (16*·)
  else if i < 48 then (List.range 57).map (fun j => 16*j+12) ++
    (List.range 24).map (fun j => 913+4*j)
  else if i < 84 then [1008,1010,1012,1014]
  else if i < 94 then (List.range 64).map (fun j => 16*j+11) ++
    (List.range 20).map (fun j => 544+16*j) ++ (List.range 20).map (fun j => 556+16*j)
  else [44,508,460,1010]

theorem covers {r i : ℕ} (hr : r < 1024) (h : support i r) : r ∈ candidates i := by
  unfold support at h
  unfold candidates
  split_ifs at h ⊢ <;> simp only [List.mem_cons,List.mem_map,List.mem_range,
    List.mem_append,List.not_mem_nil,or_false]
  · rcases h with eq|hl
    · exact .inl eq
    exact .inr ⟨r/16,by omega,by omega⟩
  · rcases h with hl|hl
    · exact .inl ⟨r/16,by omega,by omega⟩
    exact .inr ⟨(r-913)/4,by omega,by omega⟩
  · exact h
  · rcases h with hl|⟨ha,hb,hl|hl⟩
    · exact .inl (.inl ⟨r/16,by omega,by omega⟩)
    · exact .inl (.inr ⟨r/16-34,by omega,by omega⟩)
    · exact .inr ⟨r/16-34,by omega,by omega⟩
  · exact h

attribute [local irreducible] statement scalarAt

theorem outside {i r : ℕ} (h : ¬ support i r) : slot r i = 0 := by
  unfold slot Slots.paymentD1Base
  unfold support at h
  split_ifs at h ⊢ <;> try omega
  all_goals first
    | rfl
    | (unfold Slots.digestsBase; dsimp only; split_ifs <;> first | rfl | omega)
    | (unfold Slots.scalarBase; split_ifs <;> first | rfl | omega)

def checkLane (k : ℕ) := (List.range 4).all fun j =>
  (candidates (4*k+j)).all fun r => decide (slot r (4*k+j) = 0)

theorem lane (k : ℕ) (ok : checkLane k = true) (r : ℕ) (hr : r < 1024) :
    pack (Pin3.payment statement r (cell baseTrace r) (cell baseTrace (r+1))
      (cell baseTrace (r ^^^ 12))) k = 0 := by
  simp only [checkLane,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  unfold pack
  apply Finset.sum_eq_zero
  intro j _
  have eq : slot r (4*k+j.val) = 0 := by
    by_cases h : support (4*k+j.val) r
    · exact ok j.val j.isLt r (covers hr h)
    exact outside h
  unfold slot at eq
  rw [Pin3.payment,at_cell,at_cell,at_cell,← Slots.embedding,eq,map_zero,mul_zero]

#print axioms lane
end
end V2.Prover12
