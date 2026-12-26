import P7.Air

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete

def probePoint : Fin 10 → F := fun i =>
  if i.val = 8 then 1 else if i.val = 9 then 2 else 0

def readState (a : Opening) (b : Fin 4) : State :=
  fun k => a b (baseCol ⟨k%27,by omega⟩)

/-- All extension points, including every possible semantic challenge. -/
theorem poseidonAt (s : Statement) (z : Challenges F) (x : Fin 10 → F) (a : Opening)
    (j : Fin 33) (hj : j.val < 7) :
    atPoint s z x a j = evaluatePoseidon24Quad (localSelector x) (block x)
      (readState a 0) (readState a 1) (readState a 2) j.val := by
  unfold atPoint
  rw [if_pos hj]
  rfl

theorem highZero {x : Fin 10 → F} (hx : ∀ i : Fin 6, x ⟨i.val, by omega⟩ = 0) :
    block x = 1 := by
  unfold block
  rw [sum_eq_single (0 : Fin 57)]
  · apply prod_eq_one
    intro i _
    simp [hx]
  · intro r _ ne
    have ex : ∃ k : Fin 6, r.val.testBit (5-k.val) = true := by
      by_contra! h
      apply ne
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b < 6
      · simpa [show 5-(5-b) = b by omega] using h ⟨5-b,by omega⟩
      · simpa using Nat.testBit_lt_two_pow (lt_of_lt_of_le
          (show r.val < 2^6 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ b)))
    obtain ⟨k,hk⟩ := ex
    exact prod_eq_zero (mem_univ k) (by rw [if_pos hk,hx])
  · simp

theorem firstResidual (c : State) :
    (fourRounds c 0).2 0 = (c 0)^5 := by
  change 0 - internalRound (c 0) 0 0 0 = _
  have h : (∑ j : Fin 24, if j.val = 0 then (c 0)^5 else (0:F)) = (c 0)^5 := by
    simp [Fin.val_eq_zero_iff]
  simp only [internalRound,Pi.zero_apply,h,if_true,zero_add]
  ring

theorem f5_air_atPoint_poseidon_agreement (s : Statement) (z : Challenges F) :
    let c : State := fun i => -intRC i + 2 * intRC (4+i)
    let u : M := (-((partialConstants[0]?.getD 0 : ℕ) : M) +
      2 * ((partialConstants[4]?.getD 0 : ℕ) : M)) ^ 5
    atPoint s z probePoint 0 6 = pack (fourRounds c 0).2 0 ∧
      (fourRounds c 0).2 0 = algebraMap M F u ∧ u.val = 1330905099 := by
  intro c u
  have h : block probePoint = 1 := highZero (by
    intro i
    simp [probePoint,show i.val ≠ 8 by omega,show i.val ≠ 9 by omega])
  have lo : localSelector probePoint 2 = -1 ∧ localSelector probePoint 3 = 2 ∧
      localSelector probePoint 4 = 0 ∧ localSelector probePoint 5 = 0 := by
    simp only [localSelector,Fin.prod_univ_succ,Fin.val_succ,Fin.val_zero]
    norm_num [probePoint,Nat.testBit,Nat.shiftRight_eq_div_pow]
  obtain ⟨h2,h3,h4,h5⟩ := lo
  have rc : quadRC (localSelector probePoint) = c := by
    funext i
    simp [quadRC,h2,h3,h4,h5,c]
  refine ⟨?_,?_,by decide⟩
  · rw [poseidonAt _ _ _ _ _ (by decide)]
    simp only [evaluatePoseidon24Quad,if_neg (by decide : ¬ (6 : Fin 33).val < 6),
      rc,h,h2,h3,h4,h5,add_zero,one_mul,show (-1:F)+2 = 1 by ring]
    rfl
  · rw [firstResidual]
    simp only [c,u,intRC,map_pow,map_add,map_mul,map_neg,map_ofNat,map_natCast]

#print axioms poseidonAt
#print axioms highZero
#print axioms firstResidual
#print axioms f5_air_atPoint_poseidon_agreement
end V2.Sound.IOP.Payment
