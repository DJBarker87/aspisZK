import R0P.Poseidon

/-! Forward filling of the eleven committed Poseidon successors. The initial
and absorption rows are input data and remain unchanged. No permutation or
round constant is normalized. This is a model trace constructor, not a proof
that the 57 block inputs obey the copy registry. -/
set_option autoImplicit false
namespace AspisRefine.HonestPoseidonTrace
open R0P
variable {K : Type} [Field K]
attribute [local irreducible] poseidonTransition poseidonPermutation poseidonLeadingPair

def states (initial absorption : Fin 16 → K) : Nat → Fin 16 → K
  | 0 => initial
  | n+1 => if h : n < 11 then poseidonTransition ⟨n,h⟩ (states initial absorption n) absorption
    else states initial absorption n

theorem states_step (initial absorption : Fin 16 → K) (r : Fin 11) :
    states initial absorption (r.val+1) =
      poseidonTransition r (states initial absorption r.val) absorption := by
  rw [states, dite_eq_left r.isLt]

def fill (A : Trace K) : Trace K := fun c b =>
  if hc : c.val < 16 then
    if hb : b.val / 16 < 57 ∧ 1 ≤ b.val % 16 ∧ b.val % 16 ≤ 11 then
      states
        (fun l => A (l.castAdd 13) (poseidonBlockRow ⟨b.val/16, hb.1⟩ 0))
        (fun l => A (l.castAdd 13) (poseidonBlockRow ⟨b.val/16, hb.1⟩ 12))
        (b.val%16) ⟨c.val,hc⟩
    else A c b
  else A c b

theorem preserves (A : Trace K) (c : Fin 29) (b : Fin 1024)
    (h : 16 ≤ c.val ∨ 57 ≤ b.val/16 ∨ b.val%16 = 0 ∨ 12 ≤ b.val%16) :
    fill A c b = A c b := by
  unfold fill
  split_ifs with hc hb
  · rcases h with h | h | h | h <;> omega
  all_goals rfl

theorem state_read (A : Trace K) (block : Fin 57) (r : Fin 12) :
    poseidonState (fill A) block (r.castLE (by omega)) =
      states (poseidonState A block 0) (poseidonState A block 12) r.val := by
  funext l
  by_cases hr : r.val = 0
  · have he : r = 0 := Fin.ext hr
    subst r
    change fill A (l.castAdd 13) (poseidonBlockRow block 0) = _
    rw [preserves A _ _ (Or.inr (Or.inr (Or.inl (by dsimp [poseidonBlockRow]; omega))))]
    rfl
  · have hb : (16*block.val+r.val)/16 = block.val := by omega
    have hm : (16*block.val+r.val)%16 = r.val := by omega
    simp only [poseidonState, fill, Fin.val_castAdd, dite_eq_left l.isLt,
      poseidonBlockRow, Fin.val_castLE, hb, hm,
      dite_eq_left (show block.val < 57 ∧ 1 ≤ r.val ∧ r.val ≤ 11 by omega)]
    rfl

theorem absorption_read (A : Trace K) (block : Fin 57) :
    poseidonState (fill A) block 12 = poseidonState A block 12 := by
  funext l
  apply preserves
  right; right; right
  dsimp [poseidonBlockRow]
  omega

theorem poseidon_holds (pub : Public K) (A : Trace K) :
    Holds poseidonScalarFamily pub (fill A) := by
  rw [poseidon_scalar_holds_iff]
  intro block r l
  have hnext := congrFun (state_read A block ⟨r.val+1, by omega⟩) l
  have hcurrent : poseidonState (fill A) block (r.castLE (by omega)) =
      states (poseidonState A block 0) (poseidonState A block 12) r.val :=
    state_read A block ⟨r.val, by omega⟩
  have hs := congrFun (states_step (poseidonState A block 0)
    (poseidonState A block 12) r) l
  exact hnext.trans (hs.trans (by rw [hcurrent, absorption_read]))

/-- The permutation endpoint follows from all intermediate transitions. -/
theorem output (pub : Public K) (A : Trace K) (block : Fin 57) :
    poseidonState (fill A) block 11 =
      poseidonPermutation (poseidonAbsorbedInput (fill A) block) := by
  exact poseidon_scalar_holds_output pub (fill A) (poseidon_holds pub A) block

#print axioms states_step
#print axioms preserves
#print axioms state_read
#print axioms absorption_read
#print axioms poseidon_holds
#print axioms output
end AspisRefine.HonestPoseidonTrace
