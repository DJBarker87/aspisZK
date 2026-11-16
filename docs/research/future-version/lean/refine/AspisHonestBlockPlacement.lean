import AspisHonestPoseidonTrace

/-! Relocate complete symbolic Poseidon blocks by their row coordinates.
Sources contain data only. All transitions are filled by the forward constructor;
no semantic/check hypothesis is stored in the source. -/
set_option autoImplicit false
namespace AspisRefine.HonestBlockPlacement
open R0P
variable {K : Type} [Field K]
attribute [local irreducible] poseidonTransition poseidonPermutation

structure Source (K : Type) where
  seed : Trace K
  block : Fin 57

def seed (sources : Fin 57 → Source K) (base : Trace K) : Trace K := fun c b =>
  if h : c.val < 16 ∧ b.val/16 < 57 then
    (sources ⟨b.val/16,h.2⟩).seed c
      (poseidonBlockRow (sources ⟨b.val/16,h.2⟩).block ⟨b.val%16, Nat.mod_lt _ (by omega)⟩)
  else base c b

def trace (sources : Fin 57 → Source K) (base : Trace K) : Trace K :=
  HonestPoseidonTrace.fill (seed sources base)

theorem seed_read (sources : Fin 57 → Source K) (base : Trace K)
    (b : Fin 57) (r : Fin 16) (c : Fin 16) :
    seed sources base (c.castAdd 13) (poseidonBlockRow b r) =
      (sources b).seed (c.castAdd 13) (poseidonBlockRow (sources b).block r) := by
  have hd : (16*b.val+r.val)/16 = b.val := by omega
  have hm : (16*b.val+r.val)%16 = r.val := by omega
  simp only [seed, poseidonBlockRow, Fin.val_castAdd, hd, hm,
    dite_eq_left (show c.val < 16 ∧ b.val < 57 from ⟨c.isLt,b.isLt⟩)]

theorem state_read (sources : Fin 57 → Source K) (base : Trace K)
    (b : Fin 57) (r : Fin 16) :
    poseidonState (trace sources base) b r =
      poseidonState (HonestPoseidonTrace.fill (sources b).seed) (sources b).block r := by
  funext c
  have hd : (16*b.val+r.val)/16 = b.val := by omega
  have hm : (16*b.val+r.val)%16 = r.val := by omega
  have hd' : (16*(sources b).block.val+r.val)/16 = (sources b).block.val := by omega
  have hm' : (16*(sources b).block.val+r.val)%16 = r.val := by omega
  change HonestPoseidonTrace.fill (seed sources base) (c.castAdd 13) (poseidonBlockRow b r) =
    HonestPoseidonTrace.fill (sources b).seed (c.castAdd 13) (poseidonBlockRow (sources b).block r)
  by_cases h : 1 ≤ r.val ∧ r.val ≤ 11
  · simp only [HonestPoseidonTrace.fill, poseidonBlockRow, Fin.val_castAdd,
      dite_eq_left c.isLt, hd, hm, hd', hm',
      dite_eq_left (show b.val < 57 ∧ 1 ≤ r.val ∧ r.val ≤ 11 from ⟨b.isLt,h⟩),
      dite_eq_left (show (sources b).block.val < 57 ∧ 1 ≤ r.val ∧ r.val ≤ 11 from
        ⟨(sources b).block.isLt,h⟩)]
    change HonestPoseidonTrace.states
      (poseidonState (seed sources base) b 0) (poseidonState (seed sources base) b 12) r.val c = _
    have hi : poseidonState (seed sources base) b 0 =
        poseidonState (sources b).seed (sources b).block 0 := funext (seed_read sources base b 0)
    have ha : poseidonState (seed sources base) b 12 =
        poseidonState (sources b).seed (sources b).block 12 := funext (seed_read sources base b 12)
    rw [hi, ha]
    rfl
  · have hn : r.val = 0 ∨ 12 ≤ r.val := by omega
    rw [HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inr (by
      dsimp [poseidonBlockRow]; omega))),
      HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inr (by
        dsimp [poseidonBlockRow]; omega)))]
    exact seed_read sources base b r c

/-- Every relocated block satisfies all eleven scalar transition equations. -/
theorem poseidon_holds (pub : Public K) (sources : Fin 57 → Source K) (base : Trace K) :
    Holds poseidonScalarFamily pub (trace sources base) := by
  rw [poseidon_scalar_holds_iff]
  intro b r l
  have h := (poseidon_scalar_holds_iff pub (HonestPoseidonTrace.fill (sources b).seed)).mp
    (HonestPoseidonTrace.poseidon_holds pub (sources b).seed) (sources b).block r l
  have hn := congrFun (state_read sources base b ⟨r.val+1, by omega⟩) l
  exact hn.trans (h.trans (by rw [state_read, state_read]))

theorem preserves_late (sources : Fin 57 → Source K) (base : Trace K)
    (c : Fin 29) (b : Fin 1024) (h : 57 ≤ b.val/16) : trace sources base c b = base c b := by
  rw [trace, HonestPoseidonTrace.preserves _ _ _ (Or.inr (Or.inl h))]
  simp only [seed, dite_eq_right (show ¬ (c.val < 16 ∧ b.val/16 < 57) by omega)]

#print axioms seed_read
#print axioms state_read
#print axioms poseidon_holds
#print axioms preserves_late
end AspisRefine.HonestBlockPlacement
