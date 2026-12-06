import GuardWeights

namespace PVSim.SourceGuard

/-- The five base-four digits placed at tau=(3,4,2,0,1). -/
def rowPerm (j : Nat) : Nat :=
  64*(j%4) + 256*(j/4%4) + 16*(j/16%4) + j/64%4 + 4*(j/256%4)

theorem rowPerm_bound (j : Nat) : rowPerm j < 1024 := by
  unfold rowPerm
  omega

theorem radix4_divisions (n : Nat) :
    n/4/4 = n/16 ∧ n/16/4 = n/64 ∧ n/64/4 = n/256 ∧ n/256/4 = n/1024 := by
  simp [Nat.div_div_eq_div_mul]

/-- Digit extraction is symbolic in the five bounded digits. -/
theorem base4_coordinates (a b c d e : Nat)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (he : e < 4) :
    let x := a+4*b+16*c+64*d+256*e
    x%4 = a ∧ x/4%4 = b ∧ x/16%4 = c ∧ x/64%4 = d ∧ x/256%4 = e := by
  dsimp only
  have h4 : (a+4*b+16*c+64*d+256*e)/4 = b+4*c+16*d+64*e := by omega
  have h16 : (a+4*b+16*c+64*d+256*e)/16 = c+4*d+16*e := by omega
  have h64 : (a+4*b+16*c+64*d+256*e)/64 = d+4*e := by omega
  have h256 : (a+4*b+16*c+64*d+256*e)/256 = e := by omega
  rw [h4,h16,h64,h256]
  omega

theorem base4_reconstruct (j : Nat) (hj : j < 1024) :
    j%4+4*(j/4%4)+16*(j/16%4)+64*(j/64%4)+256*(j/256%4) = j := by
  have h := radix4_divisions j
  omega

theorem inverse_rowPerm (j : Nat) (hj : j < 1024) :
    PVSim.Guard.inverseRow (rowPerm j) = j := by
  have h := base4_coordinates (j/64%4) (j/256%4) (j/16%4) (j%4) (j/4%4)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hreorder : rowPerm j = j/64%4+4*(j/256%4)+16*(j/16%4)+64*(j%4)+256*(j/4%4) := by
    unfold rowPerm
    omega
  rw [hreorder]
  change _ = j
  unfold PVSim.Guard.inverseRow
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  exact base4_reconstruct j hj

theorem rowPerm_inverse (r : Nat) (hr : r < 1024) :
    rowPerm (PVSim.Guard.inverseRow r) = r := by
  have heq : PVSim.Guard.inverseRow r = rowPerm r := by
    unfold PVSim.Guard.inverseRow rowPerm
    omega
  have hout := inverse_rowPerm r hr
  have heqout : PVSim.Guard.inverseRow (rowPerm r) = rowPerm (rowPerm r) := by
    unfold PVSim.Guard.inverseRow rowPerm
    omega
  rw [heqout] at hout
  rw [heq]
  exact hout

theorem inverseRow_bound (r : Nat) : PVSim.Guard.inverseRow r < 1024 := by
  unfold PVSim.Guard.inverseRow
  omega

#print axioms base4_coordinates
#print axioms base4_reconstruct
#print axioms radix4_divisions
#print axioms rowPerm_bound
#print axioms inverse_rowPerm
#print axioms rowPerm_inverse
#print axioms inverseRow_bound
end PVSim.SourceGuard
