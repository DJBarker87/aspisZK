import F2NightRetryWord

/-! Fixed-width refinement of the low-31-bit test on raw retry words. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open M31AcceptFiber M31RetryOutputFiber

def maskWord32 (w : Word) : UInt32 :=
  UInt32.ofNat w.val &&& 0x7fffffff

theorem maskWord32_toNat (w : Word) : (maskWord32 w).toNat = mask31 w := by
  have hw : (UInt32.ofNat w.val).toNat = w.val := by
    change w.val % (2 ^ 32) = w.val
    exact Nat.mod_eq_of_lt w.isLt
  rw [maskWord32, UInt32.toNat_and, hw]
  rfl

theorem maskWord32_le (w : Word) : (maskWord32 w).toNat ≤ P31 := by
  rw [maskWord32_toNat, mask31_eq_mod]
  exact Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))

theorem maskWord32_reject (w : Word) :
    maskWord32 w = 0x7fffffff ↔ ¬ mask31 w < P31 := by
  rw [← UInt32.toNat_inj, maskWord32_toNat]
  change mask31 w = P31 ↔ ¬ mask31 w < P31
  have h := maskWord32_le w
  rw [maskWord32_toNat] at h
  omega

/-- One masked candidate and one equality test. The strict-less-than
form in the source takes the same branch by the bound on the mask. -/
def decodeWord32 (w : Word) : Option Value :=
  let candidate := maskWord32 w
  if h : candidate = 0x7fffffff then none
  else some ⟨candidate.toNat, by
    change (maskWord32 w).toNat < P31
    rw [maskWord32_toNat]
    exact Classical.byContradiction fun hn => h ((maskWord32_reject w).2 hn)⟩

theorem decodeWord32_eq (w : Word) : decodeWord32 w = decode31 w := by
  unfold decodeWord32 decode31
  dsimp only
  by_cases h : mask31 w < P31
  · have hn : maskWord32 w ≠ 0x7fffffff := fun he => (maskWord32_reject w).1 he h
    rw [dite_eq_right hn, dite_eq_left h]
    exact congrArg some (Fin.ext (maskWord32_toNat w))
  · rw [dite_eq_left ((maskWord32_reject w).2 h), dite_eq_right h]

theorem decodeWord32_uint (x : UInt32) :
    (decodeWord32 x.toFin).map Fin.val =
      let candidate := x &&& 0x7fffffff
      if candidate < (0x7fffffff : UInt32) then some candidate.toNat else none := by
  have hx : maskWord32 x.toFin = x &&& 0x7fffffff := by
    unfold maskWord32
    rw [show UInt32.ofNat x.toFin.val = x from by
      apply UInt32.toNat_inj.mp
      change x.toFin.val % (2 ^ 32) = x.toFin.val
      exact Nat.mod_eq_of_lt x.toFin.isLt]
  have hlt : x &&& 0x7fffffff < (0x7fffffff : UInt32) ↔ mask31 x.toFin < P31 := by
    change (x &&& 0x7fffffff).toNat < P31 ↔ _
    rw [← hx, maskWord32_toNat]
  rw [decodeWord32_eq]
  dsimp only
  by_cases h : mask31 x.toFin < P31
  · rw [ite_eq_left (hlt.mpr h), decode31, dite_eq_left h]
    exact congrArg some (by rw [← hx, maskWord32_toNat])
  · rw [ite_eq_right (fun he => h (hlt.mp he)), decode31, dite_eq_right h]
    rfl

#print axioms maskWord32_toNat
#print axioms maskWord32_le
#print axioms maskWord32_reject
#print axioms decodeWord32_eq
#print axioms decodeWord32_uint

end AspisE2E.F2Night
