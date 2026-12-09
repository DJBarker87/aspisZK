import AspisHonestSpend

/-! W16 clean-replay helper (Finding F-W16-2):
`AspisHonestSpend` in the published `relayer` selection (`landing-20261201`) predates the
fee-branch `*F` additions (`Fee`, `Values`, `natCast_ne_zero`, `inputCommitmentF`, `changeF`,
`outputPairF`). Because the published `.olean` of `AspisHonestSpend` is used unmodified, these
fee-data definitions live in this non-published extension module under the same namespace
`AspisRefine.HonestSpend`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSpend
open R0P AspisR1 AspisPool.V7PairLeafOccupancy

/-- Fee and payout account of the honest public. -/
structure Fee where
  amount : Nat
  payout : Fin 32 → Fin 256
  lt : amount < 2 ^ 30
  canon : amount = 0 ↔ ∀ i, payout i = 0

/-- Honest withdrawal values: input, withdrawn amount, change (`pair_forest_trace.rs`
Conservation check, plus the input note's 30-bit value bound). -/
structure Values (f : Fee) where
  input : Nat
  output : Nat
  change : Nat
  input_lt : input < 2 ^ 30
  output_pos : 0 < output
  cons : input = output + change + f.amount

def Fee.zero : Fee := ⟨0, fun _ => 0, by norm_num, by simp⟩

/-- The fixed spend 2 = 1 + 1 of `witness`. -/
def Values.zero : Values Fee.zero := ⟨2, 1, 1, by norm_num, by norm_num, rfl⟩

theorem Values.output_lt {f : Fee} (v : Values f) : v.output < 2 ^ 30 := by
  have := v.cons; have := v.input_lt; omega

theorem Values.change_lt {f : Fee} (v : Values f) : v.change < 2 ^ 30 := by
  have := v.cons; have := v.input_lt; omega

theorem natCast_ne_zero (n : Nat) (h0 : 0 < n) (h : n < 2 ^ 30) : (n : M31) ≠ 0 := by
  intro hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_zero,
    Nat.mod_eq_of_lt (show n < AspisV8R15.ExactTowerBase.P by
      unfold AspisV8R15.ExactTowerBase.P; omega)] at hv
  omega

section fee
variable (d : Data) (f : Fee) (v : Values f)

def inputCommitmentF : R0P.Digest M31 :=
  noteCommitment (ownerKey d.sk) (v.input : M31) d.asset d.salt

def changeF : R0P.Digest M31 :=
  noteCommitment d.changeOwner (v.change : M31) d.asset d.changeSalt

def outputPairF : R0P.Digest M31 := nodeCompress (changeF d f v) (fun _ => 0)

end fee

#print axioms Values.output_lt
#print axioms Values.change_lt
#print axioms natCast_ne_zero

end AspisRefine.HonestSpend
end
