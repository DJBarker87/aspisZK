import SatCloseFactsA

/-! Poseidon-row checker core for route C. A block certificate lists the 13 row
states of a block, the two intermediate states of the leading pair and the mid
state of every round pair, as 16-element lists. Each list equation is one round
of the I2 Nat model applied to a literal list (no nested round evaluation), and
`block_of_cert` composes them, through the existing congruence lemmas, into the
exact conjunct of I2.PoseidonRows25 for that block at the auxiliary bank. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Aeneas Aeneas.Std ProverAspis
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

/-- A literal 16-word state as a function. -/
def lst (L : List Nat) : Nat → Nat := fun j => L.getD j 0

abbrev EI0 : Nat → Nat := I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!)
abbrev EI1 : Nat → Nat := I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)

/-- The PoseidonRows25 conjunct of one block at the auxiliary bank. -/
def BlockRows (n : Nat) : Prop :=
  (∀ k, k < 16 → (I2.bankWord9 bankCompilation k (16 * n + 1)).val =
    I2.leadPair25 (fun j => (I2.bankWord9 bankCompilation j (16 * n)).val)
      (fun j => (I2.bankWord9 bankCompilation j (16 * n + 12)).val)
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!))
      (I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) k) ∧
  ∀ t, 1 ≤ t → t < 11 → ∀ k, k < 16 →
    (I2.bankWord9 bankCompilation k (16 * n + (t + 1))).val =
      I2.rpair25 (fun j => (I2.bankWord9 bankCompilation j (16 * n + t)).val) t k

theorem block_of_cert (n : Nat) (hn : n < 57) (R : List (List Nat)) (A B : List Nat) (M : List (List Nat))
    (hrow : ∀ t, t < 13 → ∀ j, j < 16 → cell j (16 * n + t) = (R.getD t []).getD j 0)
    (hA : ∀ j, j < 16 → A.getD j 0 = I2.extLin25 (I2.absIn25 (lst (R.getD 0 [])) (lst (R.getD 12 []))) j)
    (hB : ∀ j, j < 16 → B.getD j 0 = I2.fullRound25 (lst A) EI0 j)
    (hL : ∀ k, k < 16 → (R.getD 1 []).getD k 0 = I2.fullRound25 (lst B) EI1 k)
    (hM : ∀ t, t < 11 → 1 ≤ t → ∀ j, j < 16 →
      (M.getD t []).getD j 0 = I2.applyRound25 (lst (R.getD t [])) (2 * t) j)
    (hN : ∀ t, t < 11 → 1 ≤ t → ∀ k, k < 16 →
      (R.getD (t + 1) []).getD k 0 = I2.applyRound25 (lst (M.getD t [])) (2 * t + 1) k) :
    BlockRows n := by
  have rd : ∀ t, t < 13 → ∀ j, j < 16 →
      (I2.bankWord9 bankCompilation j (16 * n + t)).val = lst (R.getD t []) j := by
    intro t ht j hj
    rw [val_bank j _ hj (by omega), hrow t ht j hj]
    rfl
  constructor
  · intro k hk
    rw [I2.leadPair_congr25 _ (lst (R.getD 0 [])) _ (lst (R.getD 12 [])) _ _
      (fun j hj => by simpa using rd 0 (by decide) j hj) (fun j hj => rd 12 (by decide) j hj) k hk]
    unfold I2.leadPair25
    have hA' : ∀ j, j < 16 → I2.extLin25 (I2.absIn25 (lst (R.getD 0 [])) (lst (R.getD 12 []))) j = lst A j :=
      fun j hj => (hA j hj).symm
    have hB' : ∀ j, j < 16 →
        I2.fullRound25 (I2.extLin25 (I2.absIn25 (lst (R.getD 0 [])) (lst (R.getD 12 [])))) EI0 j = lst B j := by
      intro j hj
      rw [I2.fullRound_congr25 _ (lst A) _ hA' j hj]
      exact (hB j hj).symm
    rw [I2.fullRound_congr25 _ (lst B) _ hB' k hk, ← hL k hk, rd 1 (by decide) k hk]
    rfl
  · intro t h1 h11 k hk
    rw [I2.rpair_congr25 _ (lst (R.getD t [])) (fun j hj => rd t (by omega) j hj) t k hk]
    unfold I2.rpair25
    rw [I2.applyRound_congr25 _ (lst (M.getD t [])) (fun j hj => (hM t h11 h1 j hj).symm) _ k hk,
      ← hN t h11 h1 k hk, rd (t + 1) (by omega) k hk]
    rfl

#print axioms block_of_cert
end PTOP.Satisfier.Close
end
