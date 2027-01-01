import poolswap.PoseidonEquiv
import funds11.Poseidon24Ref

/-!
# Link between the crate permutation and the pinned `funds11/Poseidon24Ref.lean`

`V2.PoolSwap.PoseidonEquiv` restates the reference permutation with text identical to the
pinned V2-PIN-9 `funds11/Poseidon24Ref.lean` (d709b592).  This file proves the two definitions
equal, layer by layer (one `rfl` on `permute24` exhausts the recursion budget because the
recursive round functions compile to different auxiliary constants), and so connects
`SolmathFields.Correct.permutation` to `V2.Funds11.Poseidon24Ref.permute24` and to
`V2.ZK.P15.blockState`.
-/

set_option autoImplicit false

namespace V2.PoolSwap.PoseidonEquivRef

open V2.Funds.BoundedCollision

theorem pep_extLinear24 : V2.PoolSwap.PoseidonEquiv.extLinear24 = V2.Funds11.Poseidon24Ref.extLinear24 := by
  unfold V2.PoolSwap.PoseidonEquiv.extLinear24 V2.Funds11.Poseidon24Ref.extLinear24; rfl

theorem pep_intLinear24 : V2.PoolSwap.PoseidonEquiv.intLinear24 = V2.Funds11.Poseidon24Ref.intLinear24 := by
  unfold V2.PoolSwap.PoseidonEquiv.intLinear24 V2.Funds11.Poseidon24Ref.intLinear24; rfl

theorem pep_extRc24 : V2.PoolSwap.PoseidonEquiv.extRc24 = V2.Funds11.Poseidon24Ref.extRc24 := by
  unfold V2.PoolSwap.PoseidonEquiv.extRc24 V2.Funds11.Poseidon24Ref.extRc24; rfl

theorem pep_intRc24 : V2.PoolSwap.PoseidonEquiv.intRc24 = V2.Funds11.Poseidon24Ref.intRc24 := by
  unfold V2.PoolSwap.PoseidonEquiv.intRc24 V2.Funds11.Poseidon24Ref.intRc24; rfl

theorem pep_fullRound24 : V2.PoolSwap.PoseidonEquiv.fullRound24 = V2.Funds11.Poseidon24Ref.fullRound24 := by
  unfold V2.PoolSwap.PoseidonEquiv.fullRound24 V2.Funds11.Poseidon24Ref.fullRound24; rw [pep_extLinear24]

theorem pep_internalRound24 : V2.PoolSwap.PoseidonEquiv.internalRound24 = V2.Funds11.Poseidon24Ref.internalRound24 := by
  unfold V2.PoolSwap.PoseidonEquiv.internalRound24 V2.Funds11.Poseidon24Ref.internalRound24; rw [pep_intLinear24]

theorem pep_applyFullRounds24 : ∀ (s n : Nat) (z : V2.Funds11.Poseidon24Ref.State24),
    V2.PoolSwap.PoseidonEquiv.applyFullRounds24 s n z = V2.Funds11.Poseidon24Ref.applyFullRounds24 s n z
  | s, 0, z => by rw [V2.PoolSwap.PoseidonEquiv.applyFullRounds24, V2.Funds11.Poseidon24Ref.applyFullRounds24]
  | s, n + 1, z => by
    rw [V2.PoolSwap.PoseidonEquiv.applyFullRounds24, V2.Funds11.Poseidon24Ref.applyFullRounds24, pep_fullRound24,
      pep_extRc24]
    exact pep_applyFullRounds24 (s + 1) n _

theorem pep_applyInternalRounds24 : ∀ (s n : Nat) (z : V2.Funds11.Poseidon24Ref.State24),
    V2.PoolSwap.PoseidonEquiv.applyInternalRounds24 s n z = V2.Funds11.Poseidon24Ref.applyInternalRounds24 s n z
  | s, 0, z => by rw [V2.PoolSwap.PoseidonEquiv.applyInternalRounds24, V2.Funds11.Poseidon24Ref.applyInternalRounds24]
  | s, n + 1, z => by
    rw [V2.PoolSwap.PoseidonEquiv.applyInternalRounds24, V2.Funds11.Poseidon24Ref.applyInternalRounds24,
      pep_internalRound24, pep_intRc24]
    exact pep_applyInternalRounds24 (s + 1) n _

theorem permute24_link : V2.PoolSwap.PoseidonEquiv.permute24 = V2.Funds11.Poseidon24Ref.permute24 := by
  funext z
  unfold V2.PoolSwap.PoseidonEquiv.permute24 V2.Funds11.Poseidon24Ref.permute24
  simp only [pep_extLinear24, pep_applyFullRounds24, pep_applyInternalRounds24]


theorem permute24_defeq :
    V2.PoolSwap.PoseidonEquiv.permute24 = V2.Funds11.Poseidon24Ref.permute24 :=
  permute24_link

theorem solmath_permutation_eq_funds11_permute24 (z : ℕ → M24) (i : Fin 24) :
    SolmathFields.Correct.permutation z i.val =
      V2.Funds11.Poseidon24Ref.permute24 (fun j : Fin 24 => z j.val) i := by
  rw [← permute24_defeq]
  exact V2.PoolSwap.PoseidonEquiv.solmath_permutation_eq_permute24 z i

theorem solmath_permutation_eq_blockState (init abs : V2.ZK.P15.StateM) (i : Fin 24) :
    SolmathFields.Correct.permutation
      (fun k => if k < 14 then init k + abs k else init k) i.val =
      V2.ZK.P15.blockState init abs 11 i.val := by
  rw [solmath_permutation_eq_funds11_permute24]
  exact (congrFun (V2.Funds11.Poseidon24Ref.blockState_eq_permute24 init abs) i).symm

#print axioms permute24_defeq
#print axioms solmath_permutation_eq_funds11_permute24
#print axioms solmath_permutation_eq_blockState

end V2.PoolSwap.PoseidonEquivRef
