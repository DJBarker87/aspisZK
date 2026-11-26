import AspisRRSalt143Swap

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt143
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46

/-- Materialised salts replace only the salt field of a stage's templates. -/
def saltLeaves (height : Nat) (base : Nat → Leaf) (salts : Fin (2^height) → State)
    (j : Nat) : Leaf :=
  if h : j < 2^height then { base j with salt := salts ⟨j,h⟩ } else base j

/-- Off both salt-collision events, every unchanged leaf avoids both renamed
addresses. This derives the round-137 correspondence rather than assuming it. -/
theorem salt_leaf_pairing (height : Nat) (base : Nat → Leaf)
    (salts : Fin (2^height) → State) (selected : Fin (2^height)) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement)) :
    let old := saltLeaves height base salts
    let fresh := saltLeaves height base (Function.update salts selected replacement)
    ∀ j < 2^height, (fresh j).address =
      Equiv.swap (old selected.val).address (fresh selected.val).address (old j).address := by
  dsimp only
  intro j hj
  let u : Fin (2^height) := ⟨j,hj⟩
  by_cases hu : u = selected
  · have hv : j = selected.val := congrArg Fin.val hu
    subst j
    simp
  · have he : saltLeaves height base (Function.update salts selected replacement) j =
        saltLeaves height base salts j := by
      simp only [saltLeaves, dite_eq_left hj]
      rw [Function.update_of_ne hu]
    have ha : (saltLeaves height base salts j).address ≠
        (saltLeaves height base salts selected.val).address := by
      intro eq
      have hs := Round124.address_salt _ _ eq
      simp only [saltLeaves, dite_eq_left hj, dite_eq_left selected.isLt] at hs
      exact hu (oldDistinct hs)
    have hb : (saltLeaves height base salts j).address ≠
        (saltLeaves height base (Function.update salts selected replacement) selected.val).address := by
      intro eq
      have hs := Round124.address_salt _ _ eq
      simp only [saltLeaves, dite_eq_left hj, dite_eq_left selected.isLt, Function.update_self] at hs
      apply hu
      apply newDistinct
      simpa only [Function.update_of_ne hu, Function.update_self] using hs
    rw [he]
    simp [Equiv.swap_apply_def, ha, hb]

/-- The paired materialised stage has the same root and its full read history
is the address-renamed history. Salt collision exclusions are explicit branches
to charge, not assumptions on adversarial queries or submissions. -/
theorem materialized_stage_swap (height : Nat) (base : Nat → Leaf)
    (salts : Fin (2^height) → State) (selected : Fin (2^height)) (replacement : State)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement))
    (H : Bytes → State) :
    let old := saltLeaves height base salts
    let fresh := saltLeaves height base (Function.update salts selected replacement)
    let swap := Equiv.swap (old selected.val).address (fresh selected.val).address
    eval (H ∘ swap) (program nodeC (fun j => (fresh j).address) height 0) =
      ((eval H (program nodeC (fun j => (old j).address) height 0)).1.map
        (fun av => (swap av.1,av.2)),
       (eval H (program nodeC (fun j => (old j).address) height 0)).2) := by
  dsimp only
  apply RoundSalt137.tree_read_swap_bounded
  · exact RoundSalt128.leaf_nodes_unaffected H _ _ _
  · simpa only [zero_add, one_mul] using
      salt_leaf_pairing height base salts selected replacement oldDistinct newDistinct

#print axioms salt_leaf_pairing
#print axioms materialized_stage_swap
end AspisRR.RoundSalt143
end
