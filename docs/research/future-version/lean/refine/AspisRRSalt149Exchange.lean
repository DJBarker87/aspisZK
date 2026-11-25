import AspisRRSalt149Guards

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt149
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148
attribute [local instance] Classical.propDecidable

theorem update_back {I A : Type} [DecidableEq I] (v : I → A) (j : I) (r : A) :
    Function.update (Function.update v j r) j (v j) = v := by
  funext l
  by_cases h : l = j
  · subst l; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- The two candidate leaf addresses exchange roles, even with adaptive payloads. -/
theorem selected_leaves_exchange {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    selectedOldLeaf D (Function.update v (coordinate m k f i) r) m k f i
        (H ∘ leafSwap D v m k f i r H) = selectedNewLeaf D v m k f i r H ∧
    selectedNewLeaf D (Function.update v (coordinate m k f i) r) m k f i
        (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) =
      selectedOldLeaf D v m k f i H := by
  have payload := selected_payload_swap D v m k f i r H old fresh
  have back : Function.update (Function.update (saltsAt v m k f) i r)
      i (v (coordinate m k f i)) = saltsAt v m k f := update_back _ i r
  constructor
  · simp only [selectedOldLeaf, selectedNewLeaf, payload, salts_update_same]
  · simp only [selectedOldLeaf, selectedNewLeaf, payload, salts_update_same, back]

/-- Reversing the coordinate exchange uses the same involution on oracle keys. -/
theorem leaf_swap_reverse {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    leafSwap D (Function.update v (coordinate m k f i) r) m k f i
      (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) =
      leafSwap D v m k f i r H := by
  have leaves := selected_leaves_exchange D v m k f i r H old fresh
  change Equiv.swap (selectedOldLeaf D _ m k f i _).address
    (selectedNewLeaf D _ m k f i _ _).address =
      Equiv.swap (selectedOldLeaf D v m k f i H).address
        (selectedNewLeaf D v m k f i r H).address
  rw [leaves.1, leaves.2, Equiv.swap_comm]

/-- On a fixed adversary log, the exact three-input event is symmetric. -/
theorem reads_three_exchange {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (H : Bytes → State) (z : View Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    readsThree D s (Function.update v (coordinate m k f i) r) m k f i
      (v (coordinate m k f i)) (H ∘ leafSwap D v m k f i r H) z ↔
      readsThree D s v m k f i r H z := by
  have leaves := selected_leaves_exchange D v m k f i r H old fresh
  unfold readsThree
  rw [leaves.1, leaves.2]
  tauto

#print axioms update_back
#print axioms selected_leaves_exchange
#print axioms leaf_swap_reverse
#print axioms reads_three_exchange
end AspisRR.RoundSalt149
end
