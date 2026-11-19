import AspisRR181Background

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round181
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round174.stagedTable Round163Core.indexedValue
  Round163Core.indexedLog Round168.Fixed.saltAt Round174.pairLog

theorem salt_guards_leaves (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat) :
    Round174.saltGuards σ b n i = ((perfect n i).leaves).map (σ b) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [Round174.saltGuards,perfect,leaves,List.map_append,ih]

theorem leaf_position_touch (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i p : Nat) (mem : p ∈ (perfect n i).leaves) :
    Round176.treeTouch σ b H n i (Round163Core.indexedAddress σ b p) := by
  refine ⟨σ b p,Or.inl ?_,?_⟩
  · rw [salt_guards_leaves]
    exact List.mem_map.mpr ⟨p,mem,rfl⟩
  · rw [Round176.indexed_address_frame,Round176.leaf_touch_candidate,Round176.suffix_bytes]

/-- The staged table contains only guarded salt and leaf addresses. It adds
no safe public cell. This accounts for pre-sampling at the terminal cut. -/
theorem staged_safe_empty (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    ∀ input, ¬ fullDanger (Round168.decodeCoins coins) K labels input → t input = none := by
  intro t K input safe
  have derivation (j : Fin Round168.Fixed.N) : Round168.address coins j ≠ input := by
    intro eq
    apply safe
    apply Or.inr
    apply Or.inl
    rw [← eq]
    exact Round168.derivation_is_seed_guess (Round168.decodeCoins coins)
      (j.val / Round168.Fixed.L) (j.val % Round168.Fixed.L)
  have hidden (j : Fin Round174.B) : Round174.hiddenAddress salt j ≠ input := by
    intro eq
    let i := Round174.hiddenCoord j
    let a : Fin 2 := ⟨i.val / Round168.Fixed.L,by
      have := i.isLt
      dsimp [Round168.Fixed.N,Round168.Fixed.L] at *
      omega⟩
    have addr := Round174.actual_hidden_address coins salt labels good H j
    dsimp only at addr
    apply safe
    apply Or.inr
    apply Or.inr
    refine ⟨a,?_⟩
    rw [← eq,← addr]
    apply leaf_position_touch
    apply Round180.perfect_leaf_mem 18 0 (i.val % Round168.Fixed.L) (by omega)
    exact Nat.mod_lt _ (by decide)
  change Round102.install _ _ (Round102.install _ _ emptyTable) input = none
  rw [Round102.install_outside _ _ _ input hidden,
    Round102.install_outside _ _ _ input derivation]
  rfl

theorem cache_safe_congr (danger : Bytes → Prop) (entries : List (Bytes × State))
    (t u : Table Bytes State) (agree : ∀ input, ¬ danger input → t input = u input) :
    ∀ input, ¬ danger input →
      Round167.cacheWrites entries t input = Round167.cacheWrites entries u input := by
  induction entries generalizing t u with
  | nil => exact agree
  | cons e es ih =>
    apply ih
    intro input safe
    by_cases eq : input = e.1
    · simp only [put,if_pos eq]
    · simp only [put,if_neg eq,agree input safe]

/-- Public projection at the pre-sampled suffix boundary. The original
installed salt and label cells and every honest replay are retained on the
left; the right depends only on the public oracle and the two fixed roots. -/
theorem staged_terminal_background_agreement (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let seeds := Round168.decodeCoins coins
    ∀ input, ¬ fullDanger seeds K labels input →
      Round167.cacheWrites (Round174.pairLog (Round168.expand seeds) K) t input =
        publicBackground K (actualRoots seeds K) input := by
  intro t K seeds input safe
  calc
    _ = Round167.cacheWrites (Round174.pairLog (Round168.expand seeds) K) emptyTable input :=
      cache_safe_congr (fullDanger seeds K labels) _ t emptyTable
        (staged_safe_empty coins salt labels good H) input safe
    _ = _ := terminal_background_agreement seeds K labels input safe

#print axioms salt_guards_leaves
#print axioms leaf_position_touch
#print axioms staged_safe_empty
#print axioms cache_safe_congr
#print axioms staged_terminal_background_agreement
end AspisRR.Round181
end
