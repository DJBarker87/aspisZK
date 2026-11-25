import AspisRRSalt149Observation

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

open AspisV8R19.OracleResampling

/-- An initially absent reserved-domain key is absent for every value vector. -/
theorem install_none_transfer {N : Nat} (derive : Fin N → Bytes)
    (distinct : Function.Injective derive) (v w : Fin N → State) (x : Bytes)
    (absent : Round102.install derive v emptyTable x = none) :
    Round102.install derive w emptyTable x = none := by
  apply Round102.install_outside
  intro j eq
  subst x
  rw [Round102.install_at derive distinct v emptyTable j] at absent
  cases absent

/-- Syntactically resolved reserved reads make the external reserved values
irrelevant. All remaining adaptive queries still use the same lazy oracle. -/
theorem resolved_law {O : Type} {N : Nat} (derive : Fin N → Bytes)
    (distinct : Function.Injective derive) (v w : Fin N → State)
    (p : Program Bytes State O) (score : View Bytes State O → ℚ) :
    lazyMean (Round179.cachedProgram (Round102.install derive v emptyTable) p)
      (Round102.install derive w emptyTable) (fun z => score z.2) =
    lazyMean p (Round102.install derive v emptyTable) score := by
  symm
  apply Round179.cached_program_law_at
  · intro _ _ hit; exact hit
  · intro x absent
    rw [absent, install_none_transfer derive distinct v w x absent]

/-- Output evaluation of a rekeyed program retains its original nested data.
Only the outer physical query keys are renamed. -/
theorem rekey_output {O : Type} (e : Bytes ≃ Bytes) (p : Program Bytes State O)
    (H : Bytes → State) :
    (eval H (rekey e p)).2 = (eval (H ∘ e) p).2 := by
  induction p with
  | done o => rfl
  | ask x next ih => simpa only [rekey, eval, Function.comp_apply] using ih (H (e x))

/-- A leaf swap fixes every reserved derivation key. -/
theorem installed_leaf_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v w : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (H : Bytes → State)
    (pay : Nat → Bytes) :
    RoundSalt147.installed D s w (H ∘ payloadSwap v m k f i r pay) =
      (RoundSalt147.installed D s w H) ∘ payloadSwap v m k f i r pay := by
  let e := payloadSwap v m k f i r pay
  have fixed (j : RoundSalt147.Coord n) : e (derivAddress (inventoryData D) s j) =
      derivAddress (inventoryData D) s j := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact Ne.symm (RoundSalt128.leaf_ne_derivAddress _ _ j _)
    · exact Ne.symm (RoundSalt128.leaf_ne_derivAddress _ _ j _)
  have table := installed_table_fixed e (derivAddress (inventoryData D) s) w fixed
  have inv : e.symm = e := rfl
  rw [inv] at table
  funext x
  have tableAt :=  congrFun table x
  simp only [RoundSalt147.installed, complete, Function.comp_apply]
  rw [← tableAt]
  rfl

#print axioms install_none_transfer
#print axioms resolved_law
#print axioms rekey_output
#print axioms installed_leaf_swap
end AspisRR.RoundSalt149
end
