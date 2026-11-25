import AspisRRSalt144Relabel
import AspisRRSalt144Resample
import AspisRRSalt128Derivation

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt144
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt17
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The installed oracle law is preserved by a permutation of non-reserved keys. -/
theorem lazy_installed_rekey {I A O : Type} [DecidableEq I]
    [Fintype A] [Nonempty A] {N : Nat} (derive : Fin N → I)
    (values : Fin N → A) (e : I ≃ I) (p : Program I A O)
    (score : View I A O → ℚ) (fixed : ∀ i, e (derive i) = derive i) :
    lazyMean (rekey e p) (Round102.install derive values emptyTable)
      (fun v => score (rekeyView e.symm v)) =
      lazyMean p (Round102.install derive values emptyTable) score := by
  have h := lazy_rekey_back e p (Round102.install derive values emptyTable) score
  rw [installed_table_fixed e derive values fixed] at h
  exact h

/-- Y2's complete-view law on the campaign's installed coordinate carrier.
The two leaf addresses may depend on the whole old vector and the replacement.
No restriction is imposed on the adaptive program or its complete-view score. -/
theorem installed_two_world_law {O : Type} {n : Nat} (D : R3Data)
    (seeds : Fin (8*n) → NZ) (i : Fin (Fintype.card (DerivIndex n)))
    (a b : (Fin (Fintype.card (DerivIndex n)) → State) → State → Leaf)
    (p : (Fin (Fintype.card (DerivIndex n)) → State) → State → Program Bytes State O)
    (score : (Fin (Fintype.card (DerivIndex n)) → State) → State → View Bytes State O → ℚ) :
    mean (fun values => mean (fun r : State =>
      let fresh := Function.update values i r
      let e := Equiv.swap (a values r).address (b values r).address
      lazyMean (rekey e (p fresh (values i)))
        (Round102.install (derivAddress D seeds) fresh emptyTable)
        (fun v => score fresh (values i) (rekeyView e.symm v)))) =
    mean (fun values => mean (fun r : State =>
      lazyMean (p values r) (Round102.install (derivAddress D seeds) values emptyTable)
        (score values r))) := by
  calc
    _ = mean (fun values => mean (fun r : State =>
        lazyMean (p (Function.update values i r) (values i))
          (Round102.install (derivAddress D seeds) (Function.update values i r) emptyTable)
          (score (Function.update values i r) (values i)))) := by
      apply mean_congr
      intro values
      apply mean_congr
      intro r
      apply lazy_installed_rekey
      intro j
      apply Equiv.swap_apply_of_ne_of_ne
      · exact Ne.symm (RoundSalt128.leaf_ne_derivAddress D seeds j (a values r))
      · exact Ne.symm (RoundSalt128.leaf_ne_derivAddress D seeds j (b values r))
    _ = _ := exchange_law i (fun values r =>
      lazyMean (p values r) (Round102.install (derivAddress D seeds) values emptyTable)
        (score values r))

#print axioms lazy_installed_rekey
#print axioms installed_two_world_law
end AspisRR.RoundSalt144
end
