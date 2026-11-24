import AspisRRSalt20Average

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt20
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt6 AspisRR.RoundSalt9
open AspisRR.RoundSalt11 AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt16
open AspisRR.RoundSalt17 AspisRR.RoundSalt18
attribute [local instance] Classical.propDecidable

def valueEquiv (n : Nat) : (Fin n → Fin 24 → Om1) ≃
    (Fin (Fintype.card (DerivIndex n)) → State) where
  toFun := indexedValues
  invFun v := fun m j i => v (Fintype.equivFin (DerivIndex n) (m,j,i))
  left_inv w := by funext m j i; simp [indexedValues]
  right_inv v := by funext i; simp [indexedValues]

theorem whole_oracle_average {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (hτ : D.tag ≠ 16) (Qv : Fin n → Nat)
    (budget : ∀ (m : Fin n) (K : Bytes → State) (t : Fin (8 * n) → NZ),
      (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K C m.val).1.length ≤ Qv m) :
    mean (fun t : Fin (8 * n) → NZ =>
      lazyMean (Round104.materialize (genR3 D (tapeOf t) C dec)) emptyTable
        (fun r => observedCharge D C t r.2)) ≤
      ((8 * n).choose 2 : ℚ) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, (8 * (Qv m : ℚ)) / ((2 : ℚ) ^ 256 - 1) +
        ∑ m : Fin n, nhCall (Qv m + 6291457) := by
  let P := fun t : Fin (8 * n) → NZ => Round104.materialize (genR3 D (tapeOf t) C dec)
  let U := fun (t : Fin (8 * n) → NZ) (w : Fin n → Fin 24 → Om1) =>
    Round102.install (derivAddress D t) (indexedValues w) emptyTable
  have step : ∀ t : Fin (8 * n) → NZ,
      lazyMean (P t) emptyTable (fun r => observedCharge D C t r.2) =
      mean (fun w : Fin n → Fin 24 → Om1 =>
        lazyMean (P t) (U t w) (fun r => observedCharge D C t r.2)) := by
    intro t
    by_cases ht : Function.Injective t
    · have law := Round102.presample_distinct (derivAddress D t)
        ((inj_derivAll D t ht).comp (Fintype.equivFin (DerivIndex n)).symm.injective)
        (P t) emptyTable (fun _ => rfl) (fun r => observedCharge D C t r.2)
      rw [law, ← mean_equiv (valueEquiv n)]
      rfl
    · simp only [observedCharge, charge, if_neg ht, lazyMean_const, mean_const]
  rw [mean_congr step, ← mean_prod]
  apply lazyMean_family_bound
  intro H
  rw [mean_prod (fun t w => observedCharge D C t (eval (complete (U t w) H) (P t)).2)]
  have eq : ∀ t w,
      observedCharge D C t (eval (complete (U t w) H) (P t)).2 =
      charge D C t (complete (U t w) H) := by
    intro t w
    rw [show (eval (complete (U t w) H) (P t)).2 =
      run (complete (U t w) H) (genR3 D (tapeOf t) C dec) from congrArg Prod.snd (Round104.materialize_eval _ _)]
    exact observedCharge_run D C dec t _
  simp_rw [eq]
  simpa only [U, installed_charge_eq] using combined_touch_nodehit D C H hτ Qv budget

#print axioms whole_oracle_average
end AspisRR.RoundSalt20
end
