import AspisRRSalt145End

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt145
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt17 AspisRR.RoundSalt143 AspisRR.RoundSalt144
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

private theorem reorder {S V R C : Type} [Fintype S] [Fintype V] [Fintype R]
    [Fintype C] (f : S → V → R → C → ℚ) :
    mean (fun s => mean (fun c => mean (fun v => mean (fun r => f s v r c)))) =
      mean (fun s => mean (fun v => mean (fun r => mean (fun c => f s v r c)))) := by
  apply mean_congr
  intro s
  rw [mean_comm]
  apply mean_congr
  intro v
  rw [mean_comm]

/-- No event is changed by pre-sampling the corrected ordered program, on
injective seeds. In the following bound noninjectivity is charged instead. -/
theorem ordered_end_presampling {Private : Type} {n : Nat} (D : OrderedData Private)
    (seeds : Fin (8*n) → NZ) (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (distinct : Function.Injective seeds) (score : Run → ℚ) :
    lazyMean (orderedEnd D seeds C dec) emptyTable score =
      mean (fun values => lazyMean (orderedEnd D seeds C dec)
        (Round102.install (derivAddress (inventoryData D) seeds) values emptyTable) score) := by
  exact Round102.presample_distinct _
    (RoundSalt131.derivation_inputs_distinct (inventoryData D) seeds distinct)
    _ emptyTable (fun _ => rfl) score

/-- Original lazy execution is dominated by its installed union event.
The seed-collision branch is charged with mass one, never conditioned away. -/
theorem original_le_installed_union {O : Type} {n : Nat} (D : R3Data)
    (p : (Fin (8*n) → NZ) → EntropyCoins n → Program Bytes State O)
    (i : Fin (Fintype.card (DerivIndex n)))
    (E : (Fin (8*n) → NZ) → EntropyCoins n → View Bytes State O → Prop) :
    mean (fun s => mean (fun c => lazyMean (p s c) emptyTable (fun z => ind (E s c z)))) ≤
      installedMean D p (fun s v r c z => ind (E s c z ∨ excluded s v i r c)) := by
  let aug := fun s c => mean (fun v => mean (fun r : State =>
    lazyMean (p s c) (Round102.install (derivAddress D s) v emptyTable)
      (fun z => ind (E s c z ∨ excluded s v i r c))))
  have step (s : Fin (8*n) → NZ) (c : EntropyCoins n) :
      lazyMean (p s c) emptyTable (fun z => ind (E s c z)) ≤ aug s c := by
    by_cases hs : Function.Injective s
    · rw [Round102.presample_distinct (derivAddress D s)
        (RoundSalt131.derivation_inputs_distinct D s hs) _ emptyTable (fun _ => rfl)]
      apply mean_mono
      intro v
      have one (r : State) :
          lazyMean (p s c) (Round102.install (derivAddress D s) v emptyTable)
            (fun z => ind (E s c z)) ≤
          lazyMean (p s c) (Round102.install (derivAddress D s) v emptyTable)
            (fun z => ind (E s c z ∨ excluded s v i r c)) := by
        apply OracleProgramLawExt.lazyMean_le_of_eval
        intro H
        by_cases he : E s c (eval H (p s c)) <;> simp [ind, he]
      exact (le_of_eq (mean_const _).symm).trans (mean_mono one)
    · have all (v : Fin (Fintype.card (DerivIndex n)) → State) (r : State)
          (z : View Bytes State O) : ind (E s c z ∨ excluded s v i r c) = 1 := by
        unfold ind
        apply ite_eq_left
        exact Or.inr (Or.inl (Or.inl (Or.inl hs)))
      have ha : aug s c = 1 := by
        dsimp only [aug]
        simp_rw [all, Round123.lazyMean_const, mean_const]
      rw [ha]
      apply Round102.lazyMean_bound
      intro H
      unfold ind
      split <;> norm_num
  have h := mean_mono (fun s => mean_mono (step s))
  exact h.trans_eq (reorder _)

/-- L1 complete accounting transport. Every original event is bounded by its
unnormalised collision/entropy-free part on the installed corrected execution,
plus the three displayed charges. No event-mass premise is used. -/
theorem original_good_bound {O : Type} {n : Nat} (D : R3Data)
    (p : (Fin (8*n) → NZ) → EntropyCoins n → Program Bytes State O)
    (i : Fin (Fintype.card (DerivIndex n)))
    (E : (Fin (8*n) → NZ) → EntropyCoins n → View Bytes State O → Prop) :
    mean (fun s => mean (fun c => lazyMean (p s c) emptyTable (fun z => ind (E s c z)))) ≤
      installedMean D p (fun s v r c z => ind (E s c z ∧ ¬ excluded s v i r c)) +
      2 * (((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1)) +
      2 * (((24*n*262144).choose 2 : ℚ) / (2:ℚ)^256) +
      (8*n : Nat) * (2/(2:ℚ)^256)^16 := by
  have point (s : Fin (8*n) → NZ) (v : Fin (Fintype.card (DerivIndex n)) → State)
      (r : State) (c : EntropyCoins n) :
      lazyMean (p s c) (Round102.install (derivAddress D s) v emptyTable)
        (fun z => ind (E s c z ∨ excluded s v i r c)) ≤
      lazyMean (p s c) (Round102.install (derivAddress D s) v emptyTable)
        (fun z => ind (E s c z ∧ ¬ excluded s v i r c)) +
      lazyMean (p s c) (Round102.install (derivAddress D s) v emptyTable)
        (fun _ => ind (excluded s v i r c)) := by
    rw [← lazyMean_add]
    apply OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    by_cases he : E s c (eval H (p s c)) <;>
      by_cases hb : excluded s v i r c <;> simp [ind, he, hb]
  have hu := mean_mono (fun s => mean_mono (fun v => mean_mono
    (fun r => mean_mono (point s v r))))
  simp only [FS.mean_add] at hu
  have h := (original_le_installed_union D p i E).trans hu
  have hb := installed_exclusion D p i
  change _ ≤ installedMean D p _ + installedMean D p _ at h
  linarith

/-- The requested accounting on the actual ordered END, with the adversary
and nodeC terminal verifier retained. E may be any complete-run event. -/
theorem ordered_end_terms {Private : Type} {n : Nat} (D : OrderedData Private)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (i : Fin (Fintype.card (DerivIndex n))) (E : Run → Prop) :
    mean (fun s : Fin (8*n) → NZ => lazyMean (orderedEnd D s C dec) emptyTable
      (fun z => ind (E z))) ≤
      installedMean (inventoryData D) (fun s _ => orderedEnd D s C dec)
        (fun s v r c z => ind (E z ∧ ¬ excluded s v i r c)) +
      2 * (((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1)) +
      2 * (((24*n*262144).choose 2 : ℚ) / (2:ℚ)^256) +
      (8*n : Nat) * (2/(2:ℚ)^256)^16 := by
  simpa only [mean_const] using original_good_bound (inventoryData D)
    (fun s _ => orderedEnd D s C dec) i (fun _ _ z => E z)

#print axioms ordered_end_presampling
#print axioms original_le_installed_union
#print axioms original_good_bound
#print axioms ordered_end_terms
end AspisRR.RoundSalt145
end
