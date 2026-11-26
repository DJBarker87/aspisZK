import AspisRRSalt152Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt152
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145
open AspisRR.RoundSalt146 AspisRR.RoundSalt147 AspisRR.RoundSalt148
open AspisRR.RoundSalt149 AspisRR.RoundSalt150 AspisRR.RoundSalt151
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean observationProgram endObservation

def terminalGoodMass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) : ℚ :=
  installedMean (inventoryData D) (fun s _ => endObservation D s m k post dec)
    (fun s v r c z => ind (terminalPreimage shown m k f i z.2 ∧
      ¬ excluded s v (coordinate m k f i) r c))

private theorem good_local_domination {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (v : Values n) (r : State)
    (c : EntropyCoins n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    lazyMean (endObservation D s m k post dec) (reserved D s v)
      (fun z => ind (terminalPreimage shown m k f i z.2 ∧
        ¬ excluded s v (coordinate m k f i) r c)) ≤
    lazyMean (observationProgram D s m k post) (reserved D s v) (fun z =>
      if Function.Injective s then
        if saltPairGood v (coordinate m k f i) r then
          if openingData shown m k f i z.2 ∧
              candidateHit parsedCandidates (v (coordinate m k f i)) z.2.2.2 then 1 else 0
        else 0 else 0) := by
  conv_lhs => rw [Round179.cached_program_law]
  conv_rhs => rw [Round179.cached_program_law]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round179.cached_program_eval,Round179.cached_program_eval]
  change ind (terminalPreimage shown m k f i
      (eval (RoundSalt147.installed D s v H) (endObservation D s m k post dec)).2 ∧
      ¬ excluded s v (coordinate m k f i) r c) ≤
    (if Function.Injective s then
      if saltPairGood v (coordinate m k f i) r then
        if openingData shown m k f i
            (eval (RoundSalt147.installed D s v H) (observationProgram D s m k post)).2 ∧
            candidateHit parsedCandidates (v (coordinate m k f i))
              (eval (RoundSalt147.installed D s v H) (observationProgram D s m k post)).2.2.2
          then 1 else 0
      else 0 else 0)
  by_cases win : terminalPreimage shown m k f i
      (eval (RoundSalt147.installed D s v H) (endObservation D s m k post dec)).2 ∧
      ¬ excluded s v (coordinate m k f i) r c
  · have hs : Function.Injective s := by
      by_contra hn
      exact win.2 (Or.inl (Or.inl (Or.inl hn)))
    have hp : saltPairGood v (coordinate m k f i) r := by
      constructor
      · by_contra hn; exact win.2 (Or.inl (Or.inl (Or.inr hn)))
      · by_contra hn; exact win.2 (Or.inl (Or.inr (Or.inr hn)))
    have hit := parsed_target_included shown m k f i _
      (terminal_preimage_included D shown s m k f i _ post dec win.1)
    unfold candidateEvent at hit
    rw [observed_salt_at D s hs] at hit
    simp only [ind,ite_eq_left win,ite_eq_left hs,ite_eq_left hp,ite_eq_left hit]
    exact (le_refl (1 : ℚ))
  · simp only [ind,ite_eq_right win]
    split <;> (try split) <;> (try split) <;> norm_num

/-- The good submass is transported to round 151 without conditioning the
oracle law on any good event. Every collision and entropy indicator is kept. -/
theorem terminal_good_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    terminalGoodMass D shown m k f i post dec ≤
      66/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256 := by
  have h := mean_mono (fun s => mean_mono (fun v => mean_mono
    (fun r => mean_mono (fun c => good_local_domination D shown s v r c m k f i post dec))))
  have dominated : terminalGoodMass D shown m k f i post dec ≤
      goodCandidateMass D shown m k f i post parsedCandidates := by
    simpa only [terminalGoodMass,installedMean,goodCandidateMass,reserved,mean_const] using h
  exact dominated.trans (good_candidate_bound D shown factors m k f i post parsedCandidates base Z budget)

#print axioms terminal_good_bound
end AspisRR.RoundSalt152
end
