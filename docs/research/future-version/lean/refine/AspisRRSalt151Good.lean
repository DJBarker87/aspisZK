import AspisRRSalt151Fresh

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt151
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

open AspisRR.RoundSalt150

/-- Good one-coordinate salt-candidate submass on the same observation and
reserved table as rounds 149-150. It keeps both salt-injectivity indicators. -/
def goodCandidateMass {Private : Type} {n W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes) : ℚ :=
  mean (fun s : Fin (8*n) → NZ => mean (fun v : Values n => mean (fun r : State =>
    lazyMean (observationProgram D s m k post) (reserved D s v) (fun z =>
      if Function.Injective s then
        if saltPairGood v (coordinate m k f i) r then
          if openingData shown m k f i z.2 ∧
              candidateHit candidates (v (coordinate m k f i)) z.2.2.2 then 1 else 0
        else 0
      else 0))))

/-- Quantitative good submass for a bounded salt-candidate list selected by
an arbitrary post-publication adversary. W is the candidate count; Z counts
only that adversary program's issued reads, including repeats. -/
theorem good_candidate_bound {Private : Type} {n W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes)
    (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    goodCandidateMass D shown m k f i post candidates ≤
      (W:ℚ)/(2:ℚ)^256 + (8*n:Nat) * (Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256 := by
  let noRead := mean (fun s : Fin (8*n) → NZ => mean (fun v : Values n => mean (fun r : State =>
    if Function.Injective s then
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post
          (candidateScore candidates) else 0 else 0)))
  have splitBound : goodCandidateMass D shown m k f i post candidates ≤
      noRead + queriedMass D shown m k f i post := by
    unfold goodCandidateMass queriedMass
    dsimp only [noRead]
    rw [← FS.mean_add]
    apply mean_mono
    intro s
    rw [← FS.mean_add]
    apply mean_mono
    intro v
    rw [← FS.mean_add]
    apply mean_mono
    intro r
    have masked : (if Function.Injective s then
        if saltPairGood v (coordinate m k f i) r then
          observationMass D shown s v m k f i r (v (coordinate m k f i)) post
            (candidateScore candidates) else 0 else 0) =
        lazyMean (observationProgram D s m k post) (reserved D s v) (fun z =>
          if Function.Injective s then
            if saltPairGood v (coordinate m k f i) r then
              dataScore D shown s v m k f i r (v (coordinate m k f i))
                (candidateScore candidates) z.2 else 0 else 0) := by
      by_cases hs : Function.Injective s <;>
        by_cases hp : saltPairGood v (coordinate m k f i) r <;>
        simp only [hs,hp,ite_true,ite_false,observationMass,FS.lazyMean_const]
    rw [masked, ← FS.lazyMean_add]
    apply FS.lazyMean_mono
    intro z
    by_cases hs : Function.Injective s
    · simp only [hs,ite_true]
      by_cases hp : saltPairGood v (coordinate m k f i) r
      · simp only [hp,ite_true]
        have cover : openingData shown m k f i z.2 →
            dataGood D shown s v m k f i r z.2 ∨ queriedData D shown s v m k f i r z.2 := by
          intro ho
          by_cases hg : dataGood D shown s v m k f i r z.2
          · exact Or.inl hg
          · right
            exact ⟨ho,by simpa only [dataGood, openingData, hasThree] using
              (not_and.mp hg).resolve_left ho⟩
        by_cases ho : openingData shown m k f i z.2
        · rcases cover ho with hg | hq
          · simp only [dataScore, hg,ite_true,candidateScore,ho,true_and]
            split <;> split <;> norm_num
          · simp only [hq,ite_true]
            unfold dataScore candidateScore
            split <;> split <;> split <;> norm_num
        · simp only [ho,false_and,ite_false]
          unfold dataScore candidateScore
          split <;> split <;> split <;> norm_num
      · simp only [hp,ite_false]; norm_num
    · simp only [hs,ite_false]; norm_num
  have noReadBound : noRead ≤ (W:ℚ)/(2:ℚ)^256 := by
    apply (mean_mono (fun s => ?_)).trans (le_of_eq (mean_const _))
    by_cases hs : Function.Injective s
    · simpa only [ite_eq_left hs] using
        masked_candidate_bound D shown factors s hs m k f i post candidates
    · simp only [ite_eq_right hs,mean_const]
      positivity
  have queryBound := salt_guess_mass D shown factors m k f i post base Z budget
  linarith

#print axioms good_candidate_bound
end AspisRR.RoundSalt151
end
