import AspisRRSalt151Actual
import AspisRRSalt145Attach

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
attribute [local irreducible] mean observationProgram

open AspisRR.RoundSalt150

private theorem cached_le {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (f g : View Bytes State O → ℚ)
    (bound : ∀ H, f (eval (complete t H) p) ≤ g (eval (complete t H) p)) :
    lazyMean p t f ≤ lazyMean p t g := by
  rw [Round179.cached_program_law p t f, Round179.cached_program_law p t g]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round179.cached_program_eval]
  exact bound H

def candidateEvent {n W : Nat} (shown : ShowPlan)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (candidates : View Bytes State Input → Fin W → Bytes) (d : Observation) : Prop :=
  openingData shown m k f i d ∧ candidateHit candidates (observedSalt d f i) d.2.2

def originalCandidateMass {Private : Type} {n W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes) : ℚ :=
  mean (fun s : Fin (8*n) → NZ =>
    lazyMean (observationProgram D s m k post) emptyTable
      (fun z => ind (candidateEvent shown m k f i candidates z.2)))

/-- Full one-coordinate accounting before any good-branch conditioning. The
three exclusion terms are precisely round 145's two-world terms. The program
here is the actual one-call observation, not orderedEnd's campaign. -/
theorem original_candidate_bound {Private : Type} {n W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    originalCandidateMass D shown m k f i post candidates ≤
      (W:ℚ)/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256 +
      seedTwo n + saltTwo n + entropyTerm n := by
  let p := fun (s : Fin (8*n) → NZ) (_ : EntropyCoins n) =>
    observationProgram D s m k post
  let E := fun (_ : Fin (8*n) → NZ) (_ : EntropyCoins n) (z : View Bytes State Observation) =>
    candidateEvent shown m k f i candidates z.2
  have accounted := original_good_bound (inventoryData D) p (coordinate m k f i) E
  have localBound (s : Fin (8*n) → NZ) (v : Values n) (r : State) (c : EntropyCoins n) :
      lazyMean (p s c) (reserved D s v)
        (fun z => ind (E s c z ∧ ¬ excluded s v (coordinate m k f i) r c)) ≤
      lazyMean (p s c) (reserved D s v) (fun z =>
        if Function.Injective s then
          if saltPairGood v (coordinate m k f i) r then
            if openingData shown m k f i z.2 ∧
                candidateHit candidates (v (coordinate m k f i)) z.2.2.2 then (1:ℚ) else 0
          else 0 else 0) := by
    apply cached_le (p s c) (reserved D s v)
    intro H
    change ind (E s c (eval (RoundSalt147.installed D s v H) (p s c)) ∧
        ¬ excluded s v (coordinate m k f i) r c) ≤
      (if Function.Injective s then
        if saltPairGood v (coordinate m k f i) r then
          if openingData shown m k f i (eval (RoundSalt147.installed D s v H) (p s c)).2 ∧
            candidateHit candidates (v (coordinate m k f i))
              (eval (RoundSalt147.installed D s v H) (p s c)).2.2.2 then 1 else 0
        else 0 else 0)
    by_cases win : E s c (eval (RoundSalt147.installed D s v H) (p s c)) ∧
        ¬ excluded s v (coordinate m k f i) r c
    · have hs : Function.Injective s := by
        by_contra hn
        exact win.2 (Or.inl (Or.inl (Or.inl hn)))
      have hp : saltPairGood v (coordinate m k f i) r := by
        constructor
        · by_contra hn; exact win.2 (Or.inl (Or.inl (Or.inr hn)))
        · by_contra hn; exact win.2 (Or.inl (Or.inr (Or.inr hn)))
      have hit : openingData shown m k f i
          (eval (RoundSalt147.installed D s v H) (p s c)).2 ∧
          candidateHit candidates (v (coordinate m k f i))
            (eval (RoundSalt147.installed D s v H) (p s c)).2.2.2 := by
        have he := win.1
        dsimp only [E, candidateEvent] at he
        rw [observed_salt_at D s hs] at he
        exact he
      simp only [ind,ite_eq_left win,ite_eq_left hs,ite_eq_left hp,ite_eq_left hit]
      exact le_refl _
    · simp only [ind,ite_eq_right win]
      split <;> (try split) <;> (try split) <;> norm_num
  have good : installedMean (inventoryData D) p
      (fun s v r c z => ind (E s c z ∧ ¬ excluded s v (coordinate m k f i) r c)) ≤
      goodCandidateMass D shown m k f i post candidates := by
    unfold installedMean
    have b := mean_mono (fun s => mean_mono (fun v => mean_mono
      (fun r => mean_mono (localBound s v r))))
    simpa only [p, mean_const, goodCandidateMass, reserved] using b
  have bound := good_candidate_bound D shown factors m k f i post candidates base Z budget
  have scoreEq (s : Fin (8*n) → NZ) (c : EntropyCoins n) (z : View Bytes State Observation) :
      ind (E s c z) = ind (candidateEvent shown m k f i candidates z.2) := by
    unfold ind
    split <;> (try split) <;> simp_all only [E]
  simp_rw [scoreEq] at accounted
  have accounted' : originalCandidateMass D shown m k f i post candidates ≤
      installedMean (inventoryData D) p
        (fun s v r c z => ind (E s c z ∧ ¬ excluded s v (coordinate m k f i) r c)) +
        seedTwo n + saltTwo n + entropyTerm n := by
    simpa only [p,E,AspisV8R19.OracleResampling.mean_const,originalCandidateMass,seedTwo,saltTwo,
      RoundSalt131.derivation_count,entropyTerm] using accounted
  linarith

#print axioms original_candidate_bound
end AspisRR.RoundSalt151
end
