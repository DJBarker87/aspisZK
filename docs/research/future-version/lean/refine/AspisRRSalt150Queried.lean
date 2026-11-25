import AspisRRSalt150First

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt17
open AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt147
open AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean observationProgram leafStep

private theorem cached_eval_le {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (f g : View Bytes State O → ℚ)
    (bound : ∀ H, f (eval (complete t H) p) ≤ g (eval (complete t H) p)) :
    lazyMean p t f ≤ lazyMean p t g := by
  rw [Round179.cached_program_law p t f, Round179.cached_program_law p t g]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round179.cached_program_eval]
  exact bound H

def queriedMass {Private : Type} {n : Nat} (D : OrderedData Private) (shown : ShowPlan)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) : ℚ :=
  mean (fun s : Fin (8*n) → NZ => mean (fun v : Values n => mean (fun r : State =>
    lazyMean (observationProgram D s m k post) (reserved D s v) (fun z =>
      if Function.Injective s then
        if saltPairGood v (coordinate m k f i) r then
          if queriedData D shown s v m k f i r z.2 then 1 else 0
        else 0
      else 0))))

/-- N1, one coordinate on the actual corrected one-call interface. Both
salt-collision indicators and the seed-injectivity indicator remain. The seed
arm covers every installed seed address; the leaf alternatives cost two tests.
Only adversary reads occur in Z. No submitted or queried input is restricted. -/
theorem salt_guess_mass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (base : Input) (Z : Nat)
    (budget : ∀ H reply, (eval H (post reply)).1.length ≤ Z) :
    queriedMass D shown m k f i post ≤
      (8*n:Nat) * (Z:ℚ) / ((2:ℚ)^256-1) + 2 * Z / (2:ℚ)^256 := by
  have splitBound (s : Fin (8*n) → NZ) (v : Values n) (r : State) :
      lazyMean (observationProgram D s m k post) (reserved D s v) (fun z =>
        if Function.Injective s then
          if saltPairGood v (coordinate m k f i) r then
            if queriedData D shown s v m k f i r z.2 then 1 else 0
          else 0
        else 0) ≤
      lazyMean (observationProgram D s m k post) (reserved D s v) (fun z =>
        if Function.Injective s ∧ touches (derivDanger D s) z.2.2.2.1 then 1 else 0) +
      (if Function.Injective s then
        if saltPairGood v (coordinate m k f i) r then
          leafBeforeMass D shown s v m k f i r post base Z else 0
        else 0) := by
    have leafEq : (if Function.Injective s then
        if saltPairGood v (coordinate m k f i) r then
          leafBeforeMass D shown s v m k f i r post base Z else 0 else 0) =
        lazyMean (observationProgram D s m k post) (reserved D s v) (fun z =>
          if Function.Injective s then
            if saltPairGood v (coordinate m k f i) r then
              if leafBefore D shown s v m k f i r base Z z.2 then 1 else 0
            else 0 else 0) := by
      by_cases hs : Function.Injective s <;>
        by_cases pair : saltPairGood v (coordinate m k f i) r <;>
        simp only [hs,pair,ite_true,ite_false,leafBeforeMass,FS.lazyMean_const]
    rw [leafEq, ← FS.lazyMean_add]
    apply cached_eval_le (observationProgram D s m k post) (reserved D s v)
    intro H
    by_cases hs : Function.Injective s
    · have size : (eval (complete (reserved D s v) H)
          (observationProgram D s m k post)).2.2.2.1.length ≤ Z := by
        change (eval (RoundSalt147.installed D s v H)
          (observationProgram D s m k post)).2.2.2.1.length ≤ Z
        rw [observation_at D s hs]
        exact budget _ _
      by_cases pair : saltPairGood v (coordinate m k f i) r
      · by_cases win : queriedData D shown s v m k f i r
          (eval (complete (reserved D s v) H) (observationProgram D s m k post)).2
        · have cover := queried_first_split D shown s v m k f i r base Z _ size win
          rcases cover with seed | leaf
          · simp only [hs,pair,win,seed,true_and,ite_true]
            split <;> norm_num
          · simp only [hs,pair,win,leaf,ite_true]
            split <;> norm_num
        · simp only [hs,pair,win,ite_true,ite_false]
          split <;> split <;> norm_num
      · simp only [hs,pair,ite_true,ite_false,add_zero]
        split <;> norm_num
    · simp only [hs,false_and,ite_true,ite_false]
      norm_num
  have seedBound : mean (fun s : Fin (8*n) → NZ => mean (fun v : Values n =>
      lazyMean (observationProgram D s m k post) (reserved D s v) (fun z =>
        if Function.Injective s ∧ touches (derivDanger D s) z.2.2.2.1 then (1:ℚ) else 0))) ≤
      (8*n:Nat) * (Z:ℚ) / ((2:ℚ)^256-1) := by
    rw [mean_comm]
    exact (mean_mono (fun v => derivation_read_bound D shown factors v m k post Z budget)).trans
      (le_of_eq (mean_const _))
  have leafBound : mean (fun s : Fin (8*n) → NZ => mean (fun v : Values n => mean (fun r : State =>
      if Function.Injective s then
        if saltPairGood v (coordinate m k f i) r then
          leafBeforeMass D shown s v m k f i r post base Z else 0 else 0))) ≤ 2*Z/(2:ℚ)^256 := by
    apply (mean_mono (fun s => ?_)).trans (le_of_eq (mean_const _))
    by_cases hs : Function.Injective s
    · simpa only [ite_eq_left hs] using leaf_before_bound D shown factors s hs m k f i post base Z
    · simp only [ite_eq_right hs,mean_const]
      positivity
  have integrated := mean_mono (fun s => mean_mono (fun v => mean_mono (splitBound s v)))
  simp only [FS.mean_add,mean_const] at integrated
  exact integrated.trans (add_le_add seedBound leafBound)

#print axioms salt_guess_mass
end AspisRR.RoundSalt150
end
