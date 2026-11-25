import AspisRRSalt150Census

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

/-- A bounded candidate list chosen from the actual adversary view. Slots may
repeat and may be any function of the complete view, including stored bytes. -/
def candidateHit {W : Nat} (candidates : View Bytes State Input → Fin W → Bytes)
    (a : State) (z : View Bytes State Input) : Prop :=
  ∃ j, bytes a = Round123.seedSuffix (candidates z j)

def candidateScore {W : Nat} (candidates : View Bytes State Input → Fin W → Bytes)
    (a : State) (z : View Bytes State Input) : ℚ :=
  if candidateHit candidates a z then 1 else 0

/-- The no-read part of one coordinate's good submass. Both salt-collision
indicators and the accepted-only opening/no-read mask are retained on the left.
The right side is obtained by testing a fresh salt, never by conditioning. -/
theorem masked_candidate_bound {Private : Type} {n W : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (candidates : View Bytes State Input → Fin W → Bytes) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post
          (candidateScore candidates)
      else 0)) ≤ (W:ℚ)/(2:ℚ)^256 := by
  have transport := no_read_observable_domination D shown factors s distinct m k f i post
    (candidateScore candidates) (fun _ _ => by unfold candidateScore; split <;> norm_num)
  have fresh (z : View Bytes State Input) :
      mean (fun a : State => candidateScore candidates a z) ≤ (W:ℚ)/(2:ℚ)^256 := by
    have hu := Round123.finite_union (fun (a : State) (j : Fin W) =>
      bytes a = Round123.seedSuffix (candidates z j))
    have hu' : mean (fun a : State => candidateScore candidates a z) ≤
        ∑ j : Fin W, mean (fun a : State =>
          if bytes a = Round123.seedSuffix (candidates z j) then (1:ℚ) else 0) := by
      convert hu using 1
      · apply mean_congr
        intro a
        unfold candidateScore
        split <;> split <;> simp_all [candidateHit]
      · apply Finset.sum_congr rfl
        intro j _
        apply mean_congr
        intro a
        split <;> split <;> simp_all
    apply hu'.trans
    apply (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      Round123.uniform_seed_guess (Round123.seedSuffix (candidates z j)))).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  apply transport.trans
  apply (mean_mono (fun v => ?_)).trans (le_of_eq (mean_const _))
  calc
    _ ≤ lazyMean (observationProgram D s m k post) (reserved D s v)
        (fun _ => (W:ℚ)/(2:ℚ)^256) := by
      apply FS.lazyMean_mono
      intro z
      exact fresh z.2.2.2
    _ = _ := FS.lazyMean_const _ _ _

#print axioms masked_candidate_bound
end AspisRR.RoundSalt151
end
