import AspisRRSalt150Leaves

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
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

def nextLeafHit {n : Nat} (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (d : Observation) : Prop :=
  d.2.2.2.stored = (familyLeaf f (familyAt d.1 f).payload (saltsAt v m k f) i.val).address ∨
  d.2.2.2.stored = (familyLeaf f (familyAt d.1 f).payload
    (Function.update (saltsAt v m k f) i r) i.val).address

private theorem family_suffix (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (i : Fin 262144) :
    Round123.seedSuffix (familyLeaf f pay salts i.val).address = bytes (salts i) := by
  change Round123.seedSuffix (famAddr f.val pay (familySalt salts) i.val) = _
  rw [famAddr_suffix]
  simp only [familySalt, dite_eq_left i.isLt, Fin.eta]

def leafStep {Private : Type} {n : Nat} (D : OrderedData Private) (shown : ShowPlan)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (d : Observation) : Prop :=
  dataGood D shown s v m k f i r d ∧ nextLeafHit v m k f i r d

def leafStepMass {Private : Type} {n : Nat} (D : OrderedData Private) (shown : ShowPlan)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State)
    (post : Reply → Program Bytes State Input) : ℚ :=
  lazyMean (observationProgram D s m k post) (reserved D s v)
    (fun z => if leafStep D shown s v m k f i r z.2 then 1 else 0)

/-- An actual next leaf-address hit, before any of the three inputs was read,
is bounded on the same lazy observation experiment. The stored field is the
unasked input at a beforeRead cut, rather than a read inserted into the game. -/
theorem leaf_step_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        leafStepMass D shown s v m k f i r post else 0)) ≤ 2/(2:ℚ)^256 := by
  have point (v : Values n) (r : State) (d : Observation) :
      (if leafStep D shown s v m k f i r d then (1:ℚ) else 0) ≤
        dataScore D shown s v m k f i r (v (coordinate m k f i)) saltTest d +
        dataScore D shown s v m k f i r r saltTest d := by
    by_cases hit : leafStep D shown s v m k f i r d
    · have cover : bytes (v (coordinate m k f i)) = Round123.seedSuffix d.2.2.2.stored ∨
          bytes r = Round123.seedSuffix d.2.2.2.stored := by
        rcases hit.2 with h | h
        · left
          rw [h, family_suffix]
          rfl
        · right
          rw [h, family_suffix, Function.update_self]
      rw [if_pos hit]
      simp only [dataScore, if_pos hit.1]
      rcases cover with a | b
      · simp only [saltTest, if_pos a]; split <;> norm_num
      · simp only [saltTest, if_pos b]; split <;> norm_num
    · rw [if_neg hit]
      unfold dataScore saltTest
      split <;> (try split) <;> (try split) <;> norm_num
  calc
    _ ≤ mean (fun v : Values n => mean (fun r : State =>
        if saltPairGood v (coordinate m k f i) r then
          observationMass D shown s v m k f i r (v (coordinate m k f i)) post saltTest +
          observationMass D shown s v m k f i r r post saltTest else 0)) := by
      apply mean_mono; intro v
      apply mean_mono; intro r
      split
      · unfold leafStepMass observationMass
        rw [← FS.lazyMean_add]
        exact FS.lazyMean_mono _ _ (fun z => point v r z.2)
      · exact le_refl _
    _ = _ + _ := by
      have splitIte (p : Prop) [Decidable p] (a b : ℚ) :
          (if p then a+b else 0) = (if p then a else 0) + (if p then b else 0) := by
        by_cases h : p <;> simp [h]
      simp only [splitIte, FS.mean_add]
    _ ≤ _ := masked_two_salt_tests D shown factors s distinct m k f i post

#print axioms leaf_step_bound
end AspisRR.RoundSalt150
end
