import AspisRR167Kernel
import AspisRR166SaltedAddresses

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round167
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {O : Type}

/-- The noninjective salt branch is charged separately from the consumer's
DuplicateHonestLeaf charge. N counts secret decoder candidates, S salts. -/
def terminalEps (B C_H k Q N S : Nat) : ℚ :=
  Round164.missingEps B C_H k + (Q:ℚ)*N/(2:ℚ)^256 + Round160.duplicateEps S

/-- Corrected structural-boundary producer, including the exceptional salt
branch. This is not an END transport or a certificate for round163. -/
theorem staged_boundary_bound (B N S C_H k Q : Nat) (decode : Bytes → Bytes)
    (p : (Fin S → State) → Program Bytes State O)
    (base : (Fin S → State) → Table Bytes State)
    (entries : (Fin S → State) → (Fin B → State) → (Fin N → State) → List (Bytes × State))
    (shape : ∀ salt, Function.Injective salt → ∀ labels secret entry,
      entry ∈ entries salt labels secret → boundaryDanger labels secret decode entry.1)
    (windows : ∀ salt, Function.Injective salt → ∀ H,
      Round133.W (inputReads (eval (complete (base salt) H) (p salt)).1) ≤
        64 * (C_H + k * Round133.C_V))
    (queries : ∀ salt, Function.Injective salt → ∀ H,
      (eval (complete (base salt) H) (p salt)).1.length ≤ Q) :
    mean (fun salt : Fin S → State => if Function.Injective salt then
      mean (fun labels => mean (fun secret =>
        lazyMean (p salt) (cacheWrites (entries salt labels secret) (base salt)) (fun r =>
          if ∃ input answer, (input,answer) ∈ r.1 ∧ boundaryDanger labels secret decode input
            then (1:ℚ) else 0))) else 1) ≤ terminalEps B C_H k Q N S := by
  let K : ℚ := Round164.missingEps B C_H k + (Q:ℚ)*N/(2:ℚ)^256
  have positive : 0 ≤ K := by dsimp [K,Round164.missingEps]; positivity
  have step (salt : Fin S → State) :
      (if Function.Injective salt then mean (fun labels => mean (fun secret =>
        lazyMean (p salt) (cacheWrites (entries salt labels secret) (base salt)) (fun r =>
          if ∃ input answer, (input,answer) ∈ r.1 ∧ boundaryDanger labels secret decode input
            then (1:ℚ) else 0))) else 1) ≤
      K + (if ¬ Function.Injective salt then (1:ℚ) else 0) := by
    by_cases good : Function.Injective salt
    · simp only [if_pos good,if_neg (not_not_intro good),add_zero]
      simpa only [K,Round164.missingEps,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
        boundary_first_bad_bound B N (64*(C_H+k*Round133.C_V)) Q decode
          (p salt) (base salt) (entries salt) (shape salt good)
          (windows salt good) (queries salt good)
    · simp only [if_neg good,if_pos good]
      linarith
  have bound := mean_mono step
  rw [AspisRR.HonestIdeal.mean_add,mean_const] at bound
  have exceptional := Round166.noninjective_salt_bound S
  change _ ≤ K + Round160.duplicateEps S
  linarith

#print axioms staged_boundary_bound
end AspisRR.Round167
end
