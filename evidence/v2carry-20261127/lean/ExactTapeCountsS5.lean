import Mathlib.Tactic

/-! Pure arithmetic for the 21:05 exact-tape ruling. These definitions record
counts; attaching them to the carried program and its types remains separate. -/
set_option maxRecDepth 2048
namespace PTOP.ExactTapeCountsS5

def maskWords : Nat := 21345
def maskAnswers : Nat := 2 * maskWords
def n3 : Nat := 8 * 2^18 + 16 * (maskWords + 4096) + 50
def n4 : Nat := n3 + 36
def nAttempt : Nat := n4 + 4 * 2^18 + 32
def nCall : Nat := 8 * nAttempt
def preAny : Nat := nCall + 256

attribute [local irreducible] maskWords maskAnswers n3 n4 nAttempt nCall preAny

theorem maskAnswers_value : maskAnswers = 42690 := by unfold maskAnswers maskWords; norm_num1
theorem n3_value : n3 = 2504258 := by unfold n3 maskWords; norm_num1
theorem n4_value : n4 = 2504294 := by unfold n4; rw [n3_value] <;> norm_num1
theorem nAttempt_value : nAttempt = 3552902 := by unfold nAttempt; rw [n4_value] <;> norm_num1
theorem nCall_value : nCall = 28423216 := by unfold nCall; rw [nAttempt_value] <;> norm_num1
theorem preAny_value : preAny = 28423472 := by unfold preAny; rw [nCall_value] <;> norm_num1

theorem values : maskAnswers = 42690 ∧ n3 = 2504258 ∧ n4 = 2504294 ∧
    nAttempt = 3552902 ∧ nCall = 28423216 ∧ preAny = 28423472 :=
  ⟨maskAnswers_value,n3_value,n4_value,nAttempt_value,nCall_value,preAny_value⟩

theorem candidate_capacity : maskWords * 16 = 8 * maskAnswers := by
  unfold maskWords
  rw [maskAnswers_value] <;> norm_num1

theorem smaller_than_published : maskAnswers ≤ 42750 ∧ n3 ≤ 2504738 ∧
    n4 ≤ 2504774 ∧ nAttempt ≤ 3553382 ∧ nCall ≤ 28427056 ∧ preAny ≤ 28427312 := by
  rw [maskAnswers_value,n3_value,n4_value,nAttempt_value,nCall_value,preAny_value]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem coordinate_deltas :
    nCall + 3840 = 28427056 ∧ preAny + 3840 = 28427312 ∧
    8 * (maskAnswers + 8192) + 480 = 407536 := by
  rw [nCall_value,preAny_value,maskAnswers_value]
  exact ⟨by norm_num1,by norm_num1,by norm_num1⟩

/-- The separate generic OracleBudget count, recomputed at the short tape. -/
def oraclePerAttempt : Nat :=
  let f := 2^18
  2+1+2+maskAnswers+8193+(3*f+1)+3*f+3*f+3*(f-1)+82+33

def oracleTotal : Nat := 8 * oraclePerAttempt
def oracleDigest : Nat := oracleTotal - 6291472
def oraclePairs : Nat := oracleTotal * (oracleTotal - 1) / 2

attribute [local irreducible] oraclePerAttempt oracleTotal oracleDigest oraclePairs

theorem oraclePerAttempt_value : oraclePerAttempt = 3196729 := by
  unfold oraclePerAttempt
  rw [maskAnswers_value] <;> norm_num1

theorem oracleTotal_value : oracleTotal = 25573832 := by
  unfold oracleTotal
  rw [oraclePerAttempt_value] <;> norm_num1

theorem oracleDigest_value : oracleDigest = 19282360 := by
  unfold oracleDigest
  rw [oracleTotal_value] <;> norm_num1

theorem oraclePairs_value : oraclePairs = 327010428795196 := by
  unfold oraclePairs
  rw [oracleTotal_value] <;> norm_num1

theorem oracle_values : oraclePerAttempt = 3196729 ∧ oracleTotal = 25573832 ∧
    oracleDigest = 19282360 ∧ oraclePairs = 327010428795196 :=
  ⟨oraclePerAttempt_value,oracleTotal_value,oracleDigest_value,oraclePairs_value⟩

theorem oracle_smaller : oraclePerAttempt ≤ 3196789 ∧ oracleTotal ≤ 25574312 ∧
    oracleDigest ≤ 19282840 ∧ oraclePairs ≤ 327022704349516 := by
  rw [oraclePerAttempt_value,oracleTotal_value,oracleDigest_value,oraclePairs_value]
  exact ⟨by omega,by omega,by omega,by omega⟩

#check values
#print axioms values
#print axioms candidate_capacity
#print axioms smaller_than_published
#print axioms coordinate_deltas
#print axioms oracle_values
#print axioms oracle_smaller
end PTOP.ExactTapeCountsS5
