import AspisRR134StoppedExecution
import AspisRR104IndexedPrefixLaw
import AspisRRReadScope

/-! Exclusive stopping does not imply hidden-label independence of the stopped
prefix. A survivor at the next read has excluded an earlier fixed guess.
This audits the requested conditional claim, not the complete game bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round136
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- The triggering ask and answer are absent. Tests use the pre-read table.
This changes no existing interpreter or event. -/
def exclusive {Tape O : Type} (honest shown : Nat → List State)
    (t : Table Bytes State) (n : Nat) :
    Trace Tape O → Program Bytes State (List Round134.Read × Round134.Exit O)
  | .done o => .done ([],.finished o)
  | .visit _ _ _ next => exclusive honest shown t n next
  | .ask origin input next =>
      if Round134.hiddenAt honest shown n origin input then .done ([],.hidden)
      else if Round134.cachedParent t origin input then .done ([],.cached)
      else .ask input fun a => Round134.mapOutput
        (fun r => ((origin,input,a)::r.1,r.2))
        (exclusive honest shown (put t input a) (n+1) (next a))

/-- A 32-byte query has exactly one window. -/
theorem single_window (guess label : State) :
    Round56.SuppliedLabel (bytes guess) label ↔ label = guess := by
  constructor
  · rintro ⟨i,hi,eq⟩
    have len := bytes_length guess
    have zero : i = 0 := by omega
    subst i
    have same : bytes guess = bytes label := by
      simpa only [List.drop_zero, ← bytes_length guess, List.take_length] using eq
    exact (ReadScope.bytes_injective same).symm
  · rintro rfl
    exact ⟨0,by simp [bytes_length],by simp [bytes_length]⟩

def twoReads (a b : State) : Trace Unit Unit :=
  .ask .adversary (bytes a) fun _ => .ask .adversary (bytes b) fun _ => .done ()

theorem first_test (guess label : State) (n : Nat) :
    Round134.hiddenAt (fun _ => [label]) (fun _ => []) n .adversary (bytes guess)
      ↔ label = guess := by
  simp [Round134.hiddenAt,Round133.QueryOrigin,Round80.NonHonest,single_window]

/-- Round128 coverage cannot be inferred for exclusive stopping: in one run
it terminates before the first ask; in the other it issues that ask. Neither
run executes a bad read. No cache condition or table equality can repair the
constructor mismatch. -/
theorem exclusive_coverage_false
    (a b : State) (different : b ≠ a) (t u : Table Bytes State)
    (D : Bytes → Bytes → (State ≃ State) → Prop) :
    ¬ FreshCoverage D
      (exclusive (fun _ => [a]) (fun _ => []) t 0 (twoReads a b))
      (exclusive (fun _ => [b]) (fun _ => []) u 0 (twoReads a b)) t u := by
  have noCache : ¬ Round134.cachedParent u .adversary (bytes a) := by
    simp [Round134.cachedParent]
  simp only [twoReads,exclusive,first_test,ite_eq_right different,ite_eq_right noCache]
  intro coverage
  cases coverage

/-- Uniform-label mass of reaching read position one without a hidden hit.
The sole earlier input is bytes a and inventories are [label] / []. Answers
are ignored, and adversary origins never trigger cachedParent. -/
def reached (a label : State) : Prop := label ≠ a

/-- The first read is in the actual exclusive interpreter log exactly
when the two-read execution reaches its second attempted read. This connects
the conditioning event to the unchanged hiddenAt test, not an entropy premise. -/
theorem reaches_second (a b label : State) (H : Bytes → State)
    (t : Table Bytes State) :
    (eval H (exclusive (fun _ => [label]) (fun _ => []) t 0 (twoReads a b))).1 ≠ []
      ↔ reached a label := by
  by_cases first : label = a
  · simp [twoReads,exclusive,first_test,first,eval,reached]
  · by_cases second : label = b
    · subst label
      simp [twoReads,exclusive,first_test,first,Round134.cachedParent,
        eval,Round134.mapOutput,reached]
    · simp [twoReads,exclusive,first_test,first,second,Round134.cachedParent,
        eval,Round134.mapOutput,reached]

def indicator (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

theorem singleton_mass (a : State) :
    mean (fun label : State => indicator (label = a)) = 1/(2:ℚ)^256 := by
  have card : Fintype.card State = 2^256 := by
    simp [State,AspisV8R19.DuplexFrames.Byte]
  have generic {A : Type} [Fintype A] [DecidableEq A] (x : A) :
      mean (fun y : A => indicator (y = x)) = 1/(Fintype.card A : ℚ) := by
    simp [indicator,mean]
  simpa only [card,Nat.cast_pow,Nat.cast_ofNat] using generic a

theorem reach_mass (a : State) :
    mean (fun label : State => indicator (reached a label)) = 1 - 1/(2:ℚ)^256 := by
  have point (label : State) : indicator (reached a label) = 1 - indicator (label = a) := by
    by_cases h : label = a <;> simp [reached,indicator,h]
  simp_rw [point]
  have sub {A : Type} [Fintype A] (f g : A → ℚ) :
      mean (fun x => f x - g x) = mean f - mean g := by
    simp only [mean,Finset.sum_sub_distrib,sub_div]
  rw [sub,mean_const,singleton_mass]

theorem joint_mass (a b : State) (different : b ≠ a) :
    mean (fun label : State => indicator
      (reached a label ∧ Round56.SuppliedLabel (bytes b) label)) = 1/(2:ℚ)^256 := by
  have point (label : State) :
      (reached a label ∧ Round56.SuppliedLabel (bytes b) label) ↔ label = b := by
    rw [single_window]
    exact ⟨And.right,fun h => ⟨by simpa [reached,h] using different,h⟩⟩
  simp_rw [point]
  exact singleton_mass b

/-- Exact ordinary conditional probability at the second read, conditioned
on its surviving prefix. One fixed label and window, no union or epsilon12.
The conditioning event has positive mass. -/
theorem per_read_conditional_false (a b : State) (different : b ≠ a) :
    0 < mean (fun label : State => indicator (reached a label)) ∧
    ¬ (mean (fun label : State => indicator
        (reached a label ∧ Round56.SuppliedLabel (bytes b) label)) /
      mean (fun label : State => indicator (reached a label)) ≤ 1/(2:ℚ)^256) := by
  rw [reach_mass,joint_mass a b different]
  have small : (0:ℚ) < 1/(2:ℚ)^256 ∧ 1/(2:ℚ)^256 < 1 := by norm_num
  constructor
  · linarith
  · intro bound
    have h := (div_le_iff₀ (by linarith : (0:ℚ) < 1 - 1/(2:ℚ)^256)).mp bound
    nlinarith [sq_pos_of_pos small.1]

/-- Explicit distinct labels discharge the diagnostic's only logical
parameter. This is a concrete 256-bit-carrier counterexample. -/
theorem concrete_conditional_false :
    ¬ (mean (fun label : State => indicator
        (reached (fun _ => 0) label ∧
          Round56.SuppliedLabel (bytes (fun _ => 1)) label)) /
      mean (fun label : State => indicator (reached (fun _ => 0) label))
        ≤ 1/(2:ℚ)^256) := by
  apply (per_read_conditional_false (fun _ => 0) (fun _ => 1) ?_).2
  intro eq
  have h := congrFun eq (0 : Fin 32)
  norm_num at h

/-- Round104's chronological law is retained verbatim. It is an exact
weighted identity and supplies no conditional independence. -/
theorem chronological_identity : Round104.IndexedPrefixDisintegration :=
  Round104.indexedPrefixDisintegration

#print axioms single_window
#print axioms first_test
#print axioms exclusive_coverage_false
#print axioms reaches_second
#print axioms singleton_mass
#print axioms reach_mass
#print axioms joint_mass
#print axioms per_read_conditional_false
#print axioms concrete_conditional_false
#print axioms chronological_identity
end AspisRR.Round136
