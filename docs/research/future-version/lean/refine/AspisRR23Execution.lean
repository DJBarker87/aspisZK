import AspisRR23Satisfiers

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}

/-- Same independent instrumented code as JointLaw; all ordinary reads,
including failed/cached work, occur in this exact chronological record. -/
def ChronologicalProviderFixed (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape)) : Prop :=
  0 < n ∧ ∀ t x h H,
    let r := eval (complete h.table H) (code t x h)
    r.2.log = r.1 ∧
    r.2.table = AspisRR.LazyContext.finalTable h.table r.1 ∧ r.1.length ≤ c

/-- JointLaw tests private execution as well as every record coordinate. -/
def ConditionalTableLawFixed (S : Simulator Tape) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape)) : Prop :=
  JointLaw S n code

/-- Publication erases private execution only AFTER interpreting the same code;
this preserves the complete chronological read trace. -/
def OperationalRealizationFixed (n : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (sim : Fin n → Public → History → Program Bytes State Reply) : Prop :=
  0 < n ∧ ∀ t x h, sim t x h = bind (code t x h) (fun r => .done r.reply)
theorem provider_read_origin_fixed (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (t : Fin n) (x : Public) (h : History) (H : Bytes → State)
    (av : Bytes × State)
    (entry : av ∈ (eval (complete h.table H) (code t x h)).2.log) :
    av ∈ (eval (complete h.table H) (code t x h)).1 ∧
      av.2 = complete h.table H av.1 := by
  have logged := (provider.2 t x h H).1
  rw [logged] at entry
  exact ⟨entry, FS.eval_consistent _ _ av entry⟩

theorem conditional_posterior_fixed (S : (Simulator Tape)) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (law : ConditionalTableLawFixed S n code) (x : Public) (h : History)
    (gate : (JointCall Tape) → Bool) (score : (JointCall Tape) → ℚ) :
    ((S x h).map (fun ow => ow.2 * (if gate ow.1 then score ow.1 else 0))).sum /
      ((S x h).map (fun ow => ow.2 * (if gate ow.1 then (1 : ℚ) else 0))).sum =
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then score r.2 else 0))) /
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then (1 : ℚ) else 0))) := by
  rw [law.2.2 x h (fun r => if gate r then score r else 0),
    law.2.2 x h (fun r => if gate r then (1 : ℚ) else 0)]

theorem operational_reply_law_fixed (S : (Simulator Tape)) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (law : ConditionalTableLawFixed S n code)
    (realization : OperationalRealizationFixed n code sim)
    (x : Public) (h : History) (f : Reply → ℚ) :
    ((S x h).map (fun ow => ow.2 * f ow.1.reply)).sum =
      mean (fun t : Fin n => lazyMean (sim t x h) h.table (fun r => f r.2)) := by
  rw [law.2.2 x h (fun r => f r.reply)]
  apply mean_congr
  intro t
  rw [realization.2 t x h, AspisRR.LazyContext.bind_law]
  rfl


def abortOperation (_ : Fin 1) (_ : Public) (_ : History) : Program Bytes State Reply := .done none

theorem abort_provider (tape : Tape) : ChronologicalProviderFixed 1 0 (abortCode tape) := by
  refine ⟨by omega,?_⟩
  intro t x h H
  simp [abortCode, abortRecord, AspisRR.Fixed.abortRecord, eval, AspisRR.LazyContext.finalTable]

theorem abort_operational (tape : Tape) :
    OperationalRealizationFixed 1 (abortCode tape) abortOperation :=
  ⟨by omega, fun _ _ _ => rfl⟩

def missingReadCode (tape : Tape) (a : Bytes) :
    Fin 1 → Public → History → Program Bytes State (JointCall Tape) :=
  fun _ _ h => .ask a (fun _ => .done (abortRecord tape h))

theorem missing_read_fails_provider_fixed (tape : Tape) (a : Bytes)
    (x : Public) (h : History) (H : Bytes → State) :
    ¬ ChronologicalProviderFixed 1 1 (missingReadCode tape a) := by
  intro provider
  have logged := (provider.2 0 x h H).1
  simp [missingReadCode, eval, abortRecord, AspisRR.Fixed.abortRecord] at logged

def wrongConflictSimulator (tape : Tape) : Simulator Tape := fun _ h =>
  [({ abortRecord tape h with conflict := true },1)]

theorem wrong_conflict_fails_law_fixed (tape : Tape) (x : Public) (h : History) :
    ¬ ConditionalTableLawFixed (wrongConflictSimulator tape) 1 (abortCode tape) := by
  intro law
  have conflict := law.2.2 x h (fun r => if r.conflict then 1 else 0)
  norm_num [wrongConflictSimulator, abortCode, abortRecord,
    AspisRR.Fixed.abortRecord, lazyMean, mean] at conflict

def extraReadOperation (a : Bytes) : Fin 1 → Public → History → Program Bytes State Reply :=
  fun _ _ _ => .ask a (fun _ => .done none)

theorem extra_read_fails_operational_fixed (tape : Tape) (a : Bytes) (x : Public) (h : History) :
    ¬ OperationalRealizationFixed 1 (abortCode tape) (extraReadOperation a) := by
  intro realization
  have mismatch := realization.2 0 x h
  cases mismatch

theorem empty_tape_fails_law_fixed (S : Simulator Tape)
    (code : Fin 0 → Public → History → Program Bytes State (JointCall Tape)) :
    ¬ ConditionalTableLawFixed S 0 code := by
  intro law
  exact (Nat.lt_irrefl 0) law.1

/-- Whole joint-record posterior retains all run coordinates; public
projection occurs only in operational_reply_law_fixed, never in observers. -/
theorem abort_joint_execution (tape : Tape) :
    ChronologicalProviderFixed 1 0 (abortCode tape) ∧
    ConditionalTableLawFixed (abortSimulator tape) 1 (abortCode tape) ∧
    OperationalRealizationFixed 1 (abortCode tape) abortOperation :=
  ⟨abort_provider tape,abort_joint_law tape,abort_operational tape⟩
/-- The old record-law consumers receive the exact pushforward of the joint
law, interpreted by the record projection of the SAME code. -/
theorem joint_erased_conditional_law (S : Simulator Tape) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (law : ConditionalTableLawFixed S n code) :
    AspisRR.Obligations.ConditionalTableLaw (records S) n
      (fun t x h => bind (code t x h) (fun r => .done r.toCallRecord)) := by
  intro x h f
  have eq := law.2.2 x h (fun r => f r.toCallRecord)
  simp only [records, List.map_map, Function.comp_def] at ⊢
  rw [eq]
  apply mean_congr
  intro t
  rw [AspisRR.LazyContext.bind_law]
  rfl

#print axioms joint_erased_conditional_law
#print axioms provider_read_origin_fixed
#print axioms conditional_posterior_fixed
#print axioms operational_reply_law_fixed
#print axioms abort_provider
#print axioms abort_operational
#print axioms missing_read_fails_provider_fixed
#print axioms wrong_conflict_fails_law_fixed
#print axioms extra_read_fails_operational_fixed
#print axioms empty_tape_fails_law_fixed
#print axioms abort_joint_execution
end AspisRR.Repaired
end
