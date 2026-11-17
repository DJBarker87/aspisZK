import AspisRRObligationProviderGuards

/-! The round-17 execution joins have causal Program DATA, not arbitrary
address/observer builders. Their concrete source instance remains pending.
Require a positive tape in each independently used join, and normalized
nonnegative call laws. This closes the Fin 0 diagnostic escape; it does not
identify an arbitrary supplied program with client code. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Obligations

def ChronologicalProviderFixed (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) : Prop :=
  ChronologicalProvider n c code

def ConditionalTableLawFixed (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) : Prop :=
  0 < n ∧ (∀ x h, IsLaw (S x h)) ∧ ConditionalTableLaw S n code

def OperationalRealizationFixed (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (sim : Fin n → Public → History → Program Bytes State Reply) : Prop :=
  0 < n ∧ OperationalRealization n code sim

theorem provider_read_origin_fixed (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (provider : ChronologicalProviderFixed n c code)
    (t : Fin n) (x : Public) (h : History) (H : Bytes → State)
    (av : Bytes × State)
    (entry : av ∈ (eval (complete h.table H) (code t x h)).2.log) :
    av ∈ (eval (complete h.table H) (code t x h)).1 ∧
      av.2 = complete h.table H av.1 :=
  provider_read_origin n c code provider t x h H av entry

theorem conditional_posterior_fixed (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (law : ConditionalTableLawFixed S n code) (x : Public) (h : History)
    (gate : CallRecord → Bool) (score : CallRecord → ℚ) :
    ((S x h).map (fun ow => ow.2 * (if gate ow.1 then score ow.1 else 0))).sum /
      ((S x h).map (fun ow => ow.2 * (if gate ow.1 then (1 : ℚ) else 0))).sum =
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then score r.2 else 0))) /
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then (1 : ℚ) else 0))) :=
  conditional_posterior S n code law.2.2 x h gate score

theorem operational_reply_law_fixed (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (law : ConditionalTableLawFixed S n code)
    (realization : OperationalRealizationFixed n code sim)
    (x : Public) (h : History) (f : Reply → ℚ) :
    ((S x h).map (fun ow => ow.2 * f ow.1.reply)).sum =
      mean (fun t : Fin n => lazyMean (sim t x h) h.table (fun r => f r.2)) :=
  operational_reply_law S n code sim law.2.2 realization.2 x h f

theorem missing_read_fails_provider_fixed (a : Bytes) (x : Public) (h : History)
    (H : Bytes → State) : ¬ ChronologicalProviderFixed 1 1 (missingReadCode a) :=
  missing_read_fails_provider a x h H

theorem wrong_conflict_fails_law_fixed (x : Public) (h : History) :
    ¬ ConditionalTableLawFixed wrongConflictSimulator 1 abortCode := by
  intro law
  exact wrong_conflict_fails_law x h law.2.2

theorem extra_read_fails_operational_fixed (a : Bytes) (x : Public) (h : History) :
    ¬ OperationalRealizationFixed 1 abortCode (extraReadOperation a) := by
  intro realization
  exact extra_read_fails_operational a x h realization.2

theorem empty_tape_fails_law_fixed (S : Simulator)
    (code : Fin 0 → Public → History → Program Bytes State CallRecord) :
    ¬ ConditionalTableLawFixed S 0 code := by
  intro law
  exact (Nat.lt_irrefl 0) law.1

theorem abort_joint_six_fixed :
    S1Fixed abortSimulator abortReal (fun _ => True) (fun _ => 0) ∧
    S3Fixed abortSimulator ∧ S5 abortSimulator ∧
    ChronologicalProviderFixed 1 0 abortCode ∧
    ConditionalTableLawFixed abortSimulator 1 abortCode ∧
    OperationalRealizationFixed 1 abortCode abortOperation := by
  refine ⟨abort_satisfies_S1Fixed, abort_satisfies_S3Fixed, abort_satisfies_S5,
    abort_provider, ⟨by omega, ?_, abort_conditional_law⟩, ⟨by omega, abort_operational⟩⟩
  intro x h
  simp [IsLaw, abortSimulator]

#print axioms provider_read_origin_fixed
#print axioms conditional_posterior_fixed
#print axioms operational_reply_law_fixed
#print axioms missing_read_fails_provider_fixed
#print axioms wrong_conflict_fails_law_fixed
#print axioms extra_read_fails_operational_fixed
#print axioms empty_tape_fails_law_fixed
#print axioms abort_joint_six_fixed
end AspisRR.Fixed
end
