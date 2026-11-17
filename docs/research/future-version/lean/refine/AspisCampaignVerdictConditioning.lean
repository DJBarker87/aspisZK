import AspisCampaignExecution

/-! A test of the proposed generic deferred-resampling argument, using the
same memoized interpreter as the campaign. This is NOT a counterexample to
the Aspis campaign failure bound. Its observable is explicitly different.
No conclusion about acceptance or extraction follows from these lemmas. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.VerdictConditioning
open FS
open AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound

/-- A verifier reads one hidden bit and returns just its Boolean verdict.
The attacker subsequently reads that same address. -/
def probe : Program Unit Bool (Bool × Bool) :=
  .ask () fun hidden => .ask () fun revealed => .done (hidden, revealed)

def agrees (v : View Unit Bool (Bool × Bool)) : ℚ :=
  if v.2.1 = v.2.2 then 1 else 0

/-- With the actual shared oracle, the later answer agrees with the verdict. -/
theorem shared_agreement : lazyMean probe emptyTable agrees = 1 := by
  simp [probe, lazyMean, emptyTable, put, agrees, mean_const]

/-- Resampling the unrevealed first answer at the attacker read changes this
observable's probability by exactly one half. -/
theorem resampled_agreement : independentMean probe agrees = 1/2 := by
  norm_num [probe, independentMean, agrees, mean, Fintype.sum_bool]

theorem resampling_changes_law :
    lazyMean probe emptyTable agrees - independentMean probe agrees = 1/2 := by
  rw [shared_agreement, resampled_agreement]
  norm_num

/-- The rejected branch has positive mass, and its posterior is supported
entirely on false. This is conditioning loss, not a fresh uniform answer. -/
theorem rejected_posterior :
    lazyMean probe emptyTable (fun v => if v.2.1 = false then 1 else 0) = 1/2 ∧
    lazyMean probe emptyTable
      (fun v => if v.2.1 = false ∧ v.2.2 = false then 1 else 0) = 1/2 := by
  constructor <;>
    norm_num [probe, lazyMean, emptyTable, put, mean, Fintype.sum_bool]

#check @shared_agreement
#check @resampled_agreement
#check @resampling_changes_law
#check @rejected_posterior
#print axioms shared_agreement
#print axioms resampled_agreement
#print axioms resampling_changes_law
#print axioms rejected_posterior
end AspisCampaign.VerdictConditioning
end
