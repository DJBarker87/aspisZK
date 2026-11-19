import AspisRR161End
import AspisRR160Nonvacuity

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round161
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- A parsed candidate on the accepting fixture can occur only on its
existing oracle gate. This does not assume an owning save or fresh salts. -/
theorem fixture_reuse_gate (input : Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (hit : Round56.Reuse D (run H (Round158.campaign input D))) :
    H Round158.probe = 0 := by
  by_contra off
  obtain ⟨p,q,kind,k,v,id,t,candidate,_⟩ := hit
  have stored := Round158.off_gate_stored input D H off
  rw [← run_projection] at stored
  have parsed := candidate.1
  change (run H (Round158.campaign input D)).2.1.1.forgery.stored = [] at stored
  rw [stored] at parsed
  have len := ((AspisOneTx.acceptsSummed_iff []).mp
    (AspisOneTx.parseSummed_header [] p parsed).1).1
  simp at len

/-- Direct pre-sampling of ONE cell of the same oracle bounds the fixture;
no independent-campaign or conditional salt experiment is substituted. -/
theorem fixture_reuse_bound (input : Input) (D : LiteralByteProtocol.Decoder) :
    Round154.mass (Round158.campaign input D) (Round56.Reuse D) ≤
      1 / (Fintype.card State : ℚ) := by
  unfold Round154.mass
  rw [Round102.presample_cell _ emptyTable Round158.probe rfl]
  have upper : ∀ value : State,
      lazyMean (Round104.materialize (Round158.campaign input D))
        (put emptyTable Round158.probe value)
        (fun r => if Round56.Reuse D r.2 then (1:ℚ) else 0) ≤
          (if value = 0 then (1:ℚ) else 0) := by
    intro value
    apply Round102.lazyMean_bound
    intro H
    rw [Round104.materialize_eval]
    let K := complete (put emptyTable Round158.probe value) H
    have atProbe : K Round158.probe = value := by simp [K,complete,put]
    change (if Round56.Reuse D (run K (Round158.campaign input D)) then (1:ℚ) else 0) ≤ _
    by_cases hit : Round56.Reuse D (run K (Round158.campaign input D))
    · have zero : value = 0 := atProbe.symm.trans (fixture_reuse_gate input D K hit)
      simp only [if_pos hit,if_pos zero,le_refl]
    · simp only [if_neg hit]
      split <;> norm_num
  exact (FS.mean_mono upper).trans (le_of_eq (by simp [AspisV8R19.OracleResampling.mean]))

/-- Round158 meets the new numerical ReuseTarget with a strictly smaller
fixture-specific estimate. It is not claimed to satisfy ParsedLeafInventory
or FreshSaltInventory. The old fixture uses indexed deterministic salts. -/
theorem round158_reuse (D : LiteralByteProtocol.Decoder) :
    Round154.ReuseTarget (Round158.T D) D (Round160.duplicateEps Round160.leafCensus) := by
  apply (fixture_reuse_bound (Round158.acceptedInput D) D).trans
  unfold Round160.duplicateEps
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num [Round160.leafCensus,Nat.choose_two_right]

theorem round158_average (D : LiteralByteProtocol.Decoder) :
    Round154.AverageReuseTarget (fun _ : Unit => Round158.T D) D
      (Round160.duplicateEps Round160.leafCensus) := by
  change AspisV8R19.OracleResampling.mean (fun _ : Unit =>
    Round154.mass (Round158.T D) (Round56.Reuse D)) ≤ _
  rw [AspisV8R19.OracleResampling.mean_const]
  exact round158_reuse D

#print axioms fixture_reuse_gate
#print axioms fixture_reuse_bound
#print axioms round158_reuse
#print axioms round158_average
end AspisRR.Round161
end
