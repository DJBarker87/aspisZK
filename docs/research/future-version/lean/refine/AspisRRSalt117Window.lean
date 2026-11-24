import AspisRR133WindowBudget

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt117
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- A fixed stored byte string contains one of B independent uniform labels
with at most its number of 32-byte windows times B over the label space. -/
theorem fixed_stored_windows (B : Nat) (stored : Bytes) :
    mean (fun labels : Fin B → State =>
      if ∃ i, Round56.SuppliedLabel stored (labels i) then (1:ℚ) else 0) ≤
      ((stored.length - 31 : Nat) : ℚ) * B / (2:ℚ)^256 := by
  have h := Round133.fixed_windows B [(VisitTrace.Origin.verifier, stored)]
  have events (labels : Fin B → State) :
      (∃ i input origin, (origin,input) ∈ [(VisitTrace.Origin.verifier,stored)] ∧
        Round133.QueryOrigin origin ∧ Round56.SuppliedLabel input (labels i)) ↔
      ∃ i, Round56.SuppliedLabel stored (labels i) := by
    constructor
    · rintro ⟨i,input,origin,mem,_,hit⟩
      simp only [List.mem_singleton,Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,rfl⟩
      exact ⟨i,hit⟩
    · rintro ⟨i,hit⟩
      exact ⟨i,stored,.verifier,by simp,Or.inr rfl,hit⟩
  simpa [events, Round133.W, Round133.QueryOrigin] using h

#print axioms fixed_stored_windows
end AspisRR.RoundSalt117
end
