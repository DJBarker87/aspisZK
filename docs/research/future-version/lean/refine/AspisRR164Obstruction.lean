import AspisRR164Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round164
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- A uniform label may be copied into publication, then into a query before
any suffix oracle answer. Uniform marginal sampling cannot justify treating
that input as fixed independently of the label. This refutes that inference,
not the corrected terminal_bound with its syntactic transport premise. -/
theorem publication_obstruction :
    mean (fun labels : Fin 1 → State =>
      if Round56.SuppliedLabel (bytes (labels 0)) (labels 0) then (1:ℚ) else 0) = 1 ∧
    (∀ labels : Fin 1 → State,
      Round133.W [(.adversary,bytes (labels 0))] = 1) ∧
    ¬ ((1:ℚ) ≤ 64 / (2:ℚ)^256) := by
  have hit (label : State) : Round56.SuppliedLabel (bytes label) label :=
    ⟨0,by simp [bytes_length],by simp [bytes_length]⟩
  refine ⟨?_,?_,by norm_num⟩
  · simp only [if_pos (hit _),mean_const]
  · intro labels
    simp [Round133.W,Round133.QueryOrigin,Round80.NonHonest,bytes_length]

/-- The universal stored-routing claim fails already for an unrestricted
submission with no issued suffix queries. No MissingLabelSHA2 witness or
acceptance is asserted by this small routing diagnostic. -/
theorem stored_routing_not_universal (o : Outcome) :
    ¬ StoredRouting (.done (o,false)) (fun z => z.1) := by
  intro routing
  obtain ⟨a,hit⟩ := routing (fun _ => 0)
  exact List.not_mem_nil hit

#print axioms publication_obstruction
#print axioms stored_routing_not_universal
end AspisRR.Round164
end
