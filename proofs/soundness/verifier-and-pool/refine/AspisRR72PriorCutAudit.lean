import AspisRR72ChronologicalCandidates

/-! Prior inventories at actual query cuts, and the obstruction to promoting
final-history coverage to those inventories. No accepted-context counterexample
or conditional challenge law is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round72
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4
variable {O : Type}
attribute [local instance] Classical.propDecidable

/-- The same Round71 cap applies to the genuinely PRIOR calls, without
identifying that inventory with the larger final-history inventory. -/
theorem prior_cap (H : Bytes → State) (T : Trace SRun O) (f : QueryCut)
    (member : f ∈ cuts H T [] [])
    (budget : ∀ v ∈ (VisitTrace.run H T).2.2.2, Round71.OpeningBudget v.call.privateRun)
    (id : CommitmentId) (kind : Nat) :
    (Round70.pullback kind (Round69.openedPositions f.beforeCalls f.beforeCalls.length id)).card ≤
      264 * Round71.k f.beforeCalls f.beforeCalls.length id := by
  obtain ⟨suffix,eq⟩ := (cut_prefix H T [] [] f member).2
  have budgets : ∀ v ∈ f.beforeCalls, Round71.OpeningBudget v.call.privateRun := by
    intro v hv
    apply budget v
    have all : (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix := by simpa using eq
    rw [all]
    exact List.mem_append_left suffix hv
  exact Round71.historical_cap f.beforeCalls f.beforeCalls.length id kind budgets

/-- Operational traversal: the only source premise here is the existing
Round71 syntactic source-opening budget. -/
theorem operational_prior_cap {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Seed) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (f : QueryCut) (id : CommitmentId) (kind : Nat) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    f ∈ cuts H T [] [] →
    (Round70.pullback kind (Round69.openedPositions f.beforeCalls f.beforeCalls.length id)).card ≤
      264 * Round71.k f.beforeCalls f.beforeCalls.length id := by
  intro T member
  exact prior_cap H T f member
    (Round71.operational_budgets H sample code sourceBudget nc pc adv D) id kind

/-- A local trace diagnostic, NOT a counterexample under the complete
accepted operational premises. A later opening changes the final inventory
but not the inventory before an earlier query. -/
theorem later_inventory (H : Bytes → State) (x : Public) (l : Leaf) (a : Bytes) :
    let v := Round56.shown x l
    let T : Trace SRun Unit := .ask .adversary a (fun _ =>
      .visit v.publicInput v.history v.call (.done ()))
    ∃ f, paid H T = [f] ∧ f.beforeCalls = [] ∧
      ¬ Round69.Available' f.beforeCalls f.beforeCalls.length l.instanceId l.position ∧
      Round69.Available' (VisitTrace.run H T).2.2.2
        (VisitTrace.run H T).2.2.2.length l.instanceId l.position := by
  intro v T
  refine ⟨⟨.adversary,a,H a,[],[]⟩,?_,rfl,Round69.violator _ _,?_⟩
  · simp [paid,T,cuts]
  · change Round69.Available' [Round56.shown x l] 1 l.instanceId l.position
    exact Round69.satisfier x l

#print axioms prior_cap
#print axioms operational_prior_cap
#print axioms later_inventory
end AspisRR.Round72
end
