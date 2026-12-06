import RplTaskCarrier
import RplFiniteTaskSwap

/-! Finite address carrier and mass-preserving coupling for a frozen generated
publication. The next obligation is to preserve the publication's structural
selection data when this map is applied to its sampled tree seed. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close ManySpend.RplCoupling
open PTOP PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- All addresses read by the frozen task list as its finite tree reader varies.
Only membership is used; this enormous finite set is never enumerated. -/
def taskAddressCarrier (C : Finset Slot) (tasks : List Task) : Finset Bytes :=
  Finset.univ.biUnion (fun tr : ↥C → State => tasks.toFinset.image
    (fun a => taskAddress a (finiteSeed C tr)))

theorem taskAddressCarrier_cover (C : Finset Slot) (tasks : List Task)
    (a : Task) (ha : a ∈ tasks) (tr : ↥C → State) :
    taskAddress a (finiteSeed C tr) ∈ taskAddressCarrier C tasks := by
  apply Finset.mem_biUnion.mpr
  refine ⟨tr, Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩

attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier

section Generated
variable {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (tr : TreeReader) (fields : Full F E 10 64 22)

set_option hygiene false in
local notation "pub" => pubOf50 g rep ext qs tr fields
set_option hygiene false in
local notation "tasks" => List.dedup (treeTasks pub)
set_option hygiene false in
local notation "C" => publicTRPositions qs

/-- Coverage survives deduplication; actual shared slots are moved once. -/
theorem generated_targets (a : Task) (ha : a ∈ tasks) : a.target ∈ C :=
  treeTasks_target_mem g rep ext qs tr fields a (List.mem_dedup.mp ha)

theorem generated_address_mem (D : Finset Bytes) (cover : taskAddressCarrier C tasks ⊆ D)
    (a : Task) (ha : a ∈ tasks) (r : ↥C → State) :
    taskAddress a (finiteSeed C r) ∈ D :=
  cover (taskAddressCarrier_cover C tasks a ha r)

def generatedSwap (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : taskAddressCarrier C tasks ⊆ D) : FiniteTable D C → FiniteTable D C :=
  finiteTaskSwap D C blocked tasks (generated_targets g rep ext qs tr fields)
    (generated_address_mem g rep ext qs tr fields D cover)

theorem generatedSwap_mass (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : taskAddressCarrier C tasks ⊆ D) (bounded : OpeningPositionsBounded pub)
    (test : FiniteTable D C → ℚ) :
    (∑ t, test (generatedSwap g rep ext qs tr fields D blocked cover t)) /
      Fintype.card (FiniteTable D C) = (∑ t, test t) / Fintype.card (FiniteTable D C) := by
  unfold generatedSwap
  apply finiteTaskSwap_mass
  intro a ha
  exact treeTasks_target_not_dependency pub bounded a (List.mem_dedup.mp ha)

theorem generatedSwap_preserves_reads (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : taskAddressCarrier C tasks ⊆ D) (t : FiniteTable D C) (q : ↥D) (hq : q ∈ blocked) :
    oraclePart (generatedSwap g rep ext qs tr fields D blocked cover t) q = oraclePart t q :=
  finiteTaskSwap_preserves_reads D C blocked tasks
    (generated_targets g rep ext qs tr fields)
    (generated_address_mem g rep ext qs tr fields D cover) t q hq

end Generated
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.taskAddressCarrier_cover
#print axioms ManySpend.Rpl.generated_targets
#print axioms ManySpend.Rpl.generated_address_mem
#print axioms ManySpend.Rpl.generatedSwap_mass
#print axioms ManySpend.Rpl.generatedSwap_preserves_reads
