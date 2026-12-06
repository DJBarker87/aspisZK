import RplAdaptiveGeneratedSwap
import RplFiniteReadback

noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close ManySpend.RplCoupling ManySpend.FiniteTree ManySpend.TraceFold
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000

section Generated
variable {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (fields : Full F E 10 64 22)
    (D : Finset Bytes) (blocked : Finset ↥D) (t : FiniteTable D (publicTRPositions qs))
set_option hygiene false in
local notation "C" => publicTRPositions qs
set_option hygiene false in
local notation "old" => finiteReader C (seedPart t)
set_option hygiene false in
local notation "pub" => pubOf50 g rep ext qs old fields
set_option hygiene false in
local notation "tasks" => treeTasks pub
attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier

/-- Full forward reads recover the original reader after the actual generated
finite map, even though the program regenerates its task list from the new seed. -/
theorem generatedSwap_readTasks (cover : taskAddressCarrier C (List.dedup tasks) ⊆ D)
    (bounded : OpeningPositionsBounded pub) (coherent : TargetCoherent tasks)
    (outside : Bytes → State)
    (distinct : ((List.dedup tasks).map (fun a => a.address old)).Nodup)
    (fresh : ∀ a ∈ tasks, a.address old ∉ blocked.image Subtype.val) :
    let m := generatedSwap g rep ext qs old fields D blocked cover t
    evalProgram (extendTable D outside (oraclePart m))
      (readTasks (treeTasks (pubOf50 g rep ext qs (finiteReader C (seedPart m)) fields))
        (finiteReader C (seedPart m))) = old := by
  dsimp only
  rw [generatedSwap_keeps_tasks g rep ext qs fields D blocked t cover bounded]
  exact finiteTaskSwap_readTasks D C blocked tasks
    (fun a ha => treeTasks_target_mem g rep ext qs old fields a ha)
    (fun a ha r => cover (taskAddressCarrier_cover C (List.dedup tasks) a (List.mem_dedup.mpr ha) r))
    outside t (treeTasks_triangular pub bounded) coherent distinct fresh

theorem generatedSwap_readTasks_bind {R : Type}
    (cover : taskAddressCarrier C (List.dedup tasks) ⊆ D)
    (bounded : OpeningPositionsBounded pub) (coherent : TargetCoherent tasks)
    (outside : Bytes → State)
    (distinct : ((List.dedup tasks).map (fun a => a.address old)).Nodup)
    (fresh : ∀ a ∈ tasks, a.address old ∉ blocked.image Subtype.val)
    (next : TreeReader → HonestCall.Program Bytes State R) :
    let m := generatedSwap g rep ext qs old fields D blocked cover t
    evalProgram (extendTable D outside (oraclePart m))
      ((readTasks (treeTasks (pubOf50 g rep ext qs (finiteReader C (seedPart m)) fields))
        (finiteReader C (seedPart m))).bind next) =
    evalProgram (extendTable D outside (oraclePart m)) (next old) := by
  dsimp only
  rw [evalProgram_bind, generatedSwap_readTasks g rep ext qs fields D blocked t cover
    bounded coherent outside distinct fresh]

end Generated
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.generatedSwap_readTasks
#print axioms ManySpend.Rpl.generatedSwap_readTasks_bind
