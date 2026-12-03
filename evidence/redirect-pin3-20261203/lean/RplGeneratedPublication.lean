import RplGeneratedReadback
import RplPublicationRestore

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

/-- The repaired publication is exactly the original generated publication,
including roots, records, salts, positions and all opened sibling paths. -/
theorem generatedSwap_publication (cover : taskAddressCarrier C (List.dedup tasks) ⊆ D)
    (bounded : OpeningPositionsBounded pub) (coherent : TargetCoherent tasks)
    (outside : Bytes → State)
    (distinct : ((List.dedup tasks).map (fun a => a.address old)).Nodup)
    (fresh : ∀ a ∈ tasks, a.address old ∉ blocked.image Subtype.val) :
    let m := generatedSwap g rep ext qs old fields D blocked cover t
    let pub' := pubOf50 g rep ext qs (finiteReader C (seedPart m)) fields
    replacePublication (evalProgram (extendTable D outside (oraclePart m))
      (readTasks (treeTasks pub') (finiteReader C (seedPart m)))) pub' = pub := by
  dsimp only
  rw [generatedSwap_readTasks g rep ext qs fields D blocked t cover bounded coherent outside distinct fresh]
  apply replacePublication_pubOf
  · intro u
    exact generatedSwap_keeps_root g rep ext qs old fields D blocked cover bounded t u
  · intro i
    have hi : qs.getD i.val 0 < 2^PTOP.ComposeReplayX.treeHeightX :=
      bounded _ (List.mem_ofFn.mpr ⟨i,rfl⟩) 0
    refine ⟨?_,?_,?_⟩
    · exact generatedSwap_keeps_salt g rep ext qs old fields D blocked cover bounded t 0 _ hi
    · exact generatedSwap_keeps_salt g rep ext qs old fields D blocked cover bounded t 1 _ hi
    · exact generatedSwap_keeps_salt g rep ext qs old fields D blocked cover bounded t 2 _
        (lt_of_le_of_lt (Nat.div_le_self _ _) hi)

end Generated
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.generatedSwap_publication
