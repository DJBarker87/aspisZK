import RplPreservedFields

/-! The task list of a generated publication depends on its field record,
positions and salts, and ignores all tree labels, including roots. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close ManySpend.RplCoupling
open PTOP PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000

section Publication
variable {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (tr tr' : TreeReader) (fields : Full F E 10 64 22)

/-- Complete leaf tasks are unchanged when only tree labels change. -/
theorem leafTasks_pubOf_congr
    (salts : ∀ i : Fin 22,
      tr .c1Salts (2*qs.getD i.val 0+1) = tr' .c1Salts (2*qs.getD i.val 0+1) ∧
      tr .c2Salts (2*qs.getD i.val 0+1) = tr' .c2Salts (2*qs.getD i.val 0+1) ∧
      tr .opening (10+(2*(qs.getD i.val 0/4)+1)) = tr' .opening (10+(2*(qs.getD i.val 0/4)+1))) :
    leafTasks (pubOf50 g rep ext qs tr fields) = leafTasks (pubOf50 g rep ext qs tr' fields) := by
  unfold leafTasks
  apply congrArg List.flatten
  simp only [pubOf50, openingsOf50, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext i
  apply List.map_congr_left
  intro t ht
  fin_cases t
  · simpa [opening, List.getD_eq_getElem?_getD] using (salts i).1
  · simpa [opening, List.getD_eq_getElem?_getD] using (salts i).2.1
  · simpa [opening, List.getD_eq_getElem?_getD] using (salts i).2.2

theorem levelTasks_pubOf_congr (l : Nat) :
    levelTasks (pubOf50 g rep ext qs tr fields) l =
      levelTasks (pubOf50 g rep ext qs tr' fields) l := by
  unfold levelTasks
  apply congrArg List.flatten
  simp only [pubOf50, openingsOf50, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext i
  apply List.map_congr_left
  intro t ht
  fin_cases t <;> simp [opening]

theorem treeTasks_pubOf_congr
    (salts : ∀ i : Fin 22,
      tr .c1Salts (2*qs.getD i.val 0+1) = tr' .c1Salts (2*qs.getD i.val 0+1) ∧
      tr .c2Salts (2*qs.getD i.val 0+1) = tr' .c2Salts (2*qs.getD i.val 0+1) ∧
      tr .opening (10+(2*(qs.getD i.val 0/4)+1)) = tr' .opening (10+(2*(qs.getD i.val 0/4)+1))) :
    treeTasks (pubOf50 g rep ext qs tr fields) = treeTasks (pubOf50 g rep ext qs tr' fields) := by
  unfold treeTasks
  rw [leafTasks_pubOf_congr g rep ext qs tr tr' fields salts]
  apply congrArg (List.append (leafTasks (pubOf50 g rep ext qs tr' fields)))
  apply congrArg List.flatten
  apply List.map_congr_left
  intro l hl
  exact levelTasks_pubOf_congr g rep ext qs tr tr' fields (l+1)

end Publication

section Generated
variable {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (fields : Full F E 10 64 22)
    (D : Finset Bytes) (blocked : Finset ↥D) (t : FiniteTable D (publicTRPositions qs))
set_option hygiene false in
local notation "old" => finiteReader (publicTRPositions qs) (seedPart t)
set_option hygiene false in
local notation "pub" => pubOf50 g rep ext qs old fields
set_option hygiene false in
local notation "tasks" => List.dedup (treeTasks pub)
attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier

/-- The generated map leaves its own complete task list unchanged. This is
stronger than address-before-own-label, and includes deduplication data. -/
theorem generatedSwap_keeps_tasks
    (cover : taskAddressCarrier (publicTRPositions qs) tasks ⊆ D)
    (bounded : OpeningPositionsBounded pub) :
    treeTasks (pubOf50 g rep ext qs
      (finiteReader (publicTRPositions qs)
        (seedPart (generatedSwap g rep ext qs old fields D blocked cover t))) fields) = treeTasks pub := by
  symm
  apply treeTasks_pubOf_congr
  intro i
  have hi : qs.getD i.val 0 < 2^treeHeightX :=
    bounded _ (List.mem_ofFn.mpr ⟨i,rfl⟩) 0
  refine ⟨?_,?_,?_⟩
  · exact (generatedSwap_keeps_salt g rep ext qs old fields D blocked cover bounded t 0 _ hi).symm
  · exact (generatedSwap_keeps_salt g rep ext qs old fields D blocked cover bounded t 1 _ hi).symm
  · exact (generatedSwap_keeps_salt g rep ext qs old fields D blocked cover bounded t 2 _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hi)).symm

end Generated
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.leafTasks_pubOf_congr
#print axioms ManySpend.Rpl.levelTasks_pubOf_congr
#print axioms ManySpend.Rpl.treeTasks_pubOf_congr
#print axioms ManySpend.Rpl.generatedSwap_keeps_tasks
