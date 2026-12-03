import RplGeneratedSwap
import RplUntouchedSlots

/-! Finite generated swaps preserve all seed coordinates outside their target
list, in particular roots and salts. This is a pointwise statement. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open ManySpend.RplCoupling ManySpend.RplOrdered V1Close
open PTOP PTOP.ProtocolRecords PTOP.LateRowsPivot PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem finiteTaskSwap_seed_other (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (t : FiniteTable D C) (c : ↥C) (other : ∀ a ∈ tasks, c.val ≠ a.target) :
    seedPart (finiteTaskSwap D C blocked tasks targets cover t) c = seedPart t c := by
  apply reverseApply_preserves _ tasks.attach (fun x => seedPart x c)
  intro a ha x
  unfold guardedMove
  split
  · rfl
  · exact moveLabel_seed_other
      (fun y : FiniteTable D C => finiteTaskAddress D C a.val (cover a.val a.property) (seedPart y))
      (⟨a.val.target, targets a.val a.property⟩ : ↥C) c x
      (fun h => other a.val a.property (congrArg Subtype.val h))

theorem finiteTaskSwap_reader_other (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (t : FiniteTable D C) (s : Slot) (other : ∀ a ∈ tasks, s ≠ a.target) :
    finiteSeed C (seedPart (finiteTaskSwap D C blocked tasks targets cover t)) s =
      finiteSeed C (seedPart t) s := by
  dsimp only [finiteSeed, flatReader, finiteReader]
  split
  · rename_i hs
    exact finiteTaskSwap_seed_other D C blocked tasks targets cover t ⟨s,hs⟩ other
  · rfl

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
attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier

theorem generatedSwap_keeps_root (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : taskAddressCarrier C tasks ⊆ D) (bounded : OpeningPositionsBounded pub)
    (t : FiniteTable D C) (u : Fin 3) :
    finiteSeed C (seedPart (generatedSwap g rep ext qs tr fields D blocked cover t))
      (treeSlot u treeHeightX 0) = finiteSeed C (seedPart t) (treeSlot u treeHeightX 0) := by
  unfold generatedSwap
  apply finiteTaskSwap_reader_other
  intro a ha
  exact (treeTasks_target_ne_root pub bounded a (List.mem_dedup.mp ha) u).symm

theorem generatedSwap_keeps_salt (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : taskAddressCarrier C tasks ⊆ D) (bounded : OpeningPositionsBounded pub)
    (t : FiniteTable D C) (u : Fin 3) (pos : Nat) (hpos : pos < 2^treeHeightX) :
    finiteSeed C (seedPart (generatedSwap g rep ext qs tr fields D blocked cover t))
      (saltSlot u pos) = finiteSeed C (seedPart t) (saltSlot u pos) := by
  unfold generatedSwap
  apply finiteTaskSwap_reader_other
  intro a ha
  obtain ⟨v,l,p,hl,hp,htarget⟩ := treeTasks_target_shape pub bounded a (List.mem_dedup.mp ha)
  rw [htarget]
  exact (treeSlot_ne_saltSlot v u l p pos hpos).symm

end Generated
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.finiteTaskSwap_seed_other
#print axioms ManySpend.Rpl.finiteTaskSwap_reader_other
#print axioms ManySpend.Rpl.generatedSwap_keeps_root
#print axioms ManySpend.Rpl.generatedSwap_keeps_salt
