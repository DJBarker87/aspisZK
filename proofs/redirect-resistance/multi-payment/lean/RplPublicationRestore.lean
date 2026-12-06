import RplTaskSelection

/-! Restoring a reader restores the generated publication, once the untouched
roots and salts are retained. Field records and positions are fixed. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close PTOP.ProtocolRecords PTOP.LateRowsPivot
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] PModel.offset

theorem replacePublication_pubOf {F E : Type} [Field F] [Field E]
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (tr tr' : TreeReader) (fields : Full F E 10 64 22)
    (roots : ∀ u : Fin 3,
      tr' (treeSlot u treeHeightX 0).1 (treeSlot u treeHeightX 0).2 =
        tr (treeSlot u treeHeightX 0).1 (treeSlot u treeHeightX 0).2)
    (salts : ∀ i : Fin 22,
      tr' .c1Salts (2*qs.getD i.val 0+1) = tr .c1Salts (2*qs.getD i.val 0+1) ∧
      tr' .c2Salts (2*qs.getD i.val 0+1) = tr .c2Salts (2*qs.getD i.val 0+1) ∧
      tr' .opening (10+(2*(qs.getD i.val 0/4)+1)) = tr .opening (10+(2*(qs.getD i.val 0/4)+1))) :
    replacePublication tr (pubOf50 g rep ext qs tr' fields) = pubOf50 g rep ext qs tr fields := by
  have h0 := roots 0
  have h1 := roots 1
  have h2 := roots 2
  simp [treeSlot, rootValueSlots, treeHeightX] at h0 h1 h2
  unfold replacePublication pubOf50
  dsimp only
  simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, h0, h1, h2]
  congr 1
  simp only [openingsOf50, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext i
  have hz : PModel.offset 18 0 = 0 := by unfold PModel.offset; rfl
  simpa [replaceOpening, treeSlot, rootValueSlots, treeHeightX, hz,
    List.getD_eq_getElem?_getD, Nat.add_assoc] using (salts i)

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.replacePublication_pubOf
