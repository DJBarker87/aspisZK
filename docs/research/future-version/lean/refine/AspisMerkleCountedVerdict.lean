import AspisMerkleCountedRefine
import AspisMerkleVerdict

/-! The literal counted-verifier/verdict composition on every byte slice. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

def countedVerdictCall (H : Oracle) (root : DigestBytes) (idx : Indices)
    (val : Digests) (n : Usize) (slot : Slice U8) : Result MerkleResult := do
  let (counted,_,_) ← aspis_r1_cost_probe.multiproof.verify_counting_merged
    (dig H) () root idx val n slot
  aspis_r1_cost_probe.verifier.candidate.merkle_verdict counted slot

theorem countedVerdictCall_model
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (root : DigestBytes) (idx : Indices) (val : Digests)
    (n : Usize) (slot : Slice U8) (bound : n.val ≤ 22) :
    countedVerdictCall H root idx val n slot = .ok (
      if AspisOneTx.wellFormedB 22 ((livePrefix idx val n.val).map Prod.fst) then
        match (eval H (runLevels 18 (livePrefix idx val n.val) (slot.val.map byteOf))).2 with
        | none => .Err aspis_r1_cost_probe.verifier.Error.Parse
        | some (out,_) =>
          let padding := fullWordsPrefix
            (slot.val.drop (32 * nodeCount 18 ((livePrefix idx val n.val).map Prod.fst)))
          if padding ≠ List.replicate padding.length 0#u8 then
            .Err aspis_r1_cost_probe.verifier.Error.Parse
          else if rootMatches (stateOf root) out then .Ok ()
            else .Err aspis_r1_cost_probe.verifier.Error.Merkle
      else .Err aspis_r1_cost_probe.verifier.Error.Merkle) := by
  have counted := verify_counting_merged_model H root idx val n slot bound
  by_cases good : AspisOneTx.wellFormedB 22 ((livePrefix idx val n.val).map Prod.fst)
  · simp only [if_pos good] at counted ⊢
    cases outcome : (eval H (runLevels 18 (livePrefix idx val n.val) (slot.val.map byteOf))).2 with
    | none =>
      rw [outcome] at counted
      obtain ⟨idx',val',source⟩ := counted
      simp only [countedVerdictCall,source,bind_ok,Aeneas.Std.uncurry,
        merkle_verdict_refines ContractAny]
    | some result =>
      rcases result with ⟨out,remaining⟩
      simp only [outcome]
      rw [outcome] at counted
      obtain ⟨idx',val',n',used,source,represented,length,bound',available,count,bytes⟩ := counted
      have availableCount : 32 * nodeCount 18 ((livePrefix idx val n.val).map Prod.fst) ≤ slot.val.length := by omega
      simp only [countedVerdictCall,source,bind_ok,Aeneas.Std.uncurry,
        merkle_verdict_refines ContractAny,count,if_pos availableCount]
  · simp only [if_neg good] at counted ⊢
    simp only [countedVerdictCall,counted,bind_ok,Aeneas.Std.uncurry,
      merkle_verdict_refines ContractAny]

#print axioms countedVerdictCall_model
end AspisRefine.Merkle
end
