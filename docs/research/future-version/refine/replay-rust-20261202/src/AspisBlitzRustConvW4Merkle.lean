import AspisMerkleAllTrees

/-! Reverse directions of the existing Merkle equivalences, on their actual
wire, query, and root representation domains. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortBatchDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRefine AspisRefine.Merkle

theorem merkle_tree_converse
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (proof : Slice U8) (parsed : Parsed)
    (q : Fin 22 → Fin 262144) (wire : parsed.wire = proof.val.map byteOf)
    (tree : Usize) (bound : tree.val ≤ 2)
    (model : (eval H (AspisOneTx.verifyMerged parsed q tree.val)).2 = true) :
    keyTreeCall H proof q (bytesOf (committedRoot parsed tree.val)) tree = .ok (.Ok ()) :=
  (keyTreeCall_verifyMerged contract H proof parsed q wire tree bound).2 model

theorem merkle_all_converse
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (proof : Slice U8) (parsed : Parsed) (p : verifier.Prepared)
    (q : Fin 22 → Fin 262144) (wire : parsed.wire = proof.val.map byteOf)
    (hq : p.queries = queriesOf q)
    (hr0 : Array.index_usize p.roots 0#usize = .ok (bytesOf (committedRoot parsed 0)))
    (hr1 : Array.index_usize p.roots 1#usize = .ok (bytesOf (committedRoot parsed 1)))
    (model : (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true) :
    verifier.candidate.one_tx.merged_merkle (dig H) proof p
      (bytesOf (committedRoot parsed 2)) () = .ok (.Ok ()) :=
  (merged_merkle_verifyMergedAll contract H proof parsed p q wire hq hr0 hr1).2 model

#check merkle_tree_converse
#print axioms merkle_tree_converse
#check merkle_all_converse
#print axioms merkle_all_converse
end AspisBlitzRustConvW4
end
