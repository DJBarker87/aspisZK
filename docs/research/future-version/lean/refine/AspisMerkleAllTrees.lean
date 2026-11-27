import AspisMerkleTreeRefine
import AspisParserControl

/-! Composition of the three actual tree calls. Carrier identification is
explicit here; this helper is not the Context-guarded endpoint. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortBatchDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- Shared non-folded keys are computed once by merged_merkle. The local
keyTreeCall wrappers may compute them again, with the identical pure result. -/
theorem merged_merkle_tree_calls (H : Oracle) (proof : Slice U8)
    (p : verifier.Prepared) (q : Fin 22 → Fin 262144) (r0 r1 r2 : DigestBytes)
    (hq : p.queries = queriesOf q)
    (hr0 : Array.index_usize p.roots 0#usize = .ok r0)
    (hr1 : Array.index_usize p.roots 1#usize = .ok r1) :
    verifier.candidate.one_tx.merged_merkle (dig H) proof p r2 () = .ok (.Ok ()) ↔
      keyTreeCall H proof q r0 0#usize = .ok (.Ok ()) ∧
      keyTreeCall H proof q r1 1#usize = .ok (.Ok ()) ∧
      keyTreeCall H proof q r2 2#usize = .ok (.Ok ()) := by
  obtain ⟨keys,hkeys,_⟩ := Parser.result_of_spec _ _
    (merged_keys_values (queriesOf q) false)
  obtain ⟨folded,hfolded,_⟩ := Parser.result_of_spec _ _
    (merged_keys_values (queriesOf q) true)
  simp only [verifier.candidate.one_tx.merged_merkle,hq,hkeys,hr0,bind_ok,
    keyTreeCall,show decide ((0#usize).val = 2) = false from rfl,
    show decide ((1#usize).val = 2) = false from rfl,
    show decide ((2#usize).val = 2) = true from rfl,hfolded]
  cases h0 : verifier.candidate.one_tx.merged_tree (dig H) proof keys r0 0#usize () with
  | vis e k => simp [h0]
  | div => simp [h0]
  | ret v0 =>
    cases v0 with
    | Err e => simp [h0,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,hr1]
      cases h1 : verifier.candidate.one_tx.merged_tree (dig H) proof keys r1 1#usize () with
      | vis e k => simp [h1]
      | div => simp [h1]
      | ret v1 =>
        cases v1 with
        | Err e => simp [h1,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok u =>
          cases u
          simp [core.result.Result.Insts.CoreOpsTry.branch,hfolded]

/-- Value-level three-slot refinement. The only nonlogical contract is the
named iterator trust-row contract already used for each tree's padding test. -/
theorem merged_merkle_verifyMergedAll
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (proof : Slice U8) (parsed : Parsed) (p : verifier.Prepared)
    (q : Fin 22 → Fin 262144) (wire : parsed.wire = proof.val.map byteOf)
    (hq : p.queries = queriesOf q)
    (hr0 : Array.index_usize p.roots 0#usize = .ok (bytesOf (committedRoot parsed 0)))
    (hr1 : Array.index_usize p.roots 1#usize = .ok (bytesOf (committedRoot parsed 1))) :
    verifier.candidate.one_tx.merged_merkle (dig H) proof p
        (bytesOf (committedRoot parsed 2)) () = .ok (.Ok ()) ↔
      (eval H (AspisOneTx.verifyMergedAll parsed q)).2 = true := by
  have t0 := keyTreeCall_verifyMerged ContractAny H proof parsed q wire 0#usize (by decide)
  have t1 := keyTreeCall_verifyMerged ContractAny H proof parsed q wire 1#usize (by decide)
  have t2 := keyTreeCall_verifyMerged ContractAny H proof parsed q wire 2#usize (by decide)
  change (keyTreeCall H proof q (bytesOf (committedRoot parsed 0)) 0#usize = .ok (.Ok ()) ↔
    (eval H (AspisOneTx.verifyMerged parsed q 0)).2 = true) at t0
  change (keyTreeCall H proof q (bytesOf (committedRoot parsed 1)) 1#usize = .ok (.Ok ()) ↔
    (eval H (AspisOneTx.verifyMerged parsed q 1)).2 = true) at t1
  change (keyTreeCall H proof q (bytesOf (committedRoot parsed 2)) 2#usize = .ok (.Ok ()) ↔
    (eval H (AspisOneTx.verifyMerged parsed q 2)).2 = true) at t2
  rw [merged_merkle_tree_calls H proof p q _ _ _ hq hr0 hr1,t0,t1,t2]
  simp only [AspisOneTx.verifyMergedAll,AspisOneTx.mergedPrograms,List.map_cons,
    List.map_nil,OraclePortShortCircuit.short,AspisV8R19.OracleProgramOps.eval_bind]
  cases h0 : (eval H (AspisOneTx.verifyMerged parsed q 0)).2 <;>
    cases h1 : (eval H (AspisOneTx.verifyMerged parsed q 1)).2 <;>
    cases h2 : (eval H (AspisOneTx.verifyMerged parsed q 2)).2 <;>
    simp [h0,h1,h2,eval,AspisV8R19.OracleProgramOps.eval_bind]

#print axioms merged_merkle_tree_calls
#print axioms merged_merkle_verifyMergedAll
end AspisRefine.Merkle
end
