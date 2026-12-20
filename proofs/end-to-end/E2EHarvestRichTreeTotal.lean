import E2EHarvestRichContextOutcome
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

open verifier.candidate.one_tx

def treeStatus (r : Result MerkleResult) : Prop :=
  r = .ok (.Ok ()) ∨ r = .ok (.Err verifier.Error.Parse) ∨ r = .ok (.Err verifier.Error.Merkle)

theorem tree_total (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (proof : Slice U8) (p : Parsed) (q : Fin 22 → Fin 262144)
    (wire : p.wire = proof.val.map byteOf) (root : DigestBytes)
    (tree : Usize) (kind : tree.val ≤ 2) (len : proof.val.length = 55815) :
    treeStatus (keyTreeCall H proof q root tree) := by
  unfold treeStatus
  apply or_iff_not_imp_left.mpr
  intro bad
  have space : (layoutStop tree).val ≤ proof.val.length := by
    rw [len]
    rcases tree_cases tree kind with rfl | rfl | rfl <;> decide
  rw [tree_rejection contract H proof p q wire root tree kind (by omega) bad]
  split
  · exact Or.inr rfl
  · rw [ite_eq_left space]
    dsimp only [rejectedTree]
    split_ifs <;> simp

theorem auth_total (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    treeStatus (joinMerkle (dig H) pub proof () .NONE p) := by
  obtain ⟨wire,len⟩ := Merkle.context_wire_length D X pub proof H mpub parsed p g q i ctx
  obtain ⟨q',dec,hq⟩ := Merkle.context_native_queries D X pub proof H mpub parsed p g q i ctx
  have eq := Option.some.inj (dec.symm.trans (Messages.DigFact_queryIdentity D X pub proof H mpub parsed p g q i ctx))
  subst q'
  obtain ⟨hr0,hr1⟩ := Merkle.context_model_roots D X pub proof H mpub parsed p g q i ctx
  rw [joinMerkle_folded_root pub proof H parsed p wire (by omega)]
  have h0 := tree_total contract H proof parsed q wire (bytesOf (committedRoot parsed 0)) 0#usize (by decide) len
  have h1 := tree_total contract H proof parsed q wire (bytesOf (committedRoot parsed 1)) 1#usize (by decide) len
  have h2 := tree_total contract H proof parsed q wire (bytesOf (committedRoot parsed 2)) 2#usize (by decide) len
  obtain ⟨keys,hkeys,_⟩ := Parser.result_of_spec _ _ (merged_keys_values (queriesOf q) false)
  obtain ⟨folded,hfolded,_⟩ := Parser.result_of_spec _ _ (merged_keys_values (queriesOf q) true)
  simp only [merged_merkle,hq,hkeys,hr0,hr1,bind_ok,keyTreeCall,
    show decide ((0#usize).val = 2) = false from rfl,
    show decide ((1#usize).val = 2) = false from rfl,
    show decide ((2#usize).val = 2) = true from rfl,hfolded] at h0 h1 h2 ⊢
  rcases h0 with h|h|h <;> rw [h] <;>
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,hr1]
  · rcases h1 with k|k|k <;> rw [k] <;>
      simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,hfolded]
    · rcases h2 with t|t|t <;> rw [t] <;>
        simp [treeStatus,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

#print axioms auth_total

end AspisE2E.PortH.G1.Labelled
