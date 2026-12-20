import E2EHarvestRichNodeAvailability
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

def rejectedTree (live : Live) (slot : Slice U8) : Result MerkleResult :=
  if AspisOneTx.wellFormedB 22 (live.map Prod.fst) then
    let used := 32 * nodeCount 18 (live.map Prod.fst)
    let pad := fullWordsPrefix (slot.val.drop used)
    if used ≤ slot.val.length then
      if pad ≠ List.replicate pad.length 0#u8 then .ok (.Err verifier.Error.Parse)
      else .ok (.Err verifier.Error.Merkle)
    else .ok (.Err verifier.Error.Parse)
  else .ok (.Err verifier.Error.Merkle)

theorem counted_rejection (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (root : DigestBytes) (idx : Indices) (val : Digests)
    (n : Usize) (slot : Slice U8) (bound : n.val ≤ 22)
    (bad : countedVerdictCall H root idx val n slot ≠ .ok (.Ok ())) :
    countedVerdictCall H root idx val n slot = rejectedTree (livePrefix idx val n.val) slot := by
  rw [countedVerdictCall_model contract H root idx val n slot bound] at bad ⊢
  unfold rejectedTree
  by_cases good : AspisOneTx.wellFormedB 22 ((livePrefix idx val n.val).map Prod.fst)
  · simp only [if_pos good] at bad ⊢
    by_cases space : 32 * nodeCount 18 ((livePrefix idx val n.val).map Prod.fst) ≤ slot.val.length
    · obtain ⟨xs,ys,hs⟩ := levels_available 18 H (livePrefix idx val n.val) (slot.val.map byteOf) (by simpa)
      simp only [hs,if_pos space] at bad ⊢
      split
      · rfl
      · split
        · rename_i zero yes
          exact False.elim (bad (by rw [if_neg zero,if_pos yes]))
        · rfl
    · have short : (eval H (runLevels 18 (livePrefix idx val n.val) (slot.val.map byteOf))).2 = none := by
        cases h : (eval H (runLevels 18 (livePrefix idx val n.val) (slot.val.map byteOf))).2 with
        | none => rfl
        | some pair =>
          exact False.elim (space (by simpa using runLevels_available 18 H (livePrefix idx val n.val) _ pair.1 pair.2 h))
      simp only [if_neg space,short]
  · simp only [if_neg good]

#print axioms counted_rejection

end AspisE2E.PortH.G1.Labelled
