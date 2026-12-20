import E2EHarvestRichTreeReplay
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

theorem merged_replay (H K : Oracle) (proof : Slice U8)
    (p : verifier.Prepared) (q : Fin 22 → Fin 262144) (r0 r1 r2 : DigestBytes)
    (hq : p.queries = queriesOf q)
    (hr0 : Array.index_usize p.roots 0#usize = .ok r0)
    (hr1 : Array.index_usize p.roots 1#usize = .ok r1)
    (e0 : keyTreeCall H proof q r0 0#usize = keyTreeCall K proof q r0 0#usize)
    (e1 : keyTreeCall H proof q r0 0#usize = .ok (.Ok ()) →
      keyTreeCall H proof q r1 1#usize = keyTreeCall K proof q r1 1#usize)
    (e2 : keyTreeCall H proof q r0 0#usize = .ok (.Ok ()) →
      keyTreeCall H proof q r1 1#usize = .ok (.Ok ()) →
      keyTreeCall H proof q r2 2#usize = keyTreeCall K proof q r2 2#usize) :
    merged_merkle (dig H) proof p r2 () = merged_merkle (dig K) proof p r2 () := by
  obtain ⟨keys,hkeys,_⟩ := Parser.result_of_spec _ _ (merged_keys_values (queriesOf q) false)
  obtain ⟨folded,hfolded,_⟩ := Parser.result_of_spec _ _ (merged_keys_values (queriesOf q) true)
  simp only [merged_merkle,hq,hkeys,hr0,hr1,bind_ok,keyTreeCall,
    show decide ((0#usize).val = 2) = false from rfl,
    show decide ((1#usize).val = 2) = false from rfl,
    show decide ((2#usize).val = 2) = true from rfl,hfolded] at e0 e1 e2 ⊢
  rw [← e0]
  by_contra ne
  obtain ⟨v,hv,ne⟩ := fork_bind ne
  cases v with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at ne
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,hr1] at ne
    rw [← e1 hv] at ne
    obtain ⟨w,hw,ne⟩ := fork_bind ne
    cases w with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at ne
    | Ok u =>
      cases u
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,hfolded,e2 hv hw,ne_eq,not_true_eq_false] at ne

#print axioms merged_replay

end AspisE2E.PortH.G1.Labelled
