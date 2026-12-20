import E2EHarvestRichPreparedFork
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

def alignedAt (H : Oracle) (p : r1_wire.Prefix) (init : State) (n : Nat) (t : T) : Prop :=
  t.next_row.val = n ∧ FinalRows.stateOfBytes t.state = recordState H p n init

def recordAgreement (H K : Oracle) (p : r1_wire.Prefix) (init : State) : Prop :=
  ∀ (i : U8), i.val < 27 → blockAgreement H K (RawTranscriptFrameBytes.absorb
    (recordState H p i.val init) i.val (codecModelBytes (recordAt p i)))

theorem records_match (H K : Oracle) (pub : Semantic.ModelPublic)
    (b : Bytes) (p : r1_wire.Prefix) (hp : AspisOneTx.parseSummed b = some (prefixParsed b p))
    (raw : rawAgreement H K pub b (prefixParsed b p)) :
    recordAgreement H K p (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b))) := by
  intro i hi
  have reading := raw.2.1 i.val (by omega)
  rw [recordAt_bytes]
  by_cases h : i.val = 0
  · rw [h,recordState]
    rw [h,absorbedAt,ite_eq_left rfl] at reading
    have hz := parsed_zero b (prefixParsed b p) hp
    change ((p.records.val.map codecModelBytes)[0]?).getD [] = _ at hz
    rw [hz]
    exact reading
  rw [record_state_causal H pub b p hp i.val (by omega) (by omega)]
  rw [absorbedAt,ite_eq_right h] at reading
  simp only [OraclePortCompactDraft.rowBytes,ite_eq_left hi,storedView,prefixParsed] at reading
  exact reading

theorem shared_block (H K : Oracle) (p : r1_wire.Prefix) (init : State)
    (same : recordAgreement H K p init) (i : U8) (small : i.val < 27)
    (t : T) (atRow : alignedAt H p init i.val t) :
    r1_wire.SemanticTranscript.sample_block_validated (dig K) t i (recordAt p i) =
    r1_wire.SemanticTranscript.sample_block_validated (dig H) t i (recordAt p i) := by
  have order : i = t.next_row := by apply UScalar.val_eq_imp; exact atRow.1.symm
  have run (L : Oracle) := sample_block_behavior_of_state L (recordState H p i.val init)
    t (by rw [← atRow.2,bytes_stateOfBytes]) i (recordAt p i)
  have h := run H
  have k := run K
  simp only [ite_eq_left order] at h k
  have ans := (same i small).2
  rw [k.1,h.1]
  exact congrArg (fun z : State × State => Result.ok (core.result.Result.Ok (bytesOf z.1),
    {t with state := bytesOf z.2, next_row := U8.wrapping_add t.next_row 1#u8})) ans

theorem shared_transition (H K : Oracle) (p : r1_wire.Prefix) (init : State)
    (same : recordAgreement H K p init) (t : T) (i : U8) (atRow : alignedAt H p init i.val t)
    (small : i.val ≤ 24) :
    ∃ word out,
      r1_wire.SemanticTranscript.semantic_validated (dig H) t ⟨i,recordAt p i⟩ = .ok (.Ok word,out) ∧
      r1_wire.SemanticTranscript.semantic_validated (dig K) t ⟨i,recordAt p i⟩ = .ok (.Ok word,out) ∧
      alignedAt H p init (i.val+1) out := by
  have order : i = t.next_row := by apply UScalar.val_eq_imp; exact atRow.1.symm
  obtain ⟨q,run⟩ := semantic_validated_aligned H t ⟨i,recordAt p i⟩ order small
  refine ⟨q,_,run,?_,?_,?_⟩
  · rw [← run]
    unfold r1_wire.SemanticTranscript.semantic_validated
    simp only [r1_wire.ValidatedRecord.impl.row,r1_wire.ValidatedRecord.impl.framed,bind_tc_eq,bind_ok,
      shared_block H K p init same i (by omega) t atRow]
  · change (U8.wrapping_add t.next_row 1#u8).val = i.val+1
    rw [← order,Parser.u8_successor_val i (by omega)]
  · change FinalRows.stateOfBytes (prefixStep H p t i).state = _
    rw [prefixStep_state,atRow.2,recordState]

#print axioms records_match
#print axioms shared_transition

end AspisE2E.PortH.G1.Labelled
