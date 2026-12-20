import E2EHarvestRichMatchedTranscript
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

open OraclePortCompactDraft

def rowProgram (D : LiteralByteProtocol.Decoder) (i : Input) (H : Oracle) (j : Nat) :=
  (AspisR33.chainR33 (AspisR33.pr D) i.stored H i.statement i.proof j).toProgram

theorem row_covered (D : LiteralByteProtocol.Decoder) (d : Input)
    (c : EntryContext) (H : Oracle) (log : Log Bytes State)
    (consistent : ∀ query ∈ log, query.2 = H query.1)
    (covered : ∀ a ∈ (eval H (paddedModelF callerFilter2 D d c)).1.map Prod.fst,
      a ∈ log.map Prod.fst) (j : Nat) (hj : j < 40) :
    ∀ a ∈ (eval H (rowProgram D (callerImage d c) H j)).1.map Prod.fst,
      OracleProgramReplay.oracleOf log a = H a := by
  rw [paddedModelF_log,AspisR33.HitMass.verifier,AspisR33.Decision.verifier_eval] at covered
  intro a ha
  apply OracleProgramReplay.oracleOf_eq H log consistent
  apply covered
  dsimp only
  rw [List.map_append]
  apply List.mem_append_left
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp ha
  apply List.mem_map.mpr
  refine ⟨x,List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,hx⟩,eq⟩

def absorbedAt (H : Oracle) (pub : LiteralTranscript.Public) (b : Bytes) (p : Parsed)
    (j : Nat) : Bytes :=
  if j = 0 then RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b)))
  else RawTranscriptFrameBytes.absorb (causalState H pub b p j) j (rowBytes (storedView b p) j)

def blockAgreement (H K : Oracle) (a : Bytes) : Prop :=
  K a = H a ∧ step K (K a) = step H (H a)

theorem block_agreement (D : LiteralByteProtocol.Decoder) (H K : Oracle)
    (pub : LiteralTranscript.Public) (b : Bytes) (p : Parsed) (pf : LiteralByteProtocol.Proof)
    (hb : ParseFact_rowBounds b p)
    (same : ∀ j, j ≠ 33 → LiteralTranscript.erase (pf j) = LiteralTranscript.erase (baseMsgs b p j))
    (j : Nat) (hj : j < 31)
    (agree : ∀ a ∈ (eval H (rowProgram D ⟨pub,pf,b⟩ H j)).1.map Prod.fst, K a = H a) :
    blockAgreement H K (absorbedAt H pub b p j) ∧
    (j = 0 → K (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b)) =
      H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b))) ∧
    (j = 26 → K (RawTranscriptFrameBytes.reseed pub.tag (step H (H (absorbedAt H pub b p j))).2) =
      H (RawTranscriptFrameBytes.reseed pub.tag (step H (H (absorbedAt H pub b p j))).2)) := by
  let X := (AspisRows40.Protocol.protocol D).extract
  let P := AspisR33.transcriptR33 (AspisR33.pr D) b H pub pf j
  have eq : LiteralTranscript.erasePrefix P = Messages.transcript D X pub b p H j := by
    apply transcript_off33
    intro n hn
    rw [msgsOf_off33 D X _ _ _ H n hn]
    exact same n hn
  have state : UnifiedSampler.stateOf Operations.p (LiteralTranscript.erasePrefix P) = causalState H pub b p j :=
    (congrArg (UnifiedSampler.stateOf Operations.p) eq).trans
      (transcript_causal_state D X pub b p H hb j (by omega))
  have st : P.statement = pub := AspisR33.transcript_statement _ _ _ _ _ _
  change ∀ a ∈ (eval H ((AspisR33.pr D).samp j P ((AspisR33.pr D).msg b pf j P)).toProgram).1.map Prod.fst,
    K a = H a at agree
  rw [AspisR33.message_off33 D X b pf j P (by omega)] at agree
  change ∀ a ∈ (eval H (LiteralByteSampler.samp j P (pf j)).toProgram).1.map Prod.fst, K a = H a at agree
  rw [← Operations.row_eq] at agree
  have simple (a : Bytes) (ha : K a = H a) (hs : K (squeeze (bytes (H a))) = H (squeeze (bytes (H a))))
      (hx : K (advance (bytes (H a))) = H (advance (bytes (H a)))) : blockAgreement H K a :=
    ⟨ha,by rw [ha]; exact Prod.ext hs hx⟩
  cases j with
  | zero =>
    simp only [Operations.row,same 0 (by decide)] at agree
    simp only [baseMsgs,ite_true,LiteralTranscript.erase,st,
      Operations.plain,eval,List.map_cons,List.map_nil] at agree
    exact ⟨simple _ (agree _ (by simp [absorbedAt])) (agree _ (by simp [absorbedAt]))
      (agree _ (by simp [absorbedAt])),fun _ => agree _ List.mem_cons_self,by omega⟩
  | succ j =>
    have msg := early_bytes D X pub b p H hb (j+1) (by omega) (by omega)
    rw [msgsOf_off33 D X _ _ _ H _ (by omega),← same _ (by omega)] at msg
    simp only [Operations.row,msg,state,st,show j+1 ≠ 31 by omega,ite_false] at agree
    simp only [absorbedAt,Nat.succ_ne_zero,ite_false]
    by_cases hit : j+1 = 26
    · simp only [ite_eq_left hit,eval,List.map_cons,List.map_nil] at agree
      exact ⟨simple _ (agree _ List.mem_cons_self) (agree _ (by simp)) (agree _ (by simp)),
        ⟨False.elim,fun _ => agree _ (by simp [step])⟩⟩
    · simp only [ite_eq_right hit,Operations.plain,eval,List.map_cons,List.map_nil] at agree
      exact ⟨simple _ (agree _ List.mem_cons_self) (agree _ (by simp)) (agree _ (by simp)),
        ⟨False.elim,fun h => False.elim (hit h)⟩⟩

#print axioms row_covered
#print axioms block_agreement

end AspisE2E.PortH.G1.Labelled
