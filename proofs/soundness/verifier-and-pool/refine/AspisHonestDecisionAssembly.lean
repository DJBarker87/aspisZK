import AspisR33Decision
import AspisHonestDerivedReadRun
import AspisHonestSemanticEquations

/-! Symbolic admission/reader plumbing for the terminal decision. The local
observations supplied to these helpers are constructed by the run consumer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestDecisionAssembly
open AspisR1 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
attribute [local instance] Classical.propDecidable

theorem typed_take (p : Parsed) (q : Fin 22 → Fin 262144) (tr : RawCutTranscriptRun.ErasedPrefix)
    (n : Nat) : (typedRows p q tr).take n = typedRows p q ⟨tr.statement,tr.rounds.take n⟩ := by
  apply List.ext_getElem?
  intro i
  simp only [typedRows,List.getElem?_take,List.getElem?_mapIdx]
  split <;> simp only [Option.map_none]

theorem aligned_schedule (p : Parsed) (tr : RawCutTranscriptRun.ErasedPrefix)
    (ha : Aligned p tr) : D0ScheduleAdmission.Schedule tr := by
  obtain ⟨_,_,hlen,hfirst,rows⟩ := ha
  obtain ⟨root,c0,h0,_⟩ := hfirst
  refine ⟨hlen,?_⟩
  intro i m c he
  have hi : i < 33 := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at he
    contradiction
  by_cases hz : i = 0
  · subst i
    rw [h0] at he
    cases Option.some.inj he
    trivial
  · obtain ⟨bs,c',hrow,_⟩ := rows i (by omega) hi
    rw [hrow] at he
    cases Option.some.inj he
    cases i with
    | zero => exact False.elim (hz rfl)
    | succ i => trivial

theorem typed_claims_entry (p : Parsed) (q : Fin 22 → Fin 262144) (P : LiteralTranscript.Prefix)
    (a b : AspisWideTower.WideExact) (ch : LiteralTranscript.Challenge)
    (he : P.rounds[33]? = some (AspisR33.claimsMessage a b,ch)) :
    (typedRows p q (LiteralTranscript.erasePrefix P))[33]? = some (AspisR33.claimsMessage a b,ch) := by
  simp only [typedRows,List.getElem?_mapIdx,LiteralTranscript.erasePrefix,List.getElem?_map,
    he,Option.map_some]
  rfl

theorem typed_payload_entry (p : Parsed) (q : Fin 22 → Fin 262144) (P : LiteralTranscript.Prefix)
    (i : Nat) (m : SelectedTranscriptParams.Message) (ch : LiteralTranscript.Challenge)
    (h2 : i ≠ 2) (h30 : i ≠ 30)
    (he : P.rounds[i]? = some (.payload m,ch)) :
    (typedRows p q (LiteralTranscript.erasePrefix P))[i]? = some (.payload m,ch) := by
  simp only [typedRows,List.getElem?_mapIdx,LiteralTranscript.erasePrefix,List.getElem?_map,
    he,Option.map_some,LiteralTranscript.erase,restore,ite_eq_right h2,ite_eq_right h30]

theorem fields_queries (tr : RawCutTranscriptRun.ErasedPrefix)
    (i : RecordedBinaryExperimentBin.SourceInputs) (hf : D0InstanceAdmission.Fields tr i) :
    queries tr = LiteralQueryRead.decode i.queryBytes := by
  rw [queries,hf.2.1]
  rfl

theorem fields_rho_zero (tr : RawCutTranscriptRun.ErasedPrefix)
    (i : RecordedBinaryExperimentBin.SourceInputs) (hf : D0InstanceAdmission.Fields tr i)
    (m : RawCutTranscriptRun.ErasedMessage) (st : State)
    (he : tr.rounds[32]? = some (m,((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact),st))) :
    i.rho = 0 := by
  have hc := congrArg (fun mc => mc.2.1) (Option.some.inj (hf.2.2.1.symm.trans he))
  exact TranscriptView.Value.ordinary.inj hc

theorem forward (H : Bytes → State) (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) (p : Parsed) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (hg : OraclePortAdmission.Guard (AspisOneTx.take33 tr)) (hl : tr.rounds.length = 40)
    (hp : AspisOneTx.parseReachedS stored tr = some p)
    (hq : queries (AspisOneTx.take33 tr) = some q)
    (hm : (eval H (AspisOneTx.verifyMergedAll p q)).2 = true)
    (hi : input p q (AspisOneTx.take33 tr) = some i)
    (hv : AspisR33.verifySR33 (typedRows p q tr) i = true) :
    (eval H (AspisR33.dV_aspisR33 stored tr m)).2 = true := by
  rw [AspisR33.dV_aspisR33,ite_eq_left (And.intro hg hl),hp,hq,eval_bind]
  change (eval H (AspisOneTx.verifyMergedAll p q)).2 && AspisR33.arithmeticSR33 p q tr = true
  rw [hm,Bool.true_and,AspisR33.arithmeticSR33,hi]
  exact hv

#print axioms forward
#print axioms fields_queries
#print axioms fields_rho_zero
#print axioms typed_take
#print axioms aligned_schedule
#print axioms typed_claims_entry
#print axioms typed_payload_entry
end AspisRefine.HonestDecisionAssembly
