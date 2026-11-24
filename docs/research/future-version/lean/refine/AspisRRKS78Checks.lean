import AspisRRKS77Words
import AspisRRKS48Rows
import AspisR33Checks

/-! Transport selected nodeC cut words through the arithmetic checks. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS78
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortReaderPlumbingC6
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortStoredExperimentC4
open AspisOneTx AspisR33 AspisR33.Checks AspisR33.Run AspisRR.RoundKS14
open RawCutTranscriptRun (ErasedPrefix ErasedMessage)
open AspisAcceptance (AspisChecks)
attribute [local instance] Classical.propDecidable

theorem checks_of_selected (H : Bytes → State) (stored : Bytes)
    (tr : ErasedPrefix) (m : ErasedMessage) (p : Parsed)
    (q : Fin 22 → Fin 262144) (node : Node)
    (parsed : parseReachedS stored tr = some p)
    (query : queries (take33 tr) = some q)
    (accepted : (eval H (decision node stored tr m)).2 = true)
    (map0 map1 map2 : Nat → Option Bytes)
    (selectedWords : ∀ k : Fin 3, ∀ pos, pos < 22 →
      packed p q k.val (index q k.val pos) =
        (if k.val = 0 then map0 else if k.val = 1 then map1 else map2) (index q k.val pos)) :
    Nonempty (AspisChecksR33 tr.statement
      (reword (CanonicalCutEnrichedTranscript.wordsFromMaps
        (fun n => map0 n.val) (fun n => map1 n.val) (fun n => map2 n.val)) (typedRows p q tr))) := by
  unfold AspisRR.RoundKS14.decision at accepted
  split at accepted
  · rename_i guard
    split at accepted
    · rename_i p' q' hp hq
      have psame : p' = p := Option.some.inj (hp.symm.trans parsed)
      have qsame : q' = q := Option.some.inj (hq.symm.trans query)
      subst p'; subst q'
      simp only [eval_bind, eval, Bool.and_eq_true] at accepted
      have len40 := guard.2
      have arithmetic := accepted.2
      unfold arithmeticSR33 at arithmetic
      cases hi : AspisR1.OraclePortStoredDecisionDraftC4.input p q (take33 tr) with
      | none => simp [hi] at arithmetic
      | some i =>
        simp only [hi] at arithmetic
        have fields := (input_fields p q (take33 tr) i hi).1
        have decoded : LiteralQueryRead.decode i.queryBytes = some q := by
          simpa [queries,fields.2.1] using query
        have row31 : (typedRows p q (take33 tr))[31]? = some (i.m31,
            (TranscriptView.Value.queries (.ok i.queryBytes),i.state31)) := by
          rw [typedRows,List.getElem?_mapIdx,fields.2.1]
          simp only [Option.map_some,OraclePortCandidateChecksC4.restore_late _ 31
            (by decide) (by decide) (by decide) _ fields.2.2.2.1]
        have row32 : (typedRows p q (take33 tr))[32]? = some (i.m32,
            (TranscriptView.Value.ordinary i.rho,i.state32)) := by
          rw [typedRows,List.getElem?_mapIdx,fields.2.2.1]
          simp only [Option.map_some,OraclePortCandidateChecksC4.restore_late _ 32
            (by decide) (by decide) (by decide) _ fields.2.2.2.2]
        have hlen : (typedRows p q tr).length = 40 := by
          simp only [typedRows,List.length_mapIdx]; exact len40
        rw [← AspisR33.Checks.typedRows_take] at row31 row32
        obtain ⟨c⟩ := AspisR33.Checks.ofTypedS tr.statement (typedRows p q tr) i q hlen
          fields.1 row31 row32 fields.2.2.2.1 fields.2.2.2.2 decoded arithmetic
        have matching : LiteralMatchingData.read (typedRows p q (take33 tr)) = some i.data := by
          rw [← AspisR33.Checks.typedRows_take]; exact (verifySR33_accepted _ i arithmetic).1
        have dataSame : c.data = i.data := by
          have h := c.matchingRead
          rw [AspisR33.Checks.typedRows_take] at h
          exact Option.some.inj (h.symm.trans matching)
        have tags := congrArg (fun mc : LiteralTranscript.Message × LiteralTranscript.Challenge => mc.2.1)
          (Option.some.inj (c.entry31.symm.trans row31))
        have bytesSame : c.queryBytes = i.queryBytes := by
          injection tags with same
          injection same
        have querySame : c.queries = q := by
          have h := c.queryDecode
          rw [bytesSame,decoded] at h
          exact (Option.some.inj h).symm
        have selected (k : Fin 3) (j : Fin 22) := selectedWords k j.val j.isLt
        have first (j : Fin 22) : packed p q 0 (q j).val =
            map0 (q j).val := by
          have h := selected (0 : Fin 3) j
          change packed p q 0 (index q 0 j.val) =
            map0 (index q 0 j.val) at h
          simpa only [OraclePortFrozenOrderChecks.index_query,show (0:Nat) ≠ 2 by decide,ite_false] using h
        have second (j : Fin 22) : packed p q 1 (q j).val =
            map1 (q j).val := by
          have h := selected (1 : Fin 3) j
          change packed p q 1 (index q 1 j.val) =
            map1 (index q 1 j.val) at h
          simpa only [OraclePortFrozenOrderChecks.index_query,show (1:Nat) ≠ 2 by decide,ite_false] using h
        have final (j : Fin 22) : packed p q 2 (parentIndex (n := 65536) (q j)).val =
            map2 (parentIndex (n := 65536) (q j)).val := by
          have h := selected (2 : Fin 3) j
          change packed p q 2 (index q 2 j.val) =
            map2 (index q 2 j.val) at h
          simpa only [OraclePortFrozenOrderChecks.index_query,ite_true] using h
        have readerWords := OraclePortCandidateWordsC6.reader_words p q (take33 tr) i.data matching
        have init := OraclePortMapObservationsC6.initial_fibres
          (fun n => packed p q 0 n.val) (fun n => packed p q 1 n.val)
          (fun n => map0 n.val)
          (fun n => map1 n.val) q first second
        have fin := OraclePortMapObservationsC6.final_selected
          (fun n => packed p q 0 n.val) (fun n => packed p q 1 n.val)
          (fun n => packed p q 2 n.val)
          (fun n => map2 n.val) q final
        obtain ⟨transported⟩ := AspisR33.Checks.transportS tr.statement (typedRows p q tr) c
          (CanonicalCutEnrichedTranscript.wordsFromMaps (fun n => map0 n.val) (fun n => map1 n.val) (fun n => map2 n.val))
          (by rw [dataSame,querySame,readerWords.1]; exact init)
          (by rw [dataSame,querySame,readerWords.2]; exact fin.1)
          (by rw [dataSame,querySame,readerWords.2]; exact fin.2)
        exact AspisR33.Checks.toAspisChecks transported
    · simp [eval] at accepted
  · simp [eval] at accepted

#print axioms checks_of_selected
end AspisRR.RoundKS78
end
