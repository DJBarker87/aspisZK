import OraclePortCandidateWordsC6
import OraclePortFrozenOrderCutRecovery
import OraclePortAllSelectedRecoveryC6
import OraclePortFrozenOrderDecision

/-! Selected-byte recovery, typed-reader transport and the retained consumer
compose on one containing log. Actual-run commitment-frame placement remains
explicit in the statement; it is not inferred from a free checksum. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisR1.OraclePortFrozenOrderChecks
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open LiteralAcceptanceTerminal OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortStoredDecisionDraftC4 OraclePortReaderPlumbingC6
open OraclePortFrozenOrder
attribute [local irreducible] LiteralTypedWords.word MatchingSupport.match0
  MatchingSupport.AcceptedPairing QueryResidualBridge.values QueryResidualBridge.basis

/-- The natural tree address is exactly the selected typed word index. -/
theorem index_query (q : Fin 22 → Fin 262144) (j : Fin 22) (kind : Nat) :
    index q kind j.val = if kind = 2 then (parentIndex (n := 65536) (q j)).val else (q j).val := by
  have same : (⟨j.val%22,Nat.mod_lt _ (by decide)⟩ : Fin 22) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [index,same,parentIndex]

def maps (log : List (Bytes × State)) (frames : Fin 3 → Bytes) (p : Parsed) :
    CanonicalCutEnrichedTranscript.Words :=
  CanonicalCutEnrichedTranscript.wordsFromMaps
    (fun i => OraclePortAllSelectedRecoveryC6.recovered log (frames 0) p 0 i.val)
    (fun i => OraclePortAllSelectedRecoveryC6.recovered log (frames 1) p 1 i.val)
    (fun i => OraclePortAllSelectedRecoveryC6.recovered log (frames 2) p 2 i.val)


#print axioms index_query
end AspisR1.OraclePortFrozenOrderChecks
end
