import AspisDigCausalState
import AspisDigSemanticVerifiedState

/-! Symbolic normalization of the native semantic record schedule. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

/-- The total native record projection preserves the whole ordered byte list. -/
theorem recordAt_bytes (p : r1_wire.Prefix) (row : U8) :
    codecModelBytes (recordAt p row) =
      ((p.records.val.map codecModelBytes)[row.val]?).getD [] := by
  unfold recordAt
  rw [List.getElem?_map]
  cases hr : p.records.val[row.val]? with
  | none => rfl
  | some frame => simp only [hr,Option.getD_some,Option.map_some]

def recordStep (H : Oracle) (p : r1_wire.Prefix) (i : Nat) (s : State) : State :=
  (step H (H (RawTranscriptFrameBytes.absorb s i
    (((p.records.val.map codecModelBytes)[i]?).getD [])))).2

def recordState (H : Oracle) (p : r1_wire.Prefix) : Nat → State → State
  | 0, initial => initial
  | n+1, initial => recordStep H p n (recordState H p n initial)

/-- One native transition's state is exactly the indexed byte transition. -/
theorem prefixStep_state (H : Oracle) (p : r1_wire.Prefix) (t : T) (row : U8) :
    FinalRows.stateOfBytes (prefixStep H p t row).state =
      recordStep H p row.val (FinalRows.stateOfBytes t.state) := by
  simp only [prefixStep,next,FinalRows.state_roundtrip,recordAt_bytes,recordStep]

def byteRow (n : Nat) : U8 := U8.ofNat (n % 256) (by scalar_tac)
def rowList (n : Nat) : List U8 := (List.range n).map byteRow

theorem byteRow_val (n : Nat) (h : n < 256) : (byteRow n).val = n := by
  simp [byteRow,Nat.mod_eq_of_lt h]

theorem rowList_succ (n : Nat) : rowList (n+1) = rowList n ++ [byteRow n] := by
  simp only [rowList,List.range_succ,List.map_append,List.map_singleton]

/-- Induction on the schedule length, never reduction of the hash recurrence. -/
theorem fold_record_state (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (n : Nat) (hn : n ≤ 27) :
    FinalRows.stateOfBytes ((rowList n).foldl (prefixStep H p) t).state =
      recordState H p n (FinalRows.stateOfBytes t.state) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowList_succ,List.foldl_append]
    simp only [List.foldl]
    rw [prefixStep_state,byteRow_val n (by omega),ih (by omega)]
    rfl

/-- Only the 27 small row coordinates are normalized here. -/
theorem semanticRows_rowList : semanticRows = rowList 27 := by
  rfl

/-- State of the successful actual semantic verifier, in indexed-record
coordinates. No model-transcript or matching-data premise. -/
theorem verified_record_state (H : Oracle) (pub : Semantic.EmittedPublic)
    (mpub : Semantic.ModelPublic) (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p : r1_wire.Prefix, r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      FinalRows.stateOfBytes sem.transcript.state =
        recordState H p 27 (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
          (FinalRows.stateOfBytes p.c1_root))) := by
  obtain ⟨p,hp,hs⟩ := verified_public_state H pub mpub bytes sem hpub h
  refine ⟨p,hp,?_⟩
  rw [hs,semanticRows_rowList,fold_record_state H p _ 27 (by omega),FinalRows.state_roundtrip]

#print axioms recordAt_bytes
#print axioms prefixStep_state
#print axioms byteRow_val
#print axioms rowList_succ
#print axioms fold_record_state
#print axioms semanticRows_rowList
#print axioms verified_record_state
end AspisRefine.SemanticTranscript
end
