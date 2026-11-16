import AspisDigSemanticFinishValues

set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

def recordChallenge (H : Oracle) (p : r1_wire.Prefix) (n : Nat) (initial : State) : State :=
  (step H (H (RawTranscriptFrameBytes.absorb (recordState H p n initial) n
    (((p.records.val.map codecModelBytes)[n]?).getD [])))).1

theorem recordBlock_fold (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (n : Nat) (hn : n ≤ 27) :
    recordBlock H p (byteRow n) ((rowList n).foldl (prefixStep H p) t) =
      recordChallenge H p n (FinalRows.stateOfBytes t.state) := by
  unfold recordBlock
  rw [fold_record_state H p t n hn,recordAt_bytes,byteRow_val n (by omega)]
  rfl

theorem begin_round_prefix (j : Fin 10) :
    beginRows ++ roundRows.take j.val = rowList (15+j.val) := by
  fin_cases j <;> rfl

theorem begin_rounds : beginRows ++ roundRows = rowList 25 := by rfl

theorem begin_rounds_first : beginRows ++ roundRows ++ [25#u8] = rowList 26 := by rfl

#print axioms recordBlock_fold
#print axioms begin_round_prefix
#print axioms begin_rounds
#print axioms begin_rounds_first
end AspisRefine.SemanticTranscript
end
