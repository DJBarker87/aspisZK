import AspisDigOperations
import AspisV8R19.Q22SamplerProgram

/-! Pointwise full-read/early-stop query value agreement. This concerns
ordered query coordinates and continuation state, without a distributional
hypothesis or a change in either oracle program's query log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2 FS2.Duplex
open AspisV8R19 AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1
open R0C.V3

def pairState (H : Bytes → State) (s : State) : Nat → State
  | 0 => s
  | n+1 => (step H (pairState H s n)).2

def pairBlocks (H : Bytes → State) (s : State) (n : Nat) : List State :=
  (List.range n).map (fun k => (step H (pairState H s k)).1)
def pairAdvances (H : Bytes → State) (s : State) (n : Nat) : List State :=
  (List.range n).map (fun k => pairState H s (k+1))

theorem pairState_succ (H : Bytes → State) (s : State) (n : Nat) :
    pairState H s (n+1) = pairState H (step H s).2 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairState] at ih ⊢; rw [ih]

theorem pairBlocks_succ (H : Bytes → State) (s : State) (n : Nat) :
    pairBlocks H s (n+1) = (step H s).1 :: pairBlocks H (step H s).2 n := by
  simp only [pairBlocks,QuerySampler.map_range_succ]
  simp only [pairState_succ]
  rfl

theorem pairAdvances_succ (H : Bytes → State) (s : State) (n : Nat) :
    pairAdvances H s (n+1) = (step H s).2 :: pairAdvances H (step H s).2 n := by
  simp only [pairAdvances,QuerySampler.map_range_succ]
  simp only [pairState_succ]
  rfl

/-- Every consumed block/advance is the same oracle answer; the full-read
scan returns the source loop's selected continuation, including exhaustion. -/
theorem scanOut_pointwise (H : Bytes → State) (n : Nat) (s : State)
    (q : Q22WordScan.ScanState) :
    Q22.scanOut n q (pairBlocks H s n) (pairAdvances H s n) s =
      (Q22SamplerProgram.loopRun H n s q).2 := by
  induction n generalizing s q with
  | zero => rfl
  | succ n ih =>
    rw [pairBlocks_succ,pairAdvances_succ]
    by_cases hd : q.draws < 64
    · by_cases hs : (Q22WordScan.scan q (SamplerWords.words 18 (step H s).1)).2 = true
      · simp only [Q22.scanOut,Q22SamplerProgram.loopRun,if_pos hd,if_pos hs]
      · simp only [Q22.scanOut,Q22SamplerProgram.loopRun,if_pos hd,if_neg hs]
        exact ih _ _
    · simp only [Q22.scanOut,Q22SamplerProgram.loopRun,if_neg hd]

/-- The bounded-address model's advance stream is the same raw-byte stream. -/
theorem query_pairState (H : Bytes → State) (s : State) (n : Nat) :
    QuerySampler.state SelectedTranscriptParams.params (fun a => H a.toBytes) s n = pairState H s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [QuerySampler.state,ih,AspisRows40.Protocol.advance_bytes]
    rfl

theorem query_result_pointwise (H : Bytes → State) (s : State) :
    QueryFirstRead.result SelectedTranscriptParams.params (fun a => H a.toBytes)
      (QuerySampler.state SelectedTranscriptParams.params (fun a => H a.toBytes) s) =
        (Q22SamplerProgram.challengeRun H s).2 := by
  unfold QueryFirstRead.result
  simp only [QueryStateList.blocks,QueryStateList.advances,query_pairState,
    AspisRows40.Protocol.squeeze_bytes]
  exact scanOut_pointwise H 8 s Q22.q0

/-- Exact value of the actual causal query sampler, for every total oracle.
The larger eager query log remains the model's log; no trace equality with
an early-stopping source loop is asserted by this value theorem. -/
theorem model_query_value (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : SelectedTranscriptParams.Message) :
    (eval H (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2 =
      let a := H (RawTranscriptFrameBytes.absorb
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) 31 m.val)
      let qr := (Q22SamplerProgram.challengeRun H a).2
      (TranscriptView.Value.queries qr.1,qr.2) := by
  rw [LiteralByteSampler.eval_eq]
  change (eval (fun a => H a.toBytes)
    (UnifiedSampler.samp SelectedTranscriptParams.params (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D]) 31
      (LiteralTranscript.erasePrefix P) (.payload m)).toProgram).2 = _
  rw [UnifiedSampler.row_query,QuerySamplerBridge.output]
  simp only [UnifiedSampler.liftQuery,query_result_pointwise,UnifiedSampler.absorb,
    ← RawTranscriptFrameBytes.absorb_eq]

#print axioms pairState_succ
#print axioms pairBlocks_succ
#print axioms pairAdvances_succ
#print axioms scanOut_pointwise
#print axioms query_pairState
#print axioms query_result_pointwise
#print axioms model_query_value
end AspisRefine.Messages
end
