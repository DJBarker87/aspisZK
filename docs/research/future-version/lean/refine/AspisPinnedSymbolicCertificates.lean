import R1LiteralByteSampler
import AspisOneTxSummedLayout
import BinMerkle32Path
import OracleDecisionMultiTree

/-! Small symbolic certificates: no concrete recurrence is evaluated here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedCertificates
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft

theorem ask_result {O : Type} (H : Bytes → State) (a : Bytes)
    (next : State → Program Bytes State O) :
    (eval H (.ask a next)).2 = (eval H (next (H a))).2 := rfl

theorem slice_middle (a x z : Bytes) : slice (a ++ x ++ z) a.length x.length = x := by
  simp only [slice, List.drop_append, Nat.sub_self, List.drop_zero,
    List.drop_length, List.nil_append, List.take_append, List.take_length,
    List.length_append, Nat.sub_self, List.take_zero, List.append_nil]

theorem slice_of_split (b a x z : Bytes) (off size : Nat)
    (split : b = a ++ x ++ z) (ha : a.length = off) (hx : x.length = size) :
    slice b off size = x := by
  rw [split, ← ha, ← hx]
  exact slice_middle a x z

theorem slice_slice (b : Bytes) (off n a m : Nat) (h : a+m ≤ n) :
    slice (slice b off n) a m = slice b (off+a) m := by
  simp only [slice, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega : m ≤ n-a)]

/-- A path slice uses exactly the model's tagged parent addresses. True means
that the running digest occupies the right child. -/
def ascend : List (Bool × State) → State → Program Bytes State State
  | [], d => .done d
  | (right,sibling)::rest, d =>
    .ask (BinMerkle32Path.nodeInput
      (if right then OracleDecisionMultiTree.children sibling d
       else OracleDecisionMultiTree.children d sibling)) (ascend rest)

theorem ascend_step (H : Bytes → State) (right : Bool) (sibling d next : State)
    (rest : List (Bool × State))
    (answer : H (BinMerkle32Path.nodeInput
      (if right then OracleDecisionMultiTree.children sibling d
       else OracleDecisionMultiTree.children d sibling)) = next) :
    (eval H (ascend ((right,sibling)::rest) d)).2 =
      (eval H (ascend rest next)).2 := by
  simp only [ascend, eval, answer]

/-- The literal sampler's row-zero shape, reused from the accepted-run
construction. Its four adaptive requests are preserved exactly. -/
theorem initial_trace (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (root : State) (word : LiteralTranscript.C1Word) :
    let a := PublicInitFrame.frame P.statement.pubBytes root
    let b := bytes (H a) ++ [0,160,0,0,0,0,0]
    (eval H (LiteralByteSampler.samp 0 P (.initial root word)).toProgram).1 =
      [(a,H a),(b,H b),(bytes (H b) ++ [1],H (bytes (H b) ++ [1])),
        (bytes (H b) ++ [2],H (bytes (H b) ++ [2]))] := by
  rw [LiteralByteSampler.eval_eq]
  change (mapView FS2.Duplex.Addr.toBytes
    (eval (fun a => H a.toBytes)
      (DuplexSamplers.initial SelectedTranscriptParams.params
        (PublicInitFrame.addr P.statement.pubBytes P.statement.initFits root)
        (PublicInitFrame.row0 SelectedTranscriptParams.params _) 0
        TranscriptView.liftChallenge).toProgram)).1 = _
  rw [DuplexSamplers.initial_eval]
  simp only [mapView, List.map_cons, List.map_nil,
    PublicInitFrame.addr, FS2.Duplex.Addr.toBytes_ofBytes,
    PublicInitFrame.row0_bytes, FS2.Duplex.squeezeA, FS2.Duplex.advanceA,
    AspisV8R19.DuplexFrames.squeeze, AspisV8R19.DuplexFrames.advance, List.append_assoc, List.cons_append, List.nil_append]

#print axioms ask_result
#print axioms slice_slice
#print axioms slice_middle
#print axioms slice_of_split
#print axioms ascend_step
#print axioms initial_trace
end AspisRefine.PinnedCertificates
