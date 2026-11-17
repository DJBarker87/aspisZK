import AspisPinnedInput
import AspisOneTxMergedSlot

/-! Symbolic equations for the unchanged frozen-order runner. Each concrete
consumer supplies one hash equation, index shape and one 32-byte word.
No tree or large byte list is reduced by these lemmas. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedCertificates
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open OracleDecisionMultiTree
attribute [local instance] Classical.propDecidable

theorem decode_word (b : Bytes) (len : b.length = 32) :
    SemanticRecordCodec.decodeState b = some (Pinned.byteState b) := by
  simp only [SemanticRecordCodec.decodeState, dite_eq_left len]
  rfl

theorem take_word (b rest : Bytes) (len : b.length = 32) :
    (b ++ rest).take 32 = b := by
  rw [← len, List.take_left]

theorem drop_word (b rest : Bytes) (len : b.length = 32) :
    (b ++ rest).drop 32 = rest := by
  rw [← len, List.drop_left]

theorem level_nil (H : Bytes → State) (fuel : Nat) (nodes : Bytes) :
    (eval H (runLevel fuel [] nodes)).2 = some ([],nodes) := by
  cases fuel <;> rfl

theorem level_pair (H : Bytes → State) (fuel i j : Nat) (v w d : State)
    (rest : Live) (nodes : Bytes) (out : Live × Bytes)
    (pair : paired i j)
    (answer : H (BinMerkle32Path.nodeInput (children v w)) = d)
    (tail : (eval H (runLevel fuel rest nodes)).2 = some out) :
    (eval H (runLevel (fuel+1) ((i,v)::(j,w)::rest) nodes)).2 =
      some ((i/2,d)::out.1,out.2) := by
  simp only [runLevel, decide_eq_true_eq, ite_eq_left pair, List.drop_succ_cons,
    List.drop_zero, List.head!_cons, eval, eval_bind, answer, tail, Option.map_some]

theorem level_single (H : Bytes → State) (fuel i : Nat) (v d : State)
    (rest : Live) (word nodes : Bytes) (out : Live × Bytes)
    (unpaired : (match rest with | (j,_)::_ => decide (paired i j) | [] => false) = false)
    (len : word.length = 32)
    (answer : H (BinMerkle32Path.nodeInput
      (if i % 2 = 0 then children v (Pinned.byteState word)
       else children (Pinned.byteState word) v)) = d)
    (tail : (eval H (runLevel fuel rest nodes)).2 = some out) :
    (eval H (runLevel (fuel+1) ((i,v)::rest) (word++nodes))).2 =
      some ((i/2,d)::out.1,out.2) := by
  cases rest with
  | nil =>
    simp only [runLevel, Bool.false_eq_true, ite_false,
      take_word word nodes len, decode_word word len, drop_word word nodes len,
      eval, eval_bind, answer, tail, Option.map_some]
  | cons entry rest =>
    rcases entry with ⟨j,w⟩
    have noPair : ¬ paired i j := by simpa only [decide_eq_false_iff_not] using unpaired
    simp only [runLevel, decide_eq_true_eq, ite_eq_right noPair,
      take_word word nodes len, decode_word word len, drop_word word nodes len,
      eval, eval_bind, answer, tail, Option.map_some]

theorem levels_cons (H : Bytes → State) (height : Nat) (live next : Live)
    (nodes remaining : Bytes) (out : Live × Bytes)
    (level : (eval H (runLevel live.length live nodes)).2 = some (next,remaining))
    (tail : (eval H (runLevels height next remaining)).2 = some out) :
    (eval H (runLevels (height+1) live nodes)).2 = some out := by
  simp only [runLevels, eval_bind, level, tail]

/-- Forward guard composition with symbolic bytes. Concrete callers discharge
all layout/count/padding premises and supply the proved in-place result. -/
theorem tail_forward (H : Bytes → State) (n cap start kind count : Nat)
    (p : Parsed) (live : Live) (nodes : Bytes)
    (formed : AspisOneTx.wellFormedB n (live.map Prod.fst))
    (counted : nodeCount 18 (live.map Prod.fst) = count)
    (wire : slice p.wire start (32*cap) = nodes) (bound : count ≤ cap)
    (len : nodes.length = 32*cap)
    (pad : nodes.drop (32*count) = List.replicate (32*(cap-count)) 0)
    (run : (eval H (AspisOneTx.verifyInPlaceB n
      (OraclePortBatchDraft.committedRoot p kind) live (nodes.take (32*count)))).2 = true) :
    (eval H (AspisOneTx.tailB n cap start p kind live)).2 = true := by
  simp only [AspisOneTx.tailB, ite_eq_left formed, counted, wire,
    ite_eq_left (And.intro bound (And.intro len pad))]
  exact run

#print axioms decode_word
#print axioms take_word
#print axioms drop_word
#print axioms level_nil
#print axioms level_pair
#print axioms level_single
#print axioms levels_cons
#print axioms tail_forward
end AspisRefine.PinnedCertificates
