import AspisRR73TranscriptQueries
import BinCombinedMerkleCollision

/-! Existing-event coverage of a prediction of a later fresh answer.
No new security event, mass term, or publication invariant is introduced. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round79
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

/-- The row-zero public-initialization frame carries C1 at its trailing
root position. This is one of the EXISTING five parsed targets. -/
theorem initial_root_target (x : Public) (root : State) :
    BinRawByteCollisionTargets.pred 2 (Fixed.semanticStartAddress x root) = some root := by
  rw [BinRawByteCollisionTargets.pred_tail]
  exact BinRawByteCollisionTargets.trailing_frame _ root

/-- The other commitment-root position is also an existing target. -/
theorem middle_root_target (pre tail : Bytes) (root : State)
    (position : pre.length = 38) :
    BinRawByteCollisionTargets.pred 3 (pre ++ bytes root ++ tail) = some root := by
  rw [BinRawByteCollisionTargets.pred_middle]
  exact BinRawByteCollisionTargets.fixed_frame 38 pre root tail position

/-- Full generic coverage check: a current/earlier parsed input target equal
to an answer whose address has not preceded that input is already Coll.
The read/parse/non-precedence premises describe the branch being classified;
they do not assert publication or a source conformance invariant. -/
theorem prediction_into_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (a frame : Bytes) (j : Fin 5)
    (rootRead : Read v.1 a) (frameRead : Read v.1 frame)
    (target : BinRawByteCollisionTargets.pred j frame = some (H a))
    (notEarlier : ¬ Before v.1 a frame) :
    BinCombinedMerkleCollision.Coll iv Q v := by
  by_contra outside
  exact notEarlier (AllAddressCollisionTrace.parsed_target_after iv
    BinRawByteCollisionTargets.pred H v.1 Q consistent budget outside
    j a frame rootRead frameRead target)

/-- In particular no new event is required for the honest C1 root in the
public initialization frame, IF its address was not already read earlier. -/
theorem initial_prediction_into_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (x : Public) (a : Bytes) (rootRead : Read v.1 a)
    (frameRead : Read v.1 (Fixed.semanticStartAddress x (H a)))
    (notEarlier : ¬ Before v.1 a (Fixed.semanticStartAddress x (H a))) :
    BinCombinedMerkleCollision.Coll iv Q v :=
  prediction_into_collision iv Q H v consistent budget a _ 2 rootRead frameRead
    (initial_root_target x (H a)) notEarlier

/-- Exact first-definition extraction from an UNREAD-ADDRESS branch. The
frame index is strictly before the first answer at a. No hypothesis about
previously published roots is substituted for the unread-address condition. -/
theorem later_first_definition (H : Bytes → State) (log : List (Bytes × State))
    (a frame : Bytes) (i : Nat) (answer : State)
    (consistent : ∀ q ∈ log, q.2 = H q.1)
    (frameRead : log[i]? = some (frame,answer))
    (rootRead : Read log a) (different : a ≠ frame)
    (unread : ∀ k, k < i → ∀ w, log[k]? ≠ some (a,w)) :
    ∃ t, i < t ∧ log[t]? = some (a,H a) ∧
      ∀ k, k < t → ∀ w, log[k]? ≠ some (a,w) := by
  obtain ⟨av,mem,addr⟩ := List.mem_map.mp rootRead
  have val := consistent av mem
  have pair : av = (a,H a) := Prod.ext addr (val.trans (congrArg H addr))
  have existsRead : ∃ t : Nat, log[t]? = some (a,H a) := by
    obtain ⟨t,read⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨t,by simpa only [pair] using read⟩
  let t := Nat.find existsRead
  have atRoot : log[t]? = some (a,H a) := Nat.find_spec existsRead
  have unequal : t ≠ i := by
    intro eq
    rw [eq,frameRead] at atRoot
    exact different (congrArg Prod.fst (Option.some.inj atRoot)).symm
  refine ⟨t,?_,atRoot,?_⟩
  · by_contra h
    exact unread t (by omega) (H a) atRoot
  · intro k earlier w read
    have value : w = H a := consistent (a,w) (List.mem_of_getElem? read)
    exact Nat.find_min existsRead earlier (by simpa only [value] using read)

#print axioms initial_root_target
#print axioms middle_root_target
#print axioms prediction_into_collision
#print axioms initial_prediction_into_collision
#print axioms later_first_definition
end AspisRR.Round79
end
