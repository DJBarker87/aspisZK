import AspisRRKSDomainPrefix

/-! Symbolic state-producing paths. Suffixes are in reverse chronological
order. This records actual hash reads, rather than address membership. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.OriginPath
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.RawTranscriptFrameBytes

def state (H : Bytes → State) (pub : Bytes) (root : State) : List Bytes → State
  | [] => H (publicInit pub root)
  | suffix :: rest => H (bytes (state H pub root rest) ++ suffix)

def reads (H : Bytes → State) (pub : Bytes) (root : State) :
    List Bytes → List (Bytes × State)
  | [] => [(publicInit pub root, H (publicInit pub root))]
  | suffix :: rest => reads H pub root rest ++
      [(bytes (state H pub root rest) ++ suffix, state H pub root (suffix :: rest))]

/-- All producing reads occur in order, before the selected decoder start.
Sublist retains duplicate/cached reads and permits intervening rejected work. -/
def Recorded (H : Bytes → State) (log : List (Bytes × State))
    (pub : Bytes) (root : State) (suffixes : List Bytes) : Prop :=
  (reads H pub root suffixes).Sublist log

/-- Full symbolic backtracking through any common frame-suffix sequence.
This does not identify the sequence decoded by decFinal; that attachment is
separate from the privacy-side production of the source path. -/
theorem root_eq_of_state_eq {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (own target : Bytes) (ownRoot targetRoot : State) (suffixes : List Bytes)
    (ho : Recorded H r.1 own ownRoot suffixes)
    (ht : Recorded H r.1 target targetRoot suffixes)
    (equal : state H own ownRoot suffixes = state H target targetRoot suffixes) :
    ownRoot = targetRoot := by
  induction suffixes with
  | nil =>
    have origins := AspisRR.KSDomain.equal_output_origin iv Q H r consistent budget outside
      (publicInit own ownRoot, H (publicInit own ownRoot))
      (publicInit target targetRoot, H (publicInit target targetRoot))
      (ho.subset List.mem_cons_self) (ht.subset List.mem_cons_self) equal
    exact AspisRR.KSDomain.publicInit_root_injective own target ownRoot targetRoot origins
  | cons suffix rest ih =>
    have origins := AspisRR.KSDomain.equal_output_origin iv Q H r consistent budget outside
      (bytes (state H own ownRoot rest) ++ suffix, state H own ownRoot (suffix :: rest))
      (bytes (state H target targetRoot rest) ++ suffix, state H target targetRoot (suffix :: rest))
      (ho.subset (List.mem_append_right _ List.mem_cons_self))
      (ht.subset (List.mem_append_right _ List.mem_cons_self)) equal
    have states : state H own ownRoot rest = state H target targetRoot rest :=
      AspisRR.ReadScope.bytes_injective (List.append_cancel_right origins)
    apply ih
    · exact (List.sublist_append_left _ _).trans ho
    · exact (List.sublist_append_left _ _).trans ht
    · exact states

/-- A fresh root cannot share the end of a recorded common-shape source path.
No NewStatement premise, preselected final statement, or second collision
charge is used. The paths may be selected after the whole run. -/
theorem fresh_path_separation {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (produced : List State) (own target : Bytes) (ownRoot targetRoot : State)
    (suffixes : List Bytes) (producedRoot : ownRoot ∈ produced)
    (fresh : targetRoot ∉ produced)
    (ho : Recorded H r.1 own ownRoot suffixes)
    (ht : Recorded H r.1 target targetRoot suffixes) :
    state H own ownRoot suffixes ≠ state H target targetRoot suffixes := by
  intro equal
  exact fresh ((root_eq_of_state_eq iv Q H r consistent budget outside
    own target ownRoot targetRoot suffixes ho ht equal) ▸ producedRoot)

#check @root_eq_of_state_eq
#print axioms root_eq_of_state_eq
#check @fresh_path_separation
#print axioms fresh_path_separation
end AspisRR.OriginPath
end
