import AspisRR325Semantics
import AspisRRSalt49Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt155
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46

/-- Read erasure used by the fixed node-parametric observer. -/
def reads (node : NodeAddress) (x : Public) (es : List SEvent) : List (Bytes × State) :=
  es.flatMap SEvent.erase |>.flatMap (Round320.eventReads node x)

/-- The canonical indexed tree records commits and nodes, never openings. -/
theorem tree_no_opening (node : NodeAddress) (tree : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (H : Bytes → State) (n i off : Nat) (l : Leaf) :
    Event.opening l ∉ (events node tree id leaf H n i off).flatMap SEvent.erase := by
  induction n generalizing i off with
  | zero => simp [events, SEvent.erase]
  | succ n ih =>
    simp only [events, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or,
      SEvent.erase, List.append_nil]
    exact ⟨⟨ih _ _, ih _ _⟩, by simp⟩

theorem completed_no_opening (node : NodeAddress) (tree : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (H : Bytes → State) (n : Nat) (l : Leaf) :
    Event.opening l ∉
      (RoundSalt49.completed node tree id leaf H n).flatMap SEvent.erase := by
  simpa only [RoundSalt49.completed, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, SEvent.erase, List.nil_append, List.append_nil] using
    tree_no_opening node tree id leaf H n 0 0 l

/-- No fixed-observer visibility can be inferred from a commit-only history. -/
theorem no_opening_not_visible (node : NodeAddress) (v : Invocation SRun)
    (absent : ∀ l, Event.opening l ∉ v.call.privateRun.erase.events) (l : Leaf) :
    ¬ Round325.Semantics.Visible node v l := fun visible => absent l visible.1

/-- An opening is a read, even if its address is already cached. -/
theorem append_opening_reads (node : NodeAddress) (x : Public)
    (es : List SEvent) (ls : List Leaf) :
    reads node x (es ++ ls.map (fun l => .ordinary (.opening l))) =
      reads node x es ++ ls.map (fun l => (l.address,l.label)) := by
  have onlyOpen : reads node x (ls.map (fun l => .ordinary (.opening l))) =
      ls.map (fun l => (l.address,l.label)) := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simpa only [reads, List.map_cons, List.flatMap_cons, List.flatMap_nil,
        SEvent.erase, Round320.eventReads, List.append_nil, List.nil_append, List.cons_append] using
        congrArg (List.cons (l.address,l.label)) ih
  change ((es ++ ls.map (fun l => SEvent.ordinary (.opening l))).flatMap SEvent.erase).flatMap _ = _
  rw [List.flatMap_append, List.flatMap_append]
  exact congrArg (List.append (reads node x es)) onlyOpen

/-- Appending a nonempty opening list cannot preserve the complete issued log.
This is a list theorem; it does not evaluate an honest tree. -/
theorem nonempty_openings_change_reads (node : NodeAddress) (x : Public)
    (es : List SEvent) (ls : List Leaf) (nonempty : ls ≠ []) :
    reads node x (es ++ ls.map (fun l => .ordinary (.opening l))) ≠ reads node x es := by
  intro same
  have lengths := congrArg List.length same
  rw [append_opening_reads, List.length_append, List.length_map] at lengths
  exact nonempty (List.length_eq_zero_iff.mp (by omega))

/-- Correct nearby transport: fixed-observer visibility, rather than a saved
leaf alone, contradicts the same-instance KnownLabel exclusion. -/
theorem known_exclusion_of_visible (node : NodeAddress) (calls : List (Invocation SRun))
    (j : Nat) (v : Invocation SRun) (l : Leaf)
    (atCall : calls[j]? = some v) (visible : Round325.Semantics.Visible node v l) :
    Round325.Semantics.KnownLabel node calls l.instanceId l.label := by
  exact ⟨j,v,l,List.getElem?_eq_some_iff.mp atCall |>.1,atCall,visible,rfl,rfl⟩

#print axioms tree_no_opening
#print axioms completed_no_opening
#print axioms no_opening_not_visible
#print axioms append_opening_reads
#print axioms nonempty_openings_change_reads
#print axioms known_exclusion_of_visible
end AspisRR.RoundSalt155
end
