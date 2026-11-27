import AspisRR57ReadCoordinates

/-! Historical information on the actual occurrence stream. Private saves and
public openings are separate inventories. No private build label is declared
public merely because it was saved. All carriers are execution data. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round58
open FS AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57
attribute [local instance] Classical.propDecidable

/-- Exact fixed opening inventory, filtered by the fixed saved-label observer.
The entire Leaf is retained: instance/root/position/tag/payload/salt/label. -/
def visibleLeaves (x : Public) (h : History) (c : JointCall SRun) : List Leaf :=
  (c.privateRun.erase.events.filterMap fun e => match e with
    | .opening l => some l | _ => none).filter
      (fun l => l.saved ∈ Round47.trace x h c)

theorem visible_exact (x : Public) (h : History) (c : JointCall SRun) (l : Leaf) :
    l ∈ visibleLeaves x h c ↔ Round56.Visible ⟨x,h,c,[]⟩ l := by
  have opened : .opening l ∈ c.privateRun.erase.events →
      l.address ∈ Round47.opened x h c := by
    intro mem
    change l.address ∈ PVSim.Round23.opened c.privateRun.erase.events
    simp only [PVSim.Round23.opened, List.mem_toFinset, List.mem_filterMap]
    exact ⟨.opening l,mem,rfl⟩
  have inventory : l ∈ (c.privateRun.erase.events.filterMap fun e => match e with
      | .opening q => some q | _ => none) ↔ .opening l ∈ c.privateRun.erase.events := by
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨e,mem,eq⟩
      cases e <;> simp_all
    · intro mem; exact ⟨.opening l,mem,rfl⟩
  simp only [visibleLeaves,List.mem_filter,decide_eq_true_eq,inventory,Round56.Visible]
  exact ⟨fun h => ⟨h.1,opened h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

def Cell.visible : Cell → List Leaf
  | .outside _ _ _ => []
  | .call x h c => visibleLeaves x h c

/-- Whole completed-call cut in ALL-occurrence coordinates; outside reads
advance the cut but contribute no public leaf. Repeated calls form a union. -/
def information (es : List Cell) (cut : Nat) (id : CommitmentId) (root : State) : Finset Leaf :=
  (((es.take cut).flatMap Cell.visible).filter
    (fun l => l.instanceId = id ∧ l.root = root)).toFinset

/-- Exact observer semantics at the chronological cut, in both directions. -/
theorem information_exact (es : List Cell) (cut : Nat) (id : CommitmentId)
    (root : State) (l : Leaf) :
    l ∈ information es cut id root ↔
      l.instanceId = id ∧ l.root = root ∧
      ∃ m x h c, m < cut ∧ es[m]? = some (.call x h c) ∧
        Round56.Visible ⟨x,h,c,[]⟩ l := by
  simp only [information,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨mem,metadata⟩
    obtain ⟨cell,inPrefix,visible⟩ := List.mem_flatMap.mp mem
    obtain ⟨m,hit⟩ := List.mem_iff_getElem?.mp inPrefix
    have bound : m < cut := by
      by_contra bad
      rw [List.getElem?_eq_none (by have := List.length_take_le cut es; omega)] at hit
      cases hit
    have atCell : es[m]? = some cell := by simpa [List.getElem?_take,bound] using hit
    cases cell with
    | outside source a v => cases visible
    | call x h c => exact ⟨metadata.1,metadata.2,m,x,h,c,bound,atCell,(visible_exact x h c l).mp visible⟩
  · rintro ⟨hi,hr,m,x,h,c,bound,hit,visible⟩
    refine ⟨List.mem_flatMap.mpr ⟨.call x h c,?_,(visible_exact x h c l).mpr visible⟩,hi,hr⟩
    apply List.mem_of_getElem? (i := m)
    simpa [List.getElem?_take,bound] using hit

/-- Monotone history, with no uniqueness/freshness premise. -/
theorem information_mono (es : List Cell) (a b : Nat) (le : a ≤ b)
    (id : CommitmentId) (root : State) :
    information es a id root ⊆ information es b id root := by
  intro l mem
  obtain ⟨hi,hr,m,x,h,c,prior,hit,vis⟩ := (information_exact es a id root l).mp mem
  exact (information_exact es b id root l).mpr ⟨hi,hr,m,x,h,c,lt_of_lt_of_le prior le,hit,vis⟩

/-- The union does not conflate same-root distinct instances. -/
theorem information_instance (es : List Cell) (cut : Nat) (a b : CommitmentId)
    (root : State) (different : a ≠ b) :
    Disjoint (information es cut a root) (information es cut b root) := by
  apply Finset.disjoint_left.mpr
  intro l ha hb
  exact different (((information_exact es cut a root l).mp ha).1.symm.trans
    ((information_exact es cut b root l).mp hb).1)

/-- Full-cut occurrence inventory equals the original Round56 availability
predicate on the SAME invocation list. No provider row is needed for syntax. -/
theorem actual_available {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (id : CommitmentId) (root : State) (position : Nat) (address : Bytes) (label : State) :
    (∃ l ∈ information (scan H T) (scan H T).length id root,
      l.position = position ∧ l.address = address ∧ l.label = label) ↔
    Round56.Available (VisitTrace.run H T).2.2.2 (VisitTrace.run H T).2.2.2.length
      id root position address label := by
  have visible_calls (es : List Cell) :
      es.flatMap Cell.visible = (calls es).flatMap (fun v => visibleLeaves v.1 v.2.1 v.2.2) := by
    induction es with
    | nil => rfl
    | cons e es ih => cases e <;> simp [Cell.visible,Round57.calls,ih]
  simp only [information,List.take_length,visible_calls,calls_scan,List.flatMap_map,
    List.mem_toFinset,List.mem_filter,decide_eq_true_eq,List.mem_flatMap]
  constructor
  · rintro ⟨l,⟨⟨v,mem,vis⟩,hi,hr⟩,pos,addr,lab⟩
    obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
    have bound : k < (VisitTrace.run H T).2.2.2.length := by
      by_contra bad
      rw [List.getElem?_eq_none (by omega)] at hit
      cases hit
    exact ⟨k,v,l,bound,hit,
      (visible_exact v.publicInput v.history v.call l).mp vis,hi,hr,pos,addr,lab⟩
  · rintro ⟨k,v,l,_,hit,vis,hi,hr,pos,addr,lab⟩
    exact ⟨l,⟨⟨v,List.mem_of_getElem? hit,(visible_exact v.publicInput v.history v.call l).mpr vis⟩,
      hi,hr⟩,pos,addr,lab⟩

#print axioms visible_exact
#print axioms information_exact
#print axioms information_mono
#print axioms information_instance
#print axioms actual_available
end AspisRR.Round58
end
