import CausalPackPost13p
import AspisOneTxMergedRecovery

/- Authored specification. Only the one-transaction consumer is targeted. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable

def openings12c (p : Publication) (t : Nat) : List TreeOpening8 :=
  p.openings.map (fun q => treeOpening13p q t)
def indices12c (p : Publication) (t : Nat) : List Nat :=
  ((openings12c p t).map TreeOpening8.position).mergeSort (· ≤ ·) |>.eraseDups
/-- Level first, then increasing live index; occupied pairs consume no node.
Equal indices are merged before traversal, exactly as hashLeaves does after
checking equality of the received leaf digests. -/
def mergedPositions12c (p : Publication) (t : Nat) : List (Nat × Nat) :=
  positions13p 18 0 (indices12c p t)
def siblingLookup12c (p : Publication) (t d i : Nat) : Option State :=
  (openings12c p t).findSome? fun o =>
    if siblingIndex8 (o.position / 2^d) = i then o.siblings[d]? else none
/-- No hash, witness, coins or oracle. A missing sibling is explicit. -/
def mergedNodes12c (p : Publication) (t : Nat) : Option (List State) :=
  (mergedPositions12c p t).mapM fun z => siblingLookup12c p t z.1 z.2
/-- Public count predicate; source bound: one_tx.rs:840-842. Folded openings
must additionally be below 2^16 (shape13p enforces query/4). No universal
capacity theorem is asserted by naming this predicate. -/
def slotFits12c (p : Publication) : Prop :=
  ∀ t < 3, (mergedPositions12c p t).length ≤ (if t = 2 then 254 else 296)

theorem positions_siblings12c (os : List TreeOpening8) (n d : Nat) (is : List Nat)
    (cover : ∀ i ∈ is, ∃ o ∈ os, i = o.position / 2^d)
    (z : Nat × Nat) (hz : z ∈ positions13p n d is) :
    ∃ o ∈ os, d ≤ z.1 ∧ z.1 < d+n ∧
      z.2 = siblingIndex8 (o.position / 2^z.1) := by
  induction n generalizing d is with
  | zero => simp [positions13p] at hz
  | succ n ih =>
    simp only [positions13p, List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨i,hi,eq⟩ := List.mem_map.mp hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have hj' := (List.mem_filter.mp hj).1
      obtain ⟨o,ho,rfl⟩ := cover j hj'
      subst z
      exact ⟨o,ho,by omega,by omega,rfl⟩
    · apply ih (d+1) (nextLevel13p is).2 ?_ hz |>.imp fun o h =>
        ⟨h.1,by omega,by omega,h.2.2.2⟩
      intro i hi
      have hi' : i ∈ (is.map (· / 2)) := by
        simpa only [nextLevel13p, List.mem_eraseDups] using hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi'
      obtain ⟨o,ho,rfl⟩ := cover j hj
      exact ⟨o,ho,by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]⟩

theorem merged_nodes_are_siblings12c (p : Publication) (t : Nat)
    (z : Nat × Nat) (hz : z ∈ mergedPositions12c p t) :
    ∃ o ∈ openings12c p t, z.1 < 18 ∧
      z.2 = siblingIndex8 (o.position / 2^z.1) := by
  have h := positions_siblings12c (openings12c p t) 18 0 (indices12c p t) ?_ z hz
  · obtain ⟨o,ho,_,hd,he⟩ := h
    exact ⟨o,ho,by omega,he⟩
  · intro i hi
    have hi' : i ∈ (openings12c p t).map TreeOpening8.position := by
      simpa only [indices12c,List.mem_eraseDups,List.mem_mergeSort] using hi
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hi'
    exact ⟨o,ho,by simp⟩

/-- Exact address-level coverage/readback premise needed from the other lane:
for every opened path, its level-d sibling is the built tree's value at that
position. This does not assert coverage for any actual execution. -/
def OpenedSiblingReadback12c (p : Publication) (t : Nat) (node : Nat → Nat → State) : Prop :=
  ∀ o ∈ openings12c p t, ∀ d, d < 18 →
    o.siblings[d]? = some (node d (siblingIndex8 (o.position / 2^d)))

theorem sibling_lookup_built12c (p : Publication) (t d i : Nat)
    (node : Nat → Nat → State) (coverage : OpenedSiblingReadback12c p t node)
    (hd : d < 18) (existsPath : ∃ o ∈ openings12c p t,
      siblingIndex8 (o.position / 2^d) = i) :
    siblingLookup12c p t d i = some (node d i) := by
  unfold siblingLookup12c
  unfold OpenedSiblingReadback12c at coverage
  generalize openings12c p t = os at coverage existsPath ⊢
  induction os with
  | nil => simpa using existsPath
  | cons o os ih =>
    by_cases he : siblingIndex8 (o.position / 2^d) = i
    · simp only [List.findSome?_cons, if_pos he]
      simp only [coverage o (by simp) d hd, he, List.findSome?_cons]
    · simp only [List.findSome?_cons, if_neg he]
      apply ih
      · intro a ha; exact coverage a (by simp [ha])
      · obtain ⟨a,ha,h⟩ := existsPath
        exact ⟨a,(List.mem_cons.mp ha).resolve_left (by intro eq; subst a; contradiction),h⟩

theorem merged_lookup_built12c (p : Publication) (t : Nat)
    (node : Nat → Nat → State) (coverage : OpenedSiblingReadback12c p t node)
    (z : Nat × Nat) (hz : z ∈ mergedPositions12c p t) :
    siblingLookup12c p t z.1 z.2 = some (node z.1 z.2) := by
  obtain ⟨o,ho,hd,he⟩ := merged_nodes_are_siblings12c p t z hz
  exact sibling_lookup_built12c p t z.1 z.2 node coverage hd ⟨o,ho,he.symm⟩

#print axioms merged_nodes_are_siblings12c
#print axioms sibling_lookup_built12c
#print axioms merged_lookup_built12c
end PVSim.Causal
end
