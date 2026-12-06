import AspisSimulatorAligned
import GuardIndepTree

/-! Auxiliary tree reader. Layout slots are obtained from the existing public
footprint, so this file introduces no independent layout pin. Every query is
built from the shared salted-leaf or node constructor. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open HonestCall
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.ComposeFactor33P PTOP.ComposeReplayX V1Close
open AspisRR.Fixed
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Slot := Block33 × Nat
abbrev TreeReader := Block33 → Nat → State

def treeSlot (t : Fin 3) (level pos : Nat) : Slot :=
  let root := rootValueSlots.getD t.val (.prefixTranscript, 0)
  (root.1, root.2 - PModel.offset treeHeightX treeHeightX +
    PModel.offset treeHeightX level + pos)

def opening (q : QueryOpening8) (t : Fin 3) : TreeOpening8 :=
  if t = 0 then q.c1 else if t = 1 then q.c2 else q.folded

inductive Task where
  | leaf (target : Slot) (tag : Fin 256) (payload : Bytes) (salt : State)
  | node (target left right : Slot)

def Task.target : Task → Slot
  | .leaf s _ _ _ => s
  | .node s _ _ => s

def Task.address (tr : TreeReader) : Task → Bytes
  | .leaf _ tag payload salt => saltedLeafAddress tag payload salt
  | .node _ left right => nodeAddress (tr left.1 left.2) (tr right.1 right.2)

def setLabel (tr : TreeReader) (slot : Slot) (answer : State) : TreeReader :=
  fun b n => if (b,n) = slot then answer else tr b n

/-- A level is read only after every preceding level; repeated slots use the
same oracle answer. In particular an opened sibling is replaced before its
parent address is formed. -/
def readTasks : List Task → TreeReader → Program Bytes State TreeReader
  | [], tr => .done tr
  | task :: rest, tr => .ask (task.address tr) fun answer =>
      readTasks rest (setLabel tr task.target answer)

def leafTasks (p : PVSim.Causal.Publication) : List Task :=
  p.openings.flatMap fun q => (List.finRange 3).map fun t =>
    let o := opening q t
    .leaf (treeSlot t 0 o.position) o.leaf.tag o.leaf.payload o.leaf.salt

def levelTasks (p : PVSim.Causal.Publication) (level : Nat) : List Task :=
  p.openings.flatMap fun q => (List.finRange 3).map fun t =>
    let pos := (opening q t).position / 2^level
    .node (treeSlot t level pos)
      (treeSlot t (level-1) (2*pos)) (treeSlot t (level-1) (2*pos+1))

def treeTasks (p : PVSim.Causal.Publication) : List Task :=
  leafTasks p ++ (List.range (treeHeightX-1)).flatMap (fun l => levelTasks p (l+1))

def replaceOpening (tr : TreeReader) (t : Fin 3) (o : TreeOpening8) : TreeOpening8 :=
  { o with
    leaf := { o.leaf with digest := let s := treeSlot t 0 o.position; tr s.1 s.2 }
    siblings := (List.range treeHeightX).map fun l =>
      let s := treeSlot t l (siblingIndex8 (o.position / 2^l)); tr s.1 s.2 }

def replacePublication (tr : TreeReader) (p : PVSim.Causal.Publication) : PVSim.Causal.Publication :=
  { p with openings := p.openings.map fun q =>
      { q with c1 := replaceOpening tr 0 q.c1,
               c2 := replaceOpening tr 1 q.c2,
               folded := replaceOpening tr 2 q.folded } }

/-- Exactly three closing patches, formed from the level immediately below
roots, after its oracle answers have been read. Root labels stay fresh. -/
def topPatches (tr : TreeReader) : List (Bytes × State) :=
  (List.finRange 3).map fun t =>
    let l := treeSlot t (treeHeightX-1) 0
    let r := treeSlot t (treeHeightX-1) 1
    let root := treeSlot t treeHeightX 0
    (nodeAddress (tr l.1 l.2) (tr r.1 r.2), tr root.1 root.2)

theorem topPatches_length (tr : TreeReader) : (topPatches tr).length = 3 := by
  simp [topPatches]

theorem roots_unchanged (tr : TreeReader) (p : PVSim.Causal.Publication) :
    (replacePublication tr p).roots = p.roots := rfl

theorem task_address_shape (task : Task) (tr : TreeReader) :
    (∃ tag payload salt, task.address tr = saltedLeafAddress tag payload salt) ∨
    (∃ left right, task.address tr = nodeAddress left right) := by
  cases task with
  | leaf s tag payload salt => exact Or.inl ⟨tag, payload, salt, rfl⟩
  | node s left right => exact Or.inr ⟨tr left.1 left.2, tr right.1 right.2, rfl⟩

/-- A generic postcondition transport through the finite shared-reader code. -/
theorem returns_readTasks_bind {R : Type} (tasks : List Task) (next : TreeReader → Program Bytes State R)
    (P : R → Prop) (h : ∀ tr r, AspisRR.RealDelivered.returns (next tr) r → P r) :
    ∀ tr r, AspisRR.RealDelivered.returns ((readTasks tasks tr).bind next) r → P r := by
  induction tasks with
  | nil => intro tr r hr; exact h tr r hr
  | cons task rest ih =>
    intro tr r hr
    obtain ⟨answer, ha⟩ := hr
    exact ih _ r ha

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.topPatches_length
#print axioms ManySpend.Rpl.roots_unchanged
#print axioms ManySpend.Rpl.task_address_shape
#print axioms ManySpend.Rpl.returns_readTasks_bind
