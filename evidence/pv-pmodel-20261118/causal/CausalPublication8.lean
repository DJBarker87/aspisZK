import CausalExact6

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- Encoded payloads, exactly as absorbed; no serializer is selected here. -/
structure PublishedRecord8 where
  row : Nat
  payload : Bytes

structure OpenedLeaf8 where
  tag : Fin 256
  payload : Bytes
  salt : State
  digest : State

structure TreeOpening8 where
  tree : Tree
  position : Nat
  leaf : OpenedLeaf8
  siblings : List State

structure QueryOpening8 where
  query : Nat
  c1 : TreeOpening8
  c2 : TreeOpening8
  folded : TreeOpening8

structure Publication where
  roots : State × State × State
  records : List PublishedRecord8
  queries : List Nat
  openings : List QueryOpening8

/-- Byte encoding is deliberately an uninterpreted function parameter. -/
abbrev Serializer8 := Publication → Bytes

def leafData8 (es : List SEvent) (t : Tree) (i : Nat) : Option OpenedLeaf8 :=
  es.findSome? fun e => match e with
    | .commit t' l v _ _ _ =>
        if t = t' ∧ i = l.position then some ⟨l.tag,l.payload,l.salt,v⟩ else none
    | _ => none

def nodeData8 (es : List SEvent) (t : Tree) (level i : Nat) : Option State :=
  match level with
  | 0 => (leafData8 es t i).map OpenedLeaf8.digest
  | l+1 => es.findSome? fun e => match e with
      | .buildNode _ t' l' i' _ _ _ _ v _ _ _ =>
          if t = t' ∧ l = l' ∧ i = i' then some v else none
      | _ => none

def rootData8 (es : List SEvent) (t : Tree) : State :=
  (es.findSome? fun e => match e with
    | .treeBuilt _ t' _ _ r => if t = t' then some r else none
    | _ => none).getD zero

def siblingIndex8 (i : Nat) : Nat := if i % 2 = 0 then i+1 else i-1

def openingData8 (es : List SEvent) (t : Tree) (i : Nat) : TreeOpening8 :=
  ⟨t,i,(leafData8 es t i).getD ⟨0,[],zero,zero⟩,
    (List.range 18).map fun l =>
      (nodeData8 es t l (siblingIndex8 (i / 2^l))).getD zero⟩

/-- Only memory readback: the two earlier trees are retained structured events;
the third tree is retained by the opening continuation. Folded positions are u/4. -/
def assemble8 (o : Result6) (op : OpeningResult6) (qs : List Nat) : Publication :=
  let es := o.priorResult.priorCall.privateRun.events ++ op.tree
  let row14 := o.priorResult.priorCall.privateRun.events.filterMap fun e => match e with
    | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
        if r = 14 then some (PublishedRecord8.mk r p) else none
    | _ => none
  let semantic := o.priorResult.rows.map fun z => PublishedRecord8.mk z.row z.payload
  let opening := op.first.map (fun b => PublishedRecord8.mk b.row b.payload) ++
    (op.second.toList.map fun b => PublishedRecord8.mk b.row b.payload) ++
    (op.queries.toList.map fun q => PublishedRecord8.mk 31 q.payload)
  ⟨(rootData8 es .C1,rootData8 es .C2,rootData8 es .folded),
    row14 ++ semantic ++ opening,qs,
    qs.map fun q => ⟨q,openingData8 es .C1 q,openingData8 es .C2 q,
      openingData8 es .folded (q/4)⟩⟩

/-- Assembly does not ask even if its input data are malformed. -/
def publicationCode8 (o : Result6) (op : OpeningResult6) (qs : List Nat) :
    Program Bytes State Publication := .done (assemble8 o op qs)

theorem publicationCode8_eval (H : Hash) (o : Result6) (op : OpeningResult6) (qs : List Nat) :
    eval H (publicationCode8 o op qs) = ([],assemble8 o op qs) := rfl

theorem openingData8_leaf (es : List SEvent) (t : Tree) (i : Nat) (v : OpenedLeaf8)
    (h : leafData8 es t i = some v) : (openingData8 es t i).leaf = v := by
  simp [openingData8,h]

theorem openingData8_sibling (es : List SEvent) (t : Tree) (i l : Nat) (hl : l < 18) :
    (openingData8 es t i).siblings[l]? =
      some ((nodeData8 es t l (siblingIndex8 (i / 2^l))).getD zero) := by
  simp [openingData8,List.getElem?_map,List.getElem?_range hl]

theorem assemble8_openings (o : Result6) (op : OpeningResult6) (qs : List Nat) :
    (assemble8 o op qs).openings = qs.map (fun q =>
      let es := o.priorResult.priorCall.privateRun.events ++ op.tree
      QueryOpening8.mk q (openingData8 es .C1 q) (openingData8 es .C2 q)
        (openingData8 es .folded (q/4))) := rfl

#print axioms publicationCode8_eval
#print axioms openingData8_leaf
#print axioms openingData8_sibling
#print axioms assemble8_openings
end PVSim.Causal
end
