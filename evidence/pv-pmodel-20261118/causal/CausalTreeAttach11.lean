import CausalActualRecovery10
import CausalTreeSlots10

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
attribute [local instance] Classical.propDecidable

/-- Transport an actual slot through concatenation. No address separation. -/
theorem packed_slot11 {A : Type} (before block after : List A) (i : Nat) (v : A)
    (hit : block[i]? = some v) :
    (before ++ block ++ after)[before.length+i]? = some v := by
  have hi : i < block.length := List.getElem?_eq_some_iff.mp hit |>.1
  rw [List.append_assoc,List.getElem?_append_right (by omega)]
  simpa only [Nat.add_sub_cancel_left,List.getElem?_append_left hi] using hit

/-- Erased references do not affect assembly's position-indexed lookups. -/
theorem leafData_restore11 (es : List SEvent) (n : Nat) (t : Tree) (i : Nat) :
    leafData8 (es.map (restore n)) t i = leafData8 es t i := by
  unfold leafData8
  simp only [List.findSome?_map]
  congr 1
  funext e
  cases e <;> rfl

theorem nodeData_restore11 (es : List SEvent) (n : Nat) (t : Tree) (l i : Nat) :
    nodeData8 (es.map (restore n)) t l i = nodeData8 es t l i := by
  cases l with
  | zero => simp only [nodeData8,leafData_restore11]
  | succ l =>
    unfold nodeData8
    simp only [List.findSome?_map]
    congr 1
    funext e
    cases e <;> rfl

theorem rootData_restore11 (es : List SEvent) (n : Nat) (t : Tree) :
    rootData8 (es.map (restore n)) t = rootData8 es t := by
  unfold rootData8
  simp only [List.findSome?_map]
  congr 2
  funext e
  cases e <;> rfl

/-- Pure domain substitution on retained receipts, with position unchanged. -/
def retag11 (t : Tree) (tag : Fin 256) : SEvent → SEvent
  | .commit _ l v p c o => .commit t {l with tag := tag} v p c o
  | .buildNode id _ l i le re a b v p c o => .buildNode id t l i le re a b v p c o
  | .treeBuilt id _ h j r => .treeBuilt id t h j r
  | e => e

def taggedBody11 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat)
    (t : Tree) (tag : Fin 256) : List SEvent :=
  (bodyEvents3 x H d h).map (retag11 t tag)

theorem tagged_leaf11 (x : Public) (H : Hash) (d : PModel.Input)
    (h i : Nat) (t : Tree) (tag : Fin 256) (hi : i < PModel.width h 0) :
    leafData8 (taggedBody11 x H d h t tag) t i =
      some ⟨tag,d.payload i,d.salt i,PModel.leafWord x H d i⟩ := by
  unfold leafData8 taggedBody11 bodyEvents3 PModel.closed
  simp only [List.map_append,List.findSome?_append,List.findSome?_map,
    Function.comp_def,PModel.leafEvent,PModel.leaf,retag11,true_and]
  rw [findSome_pick8 (List.range (PModel.width h 0)) i
    (fun j => OpenedLeaf8.mk tag (d.payload j) (d.salt j) (PModel.leafWord x H d j))
    (List.mem_range.mpr hi)]
  rfl

theorem tagged_node11 (x : Public) (H : Hash) (d : PModel.Input)
    (h l i : Nat) (t : Tree) (tag : Fin 256)
    (hl : l < h) (hi : i < PModel.width h (l+1)) :
    nodeData8 (taggedBody11 x H d h t tag) t (l+1) i =
      some (PModel.foldRow x H d (l+1) i) := by
  let f : SEvent → Option State := fun e => match e with
    | .buildNode _ t' l' i' _ _ _ _ v _ _ _ =>
        if t = t' ∧ l = l' ∧ i = i' then some v else none
    | _ => none
  change (taggedBody11 x H d h t tag).findSome? f = _
  have hn (j : Nat) :
      (((List.range (PModel.width h (j+1))).map
        (PModel.nodeEvent x H d h j (PModel.foldRow x H d j))).map (retag11 t tag)).findSome? f =
        if l = j then some (PModel.foldRow x H d (j+1) i) else none := by
    by_cases he : l = j
    · subst j
      simpa [List.findSome?_map,Function.comp_def,f,PModel.nodeEvent,PModel.foldRow,retag11] using
        (findSome_pick8 (List.range (PModel.width h (l+1))) i
          (fun z => PModel.foldRow x H d (l+1) z) (List.mem_range.mpr hi))
    · simp [List.findSome?_map,Function.comp_def,f,PModel.nodeEvent,retag11,he]
  simp only [taggedBody11,bodyEvents3,PModel.closed,List.map_append,List.findSome?_append]
  have hf : (((List.range (PModel.width h 0)).map
      (PModel.leafEvent x H d (PModel.foldRow x H d h 0))).map (retag11 t tag)).findSome? f = none := by
    simp [List.findSome?_map,Function.comp_def,f,PModel.leafEvent,retag11]
  rw [hf]
  simp only [List.map_flatMap,findSome_flatMap9,hn]
  rw [findSome_pick8 (List.range h) l
    (fun j => PModel.foldRow x H d (j+1) i) (List.mem_range.mpr hl)]
  rfl

theorem tagged_root11 (x : Public) (H : Hash) (d : PModel.Input)
    (h : Nat) (t : Tree) (tag : Fin 256) :
    rootData8 (taggedBody11 x H d h t tag) t = PModel.foldRow x H d h 0 := by
  simp [rootData8,taggedBody11,bodyEvents3,PModel.closed,List.findSome?_append,
    List.findSome?_map,findSome_flatMap9,Function.comp_def,PModel.leafEvent,
    PModel.nodeEvent,retag11,List.map_flatMap]

/-- Identity fields omitted by retag11 are not inspected by any assembly lookup. -/
theorem c2_lookup_substitution11 (es : List SEvent) (i l : Nat) :
    leafData8 (es.map Semantic.c2Event) .C2 i = leafData8 (es.map (retag11 .C2 0xf1)) .C2 i ∧
    nodeData8 (es.map Semantic.c2Event) .C2 l i = nodeData8 (es.map (retag11 .C2 0xf1)) .C2 l i ∧
    rootData8 (es.map Semantic.c2Event) .C2 = rootData8 (es.map (retag11 .C2 0xf1)) .C2 := by
  have hf : ∀ e : SEvent, (match Semantic.c2Event e with
      | .commit t' z v _ _ _ => if Tree.C2 = t' ∧ i = z.position then some (OpenedLeaf8.mk z.tag z.payload z.salt v) else none
      | _ => none) = (match retag11 .C2 0xf1 e with
      | .commit t' z v _ _ _ => if Tree.C2 = t' ∧ i = z.position then some (OpenedLeaf8.mk z.tag z.payload z.salt v) else none
      | _ => none) := by intro e; cases e <;> rfl
  have hleaf : leafData8 (es.map Semantic.c2Event) .C2 i = leafData8 (es.map (retag11 .C2 0xf1)) .C2 i := by
    simp only [leafData8,List.findSome?_map]
    congr 1
    funext e
    exact hf e
  refine ⟨hleaf,?_,?_⟩
  · cases l with
    | zero => simp only [nodeData8,hleaf]
    | succ l =>
      simp only [nodeData8,List.findSome?_map]
      congr 1
      funext e
      cases e <;> rfl
  · simp only [rootData8,List.findSome?_map]
    congr 2
    funext e
    cases e <;> rfl

theorem folded_lookup_substitution11 (es : List SEvent) (i l : Nat) :
    leafData8 (es.map foldedEvent6) .folded i = leafData8 (es.map (retag11 .folded 0x72)) .folded i ∧
    nodeData8 (es.map foldedEvent6) .folded l i = nodeData8 (es.map (retag11 .folded 0x72)) .folded l i ∧
    rootData8 (es.map foldedEvent6) .folded = rootData8 (es.map (retag11 .folded 0x72)) .folded := by
  have hleaf : leafData8 (es.map foldedEvent6) .folded i = leafData8 (es.map (retag11 .folded 0x72)) .folded i := by
    simp only [leafData8,List.findSome?_map]
    congr 1
    funext e
    cases e <;> rfl
  refine ⟨hleaf,?_,?_⟩
  · cases l with
    | zero => simp only [nodeData8,hleaf]
    | succ l =>
      simp only [nodeData8,List.findSome?_map]
      congr 1
      funext e
      cases e <;> rfl
  · simp only [rootData8,List.findSome?_map]
    congr 2
    funext e
    cases e <;> rfl

theorem c2_retained_leaf11 (x : Public) (H : Hash) (d : PModel.Input)
    (h i : Nat) (hi : i < PModel.width h 0) :
    leafData8 (Semantic.tree x H d h) .C2 i =
      some ⟨0xf1,d.payload i,d.salt i,PModel.leafWord x (Semantic.c2Hash H) d i⟩ := by
  rw [← body_c2_events3]
  rw [(c2_lookup_substitution11 _ i 0).1]
  exact tagged_leaf11 x (Semantic.c2Hash H) d h i .C2 0xf1 hi

theorem c2_retained_node11 (x : Public) (H : Hash) (d : PModel.Input)
    (h l i : Nat) (hl : l < h) (hi : i < PModel.width h (l+1)) :
    nodeData8 (Semantic.tree x H d h) .C2 (l+1) i =
      some (PModel.foldRow x (Semantic.c2Hash H) d (l+1) i) := by
  rw [← body_c2_events3,(c2_lookup_substitution11 _ i (l+1)).2.1]
  exact tagged_node11 x (Semantic.c2Hash H) d h l i .C2 0xf1 hl hi

theorem c2_retained_root11 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    rootData8 (Semantic.tree x H d h) .C2 = Semantic.root x H d h := by
  rw [← body_c2_events3,(c2_lookup_substitution11 _ 0 0).2.2]
  exact tagged_root11 x (Semantic.c2Hash H) d h .C2 0xf1

theorem folded_retained_leaf11 (x : Public) (H : Hash) (d : PModel.Input)
    (h i : Nat) (hi : i < PModel.width h 0) :
    leafData8 (foldedEvents6 x H d h) .folded i =
      some ⟨0x72,d.payload i,d.salt i,PModel.leafWord x (foldedHash6 H) d i⟩ := by
  unfold foldedEvents6
  rw [(folded_lookup_substitution11 _ i 0).1]
  exact tagged_leaf11 x (foldedHash6 H) d h i .folded 0x72 hi

theorem folded_retained_node11 (x : Public) (H : Hash) (d : PModel.Input)
    (h l i : Nat) (hl : l < h) (hi : i < PModel.width h (l+1)) :
    nodeData8 (foldedEvents6 x H d h) .folded (l+1) i =
      some (PModel.foldRow x (foldedHash6 H) d (l+1) i) := by
  unfold foldedEvents6
  rw [(folded_lookup_substitution11 _ i (l+1)).2.1]
  exact tagged_node11 x (foldedHash6 H) d h l i .folded 0x72 hl hi

theorem folded_retained_root11 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    rootData8 (foldedEvents6 x H d h) .folded = foldedRoot6 x H d h := by
  unfold foldedEvents6
  rw [(folded_lookup_substitution11 _ 0 0).2.2]
  exact tagged_root11 x (foldedHash6 H) d h .folded 0x72

#print axioms packed_slot11
#print axioms leafData_restore11
#print axioms nodeData_restore11
#print axioms rootData_restore11
#print axioms tagged_leaf11
#print axioms tagged_node11
#print axioms tagged_root11
#print axioms c2_lookup_substitution11
#print axioms folded_lookup_substitution11
#print axioms c2_retained_leaf11
#print axioms c2_retained_node11
#print axioms c2_retained_root11
#print axioms folded_retained_leaf11
#print axioms folded_retained_node11
#print axioms folded_retained_root11
end PVSim.Causal
end
