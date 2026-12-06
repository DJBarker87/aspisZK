import CausalTreeLookup9

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- Read count of an arbitrary number of completed levels. -/
theorem closed_reads_length10 (x : Public) (H : Hash) (d : PModel.Input)
    (h : Nat) (root : State) (n : Nat) :
    (sreads x (PModel.closed x H d h root n)).length = PModel.offset h (n+1) := by
  induction n with
  | zero => simp [PModel.closed,leaf_reads3,PModel.offset]
  | succ n ih =>
    rw [PModel.closed_succ,sreads_append,List.length_append,ih,node_reads3]
    simp only [List.length_map,List.length_range,PModel.offset]

/-- The i-th leaf is the i-th ACTUAL tree-body read. -/
theorem body_leaf_slot10 (x : Public) (H : Hash) (d : PModel.Input) (h i : Nat)
    (hi : i < PModel.width h 0) :
    (eval H (treeBodyCode3 x d h)).1[i]? =
      some (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)),PModel.leafWord x H d i) := by
  rw [treeCode_eval3]
  simp only [bodyEvents3,PModel.closed,sreads_append,leaf_reads3]
  rw [List.getElem?_append_left (by
    simp only [List.length_append,List.length_map,List.length_range]
    omega)]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [List.getElem?_map,List.getElem?_range hi]

/-- Parent slots follow all leaves and earlier completed levels. Height and
level stay symbolic; no concrete tree is reduced. -/
theorem body_node_slot10 (x : Public) (H : Hash) (d : PModel.Input)
    (h l i : Nat) (hl : l < h) (hi : i < PModel.width h (l+1)) :
    (eval H (treeBodyCode3 x d h)).1[PModel.offset h (l+1)+i]? =
      some (frameAddress x (.node (PModel.foldRow x H d l (2*i))
        (PModel.foldRow x H d l (2*i+1))),PModel.foldRow x H d (l+1) i) := by
  rw [treeCode_eval3]
  rw [← suffix_closed3 x H d h (l+1) (h-(l+1)) (by omega)]
  rw [PModel.closed_succ]
  simp only [sreads_append,List.append_assoc]
  rw [List.getElem?_append_right (by rw [closed_reads_length10]; omega)]
  rw [closed_reads_length10]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa only [node_reads3,List.length_map,List.length_range] using hi)]
  simp [node_reads3,List.getElem?_map,List.getElem?_range hi,PModel.foldRow]

/-- Generic list transport keeps chronological slots under a frame-domain
substitution, including repeated addresses. -/
theorem readdress_slot10 {O : Type} (x : Public) (H : Hash) (f : Bytes → Bytes)
    (p : Program Bytes State O) (j : Nat) :
    (eval H (readdress3 f p)).1[j]? =
      ((eval (fun a => H (f a)) p).1[j]?).map (fun q => (f q.1,q.2)) := by
  simp only [readdress3_eval,List.getElem?_map]

theorem c2_leaf_slot10 (x : Public) (H : Hash) (d : PModel.Input) (h i : Nat)
    (hi : i < PModel.width h 0) :
    (eval H (c2Code3 x d h)).1[i]? =
      some (frameAddress x (.leaf 0xf1 (d.payload i) (d.salt i)),
        PModel.leafWord x (Semantic.c2Hash H) d i) := by
  simp only [c2Code3,eval_bind,readdress3_eval,eval,List.append_nil]
  rw [List.getElem?_map]
  change ((eval (Semantic.c2Hash H) (treeBodyCode3 x d h)).1[i]?).map _ = _
  rw [body_leaf_slot10 x (Semantic.c2Hash H) d h i hi]
  simp [frameAddress,AspisRR.Fixed.saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,Semantic.c2Address]

theorem folded_leaf_slot10 (x : Public) (H : Hash) (d : PModel.Input) (h i : Nat)
    (hi : i < PModel.width h 0) :
    (eval H (foldedTreeCode6 x d h)).1[i]? =
      some (frameAddress x (.leaf 0x72 (d.payload i) (d.salt i)),
        PModel.leafWord x (foldedHash6 H) d i) := by
  simp only [foldedTreeCode6,eval_bind,readdress3_eval,eval,List.append_nil]
  rw [List.getElem?_map]
  change ((eval (foldedHash6 H) (treeBodyCode3 x d h)).1[i]?).map _ = _
  rw [body_leaf_slot10 x (foldedHash6 H) d h i hi]
  simp [frameAddress,AspisRR.Fixed.saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,foldedAddress6]

theorem c2_node_slot10 (x : Public) (H : Hash) (d : PModel.Input)
    (h l i : Nat) (hl : l < h) (hi : i < PModel.width h (l+1)) :
    (eval H (c2Code3 x d h)).1[PModel.offset h (l+1)+i]? =
      some (frameAddress x (.node (PModel.foldRow x (Semantic.c2Hash H) d l (2*i))
        (PModel.foldRow x (Semantic.c2Hash H) d l (2*i+1))),PModel.foldRow x (Semantic.c2Hash H) d (l+1) i) := by
  simp only [c2Code3,eval_bind,readdress3_eval,eval,List.append_nil]
  rw [List.getElem?_map]
  change ((eval (Semantic.c2Hash H) (treeBodyCode3 x d h)).1[PModel.offset h (l+1)+i]?).map _ = _
  rw [body_node_slot10 x (Semantic.c2Hash H) d h l i hl hi]
  simp [frameAddress,AspisRR.Fixed.nodeAddress,Semantic.c2Address]

theorem folded_node_slot10 (x : Public) (H : Hash) (d : PModel.Input)
    (h l i : Nat) (hl : l < h) (hi : i < PModel.width h (l+1)) :
    (eval H (foldedTreeCode6 x d h)).1[PModel.offset h (l+1)+i]? =
      some (frameAddress x (.node (PModel.foldRow x (foldedHash6 H) d l (2*i))
        (PModel.foldRow x (foldedHash6 H) d l (2*i+1))),PModel.foldRow x (foldedHash6 H) d (l+1) i) := by
  simp only [foldedTreeCode6,eval_bind,readdress3_eval,eval,List.append_nil]
  rw [List.getElem?_map]
  change ((eval (foldedHash6 H) (treeBodyCode3 x d h)).1[PModel.offset h (l+1)+i]?).map _ = _
  rw [body_node_slot10 x (foldedHash6 H) d h l i hl hi]
  simp [frameAddress,AspisRR.Fixed.nodeAddress,foldedAddress6]

theorem offset_invariant10 (h n : Nat) (hn : n ≤ h) :
    PModel.offset h n + 2*PModel.width h n = 2^(h+1) := by
  induction n with
  | zero => simp [PModel.offset,PModel.width,Nat.pow_succ,Nat.mul_comm]
  | succ n ih =>
    have hi := ih (by omega)
    have hw : PModel.width h n = 2*PModel.width h (n+1) := by
      unfold PModel.width
      rw [show h-n = h-(n+1)+1 by omega,Nat.pow_succ]
      omega
    change PModel.offset h n + PModel.width h n + 2*PModel.width h (n+1) = _
    omega

theorem offset_closed10 (h n : Nat) (hn : n ≤ h+1) :
    PModel.offset h n = 2^(h+1)-2^(h+1-n) := by
  by_cases hnh : n ≤ h
  · have hi := offset_invariant10 h n hnh
    have hp : 2^(h+1-n) = 2*PModel.width h n := by
      unfold PModel.width
      rw [show h+1-n = h-n+1 by omega,Nat.pow_succ]
      omega
    omega
  · have he : n = h+1 := by omega
    subst n
    have hi := Semantic.offset_full h
    simp only [Nat.sub_self,Nat.pow_zero]
    omega

#print axioms c2_node_slot10
#print axioms folded_node_slot10
#print axioms offset_closed10
#print axioms body_node_slot10
#print axioms closed_reads_length10
#print axioms body_leaf_slot10
#print axioms readdress_slot10
#print axioms c2_leaf_slot10
#print axioms folded_leaf_slot10
end PVSim.Causal
end
