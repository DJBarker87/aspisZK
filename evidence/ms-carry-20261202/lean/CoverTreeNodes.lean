import CoverAddressPath

/-! Every parent-node byte address is reachable already in the first native
C1 tree. Oracle answers may vary independently along an answer branch, as
required by ComposeP.addresses. No consistent-oracle assumption is needed. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] ComposeP.addresses treeCode PModel.width Finset.univ

theorem byte_bind_left {O R : Type} (n : Nat) (p : Program Bytes State O)
    (f : O → Program Bytes State R) :
    ComposeP.addresses n p ⊆ ComposeP.addresses n (bind p f) := by
  have h := readSet_bind_left n (mark33 0 .statement p 0)
    (fun o => mark33 0 .statement (f o) 0)
  simpa only [readSet,erase_bind33,erase_mark33] using h

theorem byte_bind_cont {O R : Type} {p : Program Bytes State O} {L : Nat} {o : O}
    (path : PPath p L o) (f : O → Program Bytes State R) (n : Nat) :
    ComposeP.addresses n (f o) ⊆ ComposeP.addresses (L+n) (bind p f) := by
  have h := readSet_bind_cont (PPath_mark44 0 .statement path 0)
    (fun o => mark33 0 .statement (f o) 0) n
  simpa only [readSet,erase_bind33,erase_mark33] using h

theorem byte_askAll_cont {O : Type} (addrs : List Bytes)
    (f : List State → Program Bytes State O) (vs : List State)
    (length : vs.length = addrs.length) (n : Nat) :
    ComposeP.addresses n (f vs) ⊆ ComposeP.addresses (addrs.length+n) (askAll addrs f) := by
  have path := PPath_askAll44 addrs Program.done vs length (PPath.done vs)
  rw [Nat.add_zero] at path
  simpa only [askAll_pure_bind33] using byte_bind_cont path f n

theorem byte_askAll_mem {O : Type} (addrs : List Bytes)
    (f : List State → Program Bytes State O) (q : Bytes) (hq : q ∈ addrs) :
    q ∈ ComposeP.addresses addrs.length (askAll addrs f) := by
  induction addrs generalizing f with
  | nil => cases hq
  | cons a rest ih =>
    rw [List.length_cons,askAll,ComposeP.addresses]
    rcases List.mem_cons.mp hq with he | hq
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨0,Finset.mem_univ _,ih (fun vs => f (0::vs)) hq⟩)

/-- The first parent layer asks any chosen pair of child labels, because the
preceding leaf-answer list can contain that pair in its first two positions. -/
theorem node_mem_tree (x : AspisRR.Public) (d : PModel.Input) (h : Nat)
    (positive : 0 < h) (left right : State) :
    frameAddress x (.node left right) ∈
      ComposeP.addresses (PModel.width h 0 + PModel.width h 1) (treeCode x d h) := by
  have width0 : 2 ≤ PModel.width h 0 := by
    unfold PModel.width
    simp only [Nat.sub_zero]
    calc
      2 = 2^1 := by omega
      _ ≤ 2^h := Nat.pow_le_pow_right (by omega) positive
  have width1 : 0 < PModel.width h 1 := by
    unfold PModel.width
    exact Nat.two_pow_pos _
  let vs : List State := left :: right :: List.replicate (PModel.width h 0 - 2) 0
  have len : vs.length = PModel.width h 0 := by
    simp only [vs,List.length_cons,List.length_replicate]
    omega
  unfold treeCode
  have counts : ((List.range (PModel.width h 0)).map
      (fun i => frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)))).length = PModel.width h 0 := by
    simp only [List.length_map,List.length_range]
  nth_rw 1 [← counts]
  apply byte_askAll_cont _ _ vs (len.trans counts.symm)
  cases h with
  | zero => omega
  | succ h =>
    unfold levelsCode
    have mem : frameAddress x (.node left right) ∈
        (List.range (PModel.width (h+1) (0+1))).map
          (fun i => frameAddress x (.node (answerAt vs (2*i)) (answerAt vs (2*i+1)))) := by
      apply List.mem_map.mpr
      refine ⟨0,List.mem_range.mpr width1,?_⟩
      simp only [Nat.mul_zero,Nat.zero_add,answerAt,vs,List.getElem?_cons_zero,
        List.getElem?_cons_succ,Option.getD_some]
    have count : ((List.range (PModel.width (h+1) (0+1))).map
        (fun i => frameAddress x (.node (answerAt vs (2*i)) (answerAt vs (2*i+1))))).length =
        PModel.width (h+1) 1 := by simp only [List.length_map,List.length_range]
    nth_rw 1 [← count]
    exact byte_askAll_mem _ _ _ mem

end ManySpend.Cover
end
#print axioms ManySpend.Cover.byte_bind_left
#print axioms ManySpend.Cover.byte_bind_cont
#print axioms ManySpend.Cover.byte_askAll_cont
#print axioms ManySpend.Cover.byte_askAll_mem
#print axioms ManySpend.Cover.node_mem_tree
