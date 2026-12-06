import CoverTreeNodes

/-! A constant-answer tree run realizes any root and any received start state.
All bounds use the existing symbolic tree count; no concrete tree is reduced. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeSeparation36sP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] ComposeP.addresses treeCode PModel.offset Finset.univ

/-- An actual byte-oracle run is one of the branches in the address union. -/
theorem byte_eval_mem {O : Type} (H : Hash) (p : Program Bytes State O)
    (z : Bytes × State) (hz : z ∈ (eval H p).1) :
    z.1 ∈ ComposeP.addresses (eval H p).1.length p := by
  induction p with
  | done o => cases hz
  | ask a k ih =>
    simp only [eval,List.mem_cons] at hz
    simp only [eval,List.length_cons,ComposeP.addresses]
    rcases hz with he | hz
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst he))
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨H a,Finset.mem_univ _,ih (H a) hz⟩)

/-- Every root-dependent semantic-start address occurs in the native tree. -/
theorem start_mem_tree (x : AspisRR.Public) (d : PModel.Input) (h : Nat) (root : State) :
    frameAddress x (.start root) ∈
      ComposeP.addresses (PModel.offset h (h+1)+1) (treeCode x d h) := by
  let H : Hash := fun _ => root
  have fold : PModel.foldRow x H d h 0 = root := by cases h <;> rfl
  have mem : (frameAddress x (.start root),root) ∈ (eval H (treeCode x d h)).1 := by
    rw [tree_body_prefix36s,fold]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hit := byte_eval_mem H (treeCode x d h) (frameAddress x (.start root),root) mem
  simpa only [c1_full_count36s] using hit

/-- The received start answer is an arbitrary chosen state, with a symbolic
complete-tree path ready to attach to the native semantic continuation. -/
theorem tree_lastState_path (x : AspisRR.Public) (d : PModel.Input) (h : Nat) (state : State) :
    ∃ out, PPath (treeCode x d h) (PModel.offset h (h+1)+1) out ∧ lastState3 out = state := by
  let H : Hash := fun _ => state
  have path := ppath_eval44 H (treeCode x d h)
  rw [c1_full_count36s] at path
  refine ⟨_,path,?_⟩
  rw [treeCode_eval,lastState3_run]

end ManySpend.Cover
end
#print axioms ManySpend.Cover.byte_eval_mem
#print axioms ManySpend.Cover.start_mem_tree
#print axioms ManySpend.Cover.tree_lastState_path
