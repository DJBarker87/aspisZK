import AspisPrivacyCertificate62k0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- ADDED named premises: oracle faithfulness of both rows and equality of
all input fields. These are generic deterministic reconstruction hypotheses. -/
theorem semantic_row_unique62 (H : Hash) (x : AspisRR.Public) (a b : Row4)
    (left_added : ∀ e ∈ a.reads x, H e.1 = e.2)
    (right_added : ∀ e ∈ b.reads x, H e.1 = e.2)
    (before_added : a.before = b.before) (row_added : a.row = b.row)
    (tag_added : a.tag = b.tag) (payload_added : a.payload = b.payload) : a = b := by
  have a0 := left_added _ (by simp only [Row4.reads,List.mem_cons]; exact Or.inl rfl)
  have b0 := right_added _ (by simp only [Row4.reads,List.mem_cons]; exact Or.inl rfl)
  have e0 : a.absorbed = b.absorbed := by
    rw [before_added,row_added,tag_added,payload_added] at a0
    exact a0.symm.trans b0
  have a1 := left_added _ (by simp only [Row4.reads,List.mem_cons]; exact Or.inr (Or.inl rfl))
  have b1 := right_added _ (by simp only [Row4.reads,List.mem_cons]; exact Or.inr (Or.inl rfl))
  have e1 : a.squeezed = b.squeezed := by rw [e0] at a1; exact a1.symm.trans b1
  have a2 := left_added _ (by simp only [Row4.reads,List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))
  have b2 := right_added _ (by simp only [Row4.reads,List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))
  have e2 : a.advanced = b.advanced := by rw [e0] at a2; exact a2.symm.trans b2
  cases a; cases b
  simp_all only [Row4.mk.injEq,and_self]

/-- ADDED named premises: oracle faithfulness and equality of block inputs. -/
theorem opening_block_unique62 (H : Hash) (a b : Block5)
    (left_added : ∀ e ∈ a.reads, H e.1 = e.2)
    (right_added : ∀ e ∈ b.reads, H e.1 = e.2)
    (before_added : a.before = b.before) (row_added : a.row = b.row)
    (payload_added : a.payload = b.payload) : a = b := by
  have a0 := left_added _ (by simp only [Block5.reads,List.mem_cons]; exact Or.inl rfl)
  have b0 := right_added _ (by simp only [Block5.reads,List.mem_cons]; exact Or.inl rfl)
  have e0 : a.absorbed = b.absorbed := by
    rw [before_added,row_added,payload_added] at a0
    exact a0.symm.trans b0
  have a1 := left_added _ (by simp only [Block5.reads,List.mem_cons]; exact Or.inr (Or.inl rfl))
  have b1 := right_added _ (by simp only [Block5.reads,List.mem_cons]; exact Or.inr (Or.inl rfl))
  have e1 : a.squeezed = b.squeezed := by rw [e0] at a1; exact a1.symm.trans b1
  have a2 := left_added _ (by simp only [Block5.reads,List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))
  have b2 := right_added _ (by simp only [Block5.reads,List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))
  have e2 : a.advanced = b.advanced := by rw [e0] at a2; exact a2.symm.trans b2
  cases a; cases b
  simp_all only [Block5.mk.injEq,and_self]

/-- ADDED named premises: oracle faithfulness and equality of the pair input. -/
theorem scanner_pair_unique62 (H : Hash) (a b : Pair5)
    (left_added : ∀ e ∈ a.reads, H e.1 = e.2)
    (right_added : ∀ e ∈ b.reads, H e.1 = e.2)
    (before_added : a.before = b.before) : a = b := by
  have a0 := left_added _ (by simp only [Pair5.reads,List.mem_cons]; exact Or.inl rfl)
  have b0 := right_added _ (by simp only [Pair5.reads,List.mem_cons]; exact Or.inl rfl)
  have e0 : a.squeezed = b.squeezed := by rw [before_added] at a0; exact a0.symm.trans b0
  have a1 := left_added _ (by simp only [Pair5.reads,List.mem_cons]; exact Or.inr (Or.inl rfl))
  have b1 := right_added _ (by simp only [Pair5.reads,List.mem_cons]; exact Or.inr (Or.inl rfl))
  have e1 : a.advanced = b.advanced := by rw [before_added] at a1; exact a1.symm.trans b1
  cases a; cases b
  simp_all only [Pair5.mk.injEq,and_self]

#print axioms semantic_row_unique62
#print axioms opening_block_unique62
#print axioms scanner_pair_unique62
end PTOP.AspisPrivacyCertificate62
