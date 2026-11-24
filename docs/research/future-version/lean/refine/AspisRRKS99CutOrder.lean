import AspisRRKS98Decoder

/-! First-occurrence ordering for commitment and decoder cuts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS99
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

theorem cut_nested_of_first_index (tr : List (Bytes × State)) (early late : Bytes)
    (order : firstIdx early tr ≤ firstIdx late tr) :
    ∀ e ∈ BinRawByteCutRecovery.cut tr early, e ∈ BinRawByteCutRecovery.cut tr late := by
  intro e he
  unfold BinRawByteCutRecovery.cut at he ⊢
  have h : e ∈ (tr.take (firstIdx late tr)).take (firstIdx early tr) := by
    simpa [List.take_take, Nat.min_eq_left order] using he
  exact List.mem_of_mem_take h

theorem cut_nested_of_read (tr : List (Bytes × State)) (early late : Bytes)
    (read : Read (BinRawByteCutRecovery.cut tr late) early) :
    ∀ e ∈ BinRawByteCutRecovery.cut tr early, e ∈ BinRawByteCutRecovery.cut tr late := by
  apply cut_nested_of_first_index
  exact Nat.le_of_lt ((BinRawByteCutRecovery.read_cut_iff tr late early).mp read).2

/-- A later occurrence does not order first-occurrence cuts when an address was read earlier. -/
theorem repeated_later_frame (early late : Bytes) (v : State) (distinct : late ≠ early) :
    (early, v) ∈ [(late,v), (early,v), (late,v)] ∧
    (late,v) ∈ BinRawByteCutRecovery.cut [(late,v), (early,v), (late,v)] early ∧
    (late,v) ∉ BinRawByteCutRecovery.cut [(late,v), (early,v), (late,v)] late := by
  simp [BinRawByteCutRecovery.cut, firstIdx, distinct]

#print axioms cut_nested_of_first_index
#print axioms cut_nested_of_read
#print axioms repeated_later_frame
end AspisRR.RoundKS99
end
