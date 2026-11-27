import CompilerRowCopyOpen26
import I3QM31Equality
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem slice_index_read26 {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (x : α)
    (h : Slice.index_usize s i = ok x) : x = s.val[i.val]! := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y he
    have hi : s.val[i.val]? = some y := by
      simpa only [Slice.getElem?_Usize_eq] using he
    have hy : s.val[i.val]! = y := List.getElem!_of_getElem? hi
    have heq := Result.ok_injective h
    rw [← heq, hy]

theorem trace_rows26 (platform : I1.PlatformWord64) :
    ∃ z, aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok z ∧ z.val = 1024 := by
  unfold aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  have hs : (1#usize <<< 10#i32 : Result Usize) = UScalar.shiftLeft_IScalar (1#usize) (10#i32) := rfl
  refine ⟨I2.usizen9 1024, ?_, I2.usizen9_val 1024 (by omega)⟩
  rw [hs]
  simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, UScalarTy.Usize_numBits_eq, platform, I1.PlatformWord64]
  apply UScalar.eq_of_val_eq
  rw [I2.usizen9_val 1024 (by omega)]
  have hp : System.Platform.numBits = 64 := platform
  simp [UScalar.val, BitVec.toNat_shiftLeft, hp]

theorem qm31_is_zero_true26 (v : aspis_core.field.QM31)
    (h : aspis_prover.state_only_hiding.qm31_is_zero v = ok true) : v = aspis_core.field.QM31.ZERO := by
  unfold aspis_prover.state_only_hiding.qm31_is_zero at h
  revert h
  obtain ⟨⟨⟨a1⟩,⟨a2⟩⟩,⟨⟨a3⟩,⟨a4⟩⟩⟩ := v
  simp [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,aspis_core.field.QM31.ZERO,
    aspis_core.field.CM31.ZERO,aspis_core.field.M31.ZERO,lift,bind_tc_eq,bind_ok]
  intro h
  by_cases e1 : a1#uscalar = 0#u32 <;> by_cases e2 : a2#uscalar = 0#u32 <;>
    by_cases e3 : a3#uscalar = 0#u32 <;> by_cases e4 : a4#uscalar = 0#u32 <;> simp_all

#print axioms slice_index_read26
#print axioms trace_rows26
end I3
