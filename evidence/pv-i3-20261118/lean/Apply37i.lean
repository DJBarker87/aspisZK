import Derive37h
import CompilerRowFrameApply24
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Every column of the trace has 1024 canonical entries. -/
def Inv37 (t : aspis_statement.state_only_trace.StateOnlyTraceFoundation) : Prop :=
  ∀ i : Nat, i < 16 → (t.c1[i]!).val.length = 1024 ∧ ∀ x ∈ (t.c1[i]!).val, CanonM31 x

theorem add_cell_mask_inv37 (trace t' : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (cell : aspis_statement.trace_v4.TraceCell) (mask : aspis_core.field.M31) (hmask : CanonM31 mask)
    (hinv : Inv37 trace)
    (h : add_cell_mask trace cell mask = ok t') : Inv37 t' := by
  unfold add_cell_mask at h
  simp only [lift, bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index] at h
  obtain ⟨v, hv, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m, hm, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨m1, hm1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨v1, back⟩, hb, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨x, back1⟩, hb1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨hv1, hback, hbound⟩ := I2.array_index_mut24 _ _ _ _ hb
  obtain ⟨hback1, hbound1⟩ := I2.vec_index_mut24 _ _ _ _ hb1
  have hv' := I2.index_read _ _ _ hv
  have hmr := I2.vec_index_read _ _ _ (by simpa using hm)
  cases Result.ok_injective h
  subst hback
  subst hback1
  have hcol := core.convert.num.FromUsizeU8.from_val_eq cell.column
  have hhi : (core.convert.num.FromUsizeU8.from cell.column).val < 16 := by
    have : trace.c1.val.length = 16 := trace.c1.property
    omega
  have hvc := hinv _ hhi
  have hvvec : v = trace.c1[(core.convert.num.FromUsizeU8.from cell.column).val]! := hv'
  have hvc' : v.val.length = 1024 ∧ ∀ x ∈ v.val, CanonM31 x := by rw [hvvec]; exact hvc
  have hmmem : m ∈ v.val := by
    rw [hmr.2, getElem!_pos v.val _ hmr.1]; exact List.getElem_mem _
  have hmcan : CanonM31 m1 := by
    obtain ⟨z, hz, hzc, _⟩ := m31_add_refines m mask (hvc'.2 m hmmem) hmask
    have : m1 = z := Result.ok_injective (hm1.symm.trans hz)
    rw [this]; exact hzc
  have hvv : v1 = v := hv1.trans hv'.symm
  subst hvv
  intro i hi
  by_cases hic : (core.convert.num.FromUsizeU8.from cell.column).val = i
  · dsimp only
    rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hic, by rw [← hic]; exact hbound⟩]
    rw [alloc.vec.Vec.set_val_eq]
    refine ⟨by rw [List.length_set]; exact hvc'.1, ?_⟩
    intro y hy
    rcases List.mem_or_eq_of_mem_set hy with hy | hy
    · exact hvc'.2 y hy
    · rw [hy]; exact hmcan
  · dsimp only
    rw [Array.getElem!_Nat_set_ne _ _ _ _ hic]
    exact hinv i hi

end I3
