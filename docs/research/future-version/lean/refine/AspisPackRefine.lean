import AspisPackKernelRefine

set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Source-only factorization of the prefix padding code. -/
def packPrefix (values : Slice aspis_core.field.QM31) :
    Result (Array aspis_core.field.QM31 4#usize) := do
  let i := Slice.len values
  massert (i <= 4#usize)
  let padded := Array.repeat 4#usize aspis_core.field.QM31.ZERO
  let i1 := Slice.len values
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.QM31))
      padded { «end» := i1 }
  let s1 ← core.slice.Slice.copy_from_slice aspis_core.field.QM31.Insts.CoreMarkerCopy s values
  Result.ok (index_mut_back s1)

theorem pack_source_factor (values : Slice aspis_core.field.QM31) :
    aspis_core.field.qm31_pack_base4 values = (do
      let padded ← packPrefix values
      let v0 ← Array.index_usize padded 0#usize
      let v1 ← Array.index_usize padded 1#usize
      let v2 ← Array.index_usize padded 2#usize
      let v3 ← Array.index_usize padded 3#usize
      pack4Kernel v0 v1 v2 v3) := by
  let k (padded : Array aspis_core.field.QM31 4#usize) : Result aspis_core.field.QM31 := do
    let v0 ← Array.index_usize padded 0#usize
    let v1 ← Array.index_usize padded 1#usize
    let v2 ← Array.index_usize padded 2#usize
    let v3 ← Array.index_usize padded 3#usize
    pack4Kernel v0 v1 v2 v3
  change (do
    massert (Slice.len values <= 4#usize)
    let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.QM31))
      (Array.repeat 4#usize aspis_core.field.QM31.ZERO) { «end» := Slice.len values }
    let s1 ← core.slice.Slice.copy_from_slice aspis_core.field.QM31.Insts.CoreMarkerCopy s values
    k (back s1)) = (do let padded ← packPrefix values; k padded)
  simp only [packPrefix, Std.bind_assoc]
  congr 1
  funext u
  congr 1
  funext pair
  rcases pair with ⟨s,back⟩
  change Std.bind (core.slice.Slice.copy_from_slice aspis_core.field.QM31.Insts.CoreMarkerCopy s values)
    (fun s1 => k (back s1)) = Std.bind
      (Std.bind (core.slice.Slice.copy_from_slice aspis_core.field.QM31.Insts.CoreMarkerCopy s values)
        (fun s1 => Result.ok (back s1))) k
  rw [Std.bind_assoc]
  simp only [bind_ok]

/-- All accepted slice lengths; the padding agrees with the Rust prefix copy. -/
theorem pack_prefix_exact (values : Slice aspis_core.field.QM31)
    (h : values.val.length ≤ 4) :
    packPrefix values = Result.ok (Array.make 4#usize
      (values.val ++ List.replicate (4 - values.val.length) aspis_core.field.QM31.ZERO) (by simp; omega)) := by
  simp [packPrefix, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, Array.from_slice, Array.to_slice,
    Array.repeat, Slice.len, Slice.length, h]
  apply (Array.eq_iff _ _).mpr
  simp [Array.make, List.setSlice!, Nat.min_eq_left h, List.drop_replicate]
  change List.drop values.val.length (List.replicate 4 aspis_core.field.QM31.ZERO) = _
  exact List.drop_replicate


/-- The pinned model tower operations in basis 1,i,u,iu. Missing entries are zero. -/
def qm31PackModel (l : List aspis_core.field.QM31) : QM31Exact :=
  let v0 := l[0]?.getD aspis_core.field.QM31.ZERO
  let v1 := l[1]?.getD aspis_core.field.QM31.ZERO
  let v2 := l[2]?.getD aspis_core.field.QM31.ZERO
  let v3 := l[3]?.getD aspis_core.field.QM31.ZERO
  absQM31 v0 + (⟨AspisWideTower.cm31I, 0⟩ : QM31Exact) * absQM31 v1 +
    AspisWideTower.wideU * absQM31 v2 +
    ((⟨AspisWideTower.cm31I, 0⟩ : QM31Exact) * AspisWideTower.wideU) * absQM31 v3

/-- Refinement on every accepted slice, with caller canonicality explicit. -/
theorem qm31_pack_base4_refines (values : Slice aspis_core.field.QM31)
    (h : values.val.length ≤ 4) (hc : ∀ x ∈ values.val, CanonQM31 x) :
    ∃ z, aspis_core.field.qm31_pack_base4 values = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = qm31PackModel values.val := by
  generalize hl : values.val = l at h hc ⊢
  cases l with
  | nil =>
    have hp' : packPrefix values = Result.ok (Array.make 4#usize [aspis_core.field.QM31.ZERO, aspis_core.field.QM31.ZERO, aspis_core.field.QM31.ZERO, aspis_core.field.QM31.ZERO]) := by simpa [hl] using pack_prefix_exact values (by simpa [hl] using h)
    obtain ⟨z,hz,cz,ez⟩ := pack4Kernel_refines aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO qm31_zero_canon qm31_zero_canon qm31_zero_canon qm31_zero_canon
    refine ⟨z, ?_, cz, ?_⟩
    · rw [pack_source_factor, hp']
      simpa [Array.index_usize] using hz
    · simpa [qm31PackModel] using ez
  | cons a0 l =>
    cases l with
    | nil =>
      have hp' : packPrefix values = Result.ok (Array.make 4#usize [a0, aspis_core.field.QM31.ZERO, aspis_core.field.QM31.ZERO, aspis_core.field.QM31.ZERO]) := by simpa [hl] using pack_prefix_exact values (by simpa [hl] using h)
      obtain ⟨z,hz,cz,ez⟩ := pack4Kernel_refines a0 aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO (hc a0 (by simp)) qm31_zero_canon qm31_zero_canon qm31_zero_canon
      refine ⟨z, ?_, cz, ?_⟩
      · rw [pack_source_factor, hp']
        simpa [Array.index_usize] using hz
      · simpa [qm31PackModel] using ez
    | cons a1 l =>
      cases l with
      | nil =>
        have hp' : packPrefix values = Result.ok (Array.make 4#usize [a0, a1, aspis_core.field.QM31.ZERO, aspis_core.field.QM31.ZERO]) := by simpa [hl] using pack_prefix_exact values (by simpa [hl] using h)
        obtain ⟨z,hz,cz,ez⟩ := pack4Kernel_refines a0 a1 aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO (hc a0 (by simp)) (hc a1 (by simp)) qm31_zero_canon qm31_zero_canon
        refine ⟨z, ?_, cz, ?_⟩
        · rw [pack_source_factor, hp']
          simpa [Array.index_usize] using hz
        · simpa [qm31PackModel] using ez
      | cons a2 l =>
        cases l with
        | nil =>
          have hp' : packPrefix values = Result.ok (Array.make 4#usize [a0, a1, a2, aspis_core.field.QM31.ZERO]) := by simpa [hl] using pack_prefix_exact values (by simpa [hl] using h)
          obtain ⟨z,hz,cz,ez⟩ := pack4Kernel_refines a0 a1 a2 aspis_core.field.QM31.ZERO (hc a0 (by simp)) (hc a1 (by simp)) (hc a2 (by simp)) qm31_zero_canon
          refine ⟨z, ?_, cz, ?_⟩
          · rw [pack_source_factor, hp']
            simpa [Array.index_usize] using hz
          · simpa [qm31PackModel] using ez
        | cons a3 l =>
          cases l with
          | nil =>
            have hp' : packPrefix values = Result.ok (Array.make 4#usize [a0, a1, a2, a3]) := by simpa [hl] using pack_prefix_exact values (by simpa [hl] using h)
            obtain ⟨z,hz,cz,ez⟩ := pack4Kernel_refines a0 a1 a2 a3 (hc a0 (by simp)) (hc a1 (by simp)) (hc a2 (by simp)) (hc a3 (by simp))
            refine ⟨z, ?_, cz, ?_⟩
            · rw [pack_source_factor, hp']
              simpa [Array.index_usize] using hz
            · simpa [qm31PackModel] using ez
          | cons a4 l => simp at h; omega

/-- The rest of the emitted slice domain aborts at the explicit length assertion. -/
theorem qm31_pack_base4_too_long (values : Slice aspis_core.field.QM31)
    (h : 4 < values.val.length) :
    aspis_core.field.qm31_pack_base4 values = Result.fail .assertionFailure := by
  rw [pack_source_factor]
  simp [packPrefix, Slice.len, Slice.length, massert, Nat.not_le.mpr h]

#print axioms pack_source_factor
#print axioms pack_prefix_exact
#print axioms qm31_pack_base4_refines
#print axioms qm31_pack_base4_too_long
end AspisRefine
