import R2LS57Interface
import ColumnShape36o
import CompilerRowFromFn23
import CompilerRowCopyHelper26
import ColumnShape36a
import Pin3FoldBase

/-!
# Stage 5 Column Equivalence (`R2LS57Columns`)

Reuses the published `I3.*` column theorems directly (without re-proving them):
- `I3.c1_from_fn_lanes23` (`CompilerRowFromFn23`): lanes `0..15` of `c1` equal `noised_c1.c1[0..15]`.
- `I3.vec_clone_m31_23` (`CompilerRowFromFn23`): `Vec::clone` preserves M31 column values.
- `I3.semantic_columns_lane23` (`CompilerRowSemanticColumns23`): lanes `0..25` of `columns` are
  `(c1[i]!).val.map I3.nativeLiftM31`.
- `I3.semantic_columns_h1_26` (`CompilerRowCopyHelper26`): lane `26` of `columns` is `h1.val`.
- `I3.semantic_columns_gd36` (`ColumnShape36a`): lanes `27, 28` of `columns` are `g.val`, `d.val`.
- `I3.columns_agree_poseidon25` (`CompilerRowPoseidonColumnsAgree25`): used Poseidon cells agree
  with the compiled bank.
- `I3.nativeLiftM31_canonical` (`I3LiftM31`): lifting a canonical M31 gives a canonical QM31.
- `I3.noncanonical_inputs_of_canon36` (`ColumnShape36o`):
  `host_semantic.noncanonical_inputs c1 d g = ok false` on canonical inputs.

Establishes from `Stage5EntryRelation`:
1. `c1_from_fn_mask_only`: lanes `16..25` of `c1` equal `mask_only[0..9]`.
2. `stage5_noncanonical_inputs_false`: `host_semantic.noncanonical_inputs c1 d_arr g_arr = ok false`.
3. `stage5_columns_all_29_eq`: exact lane-by-lane equality of all 29 columns of
   `host_semantic.semantic_columns c1 h1 g_arr d_arr`, plus `Pin3Fold.ColumnShape columns`,
   full canonicality (`∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x`), and
   `I3.ColumnsAgreePoseidon25 columns compiled`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open PVSim PVSim.Prelude PVSim.Semantic
open PTOP.R2L

private theorem pvCanonQM31_to_pin3 {x : aspis_core.field.QM31} (hx : PVQM31.CanonQM31 x) :
    Pin3Fold.CanonQM31 x :=
  ⟨⟨hx.1.1, hx.1.2⟩, ⟨hx.2.1, hx.2.2⟩⟩

/-- Companion to `I3.c1_from_fn_lanes23`: lanes `16..25` of the merged `c1` array returned by
`core.array.from_fn 26#usize (build_with_material.closure ...)` equal `mask_only[0..9]`. -/
theorem c1_from_fn_mask_only {H T1 : Type} (dg : aspis_core.digest.Digest32 H)
    (ci : host_semantic.Commitments T1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci)
      (noised, mask_only) = ok c1) :
    ∀ j, j < 10 → (c1[16 + j]!).val = (mask_only[j]!).val := by
  have key := I2.from_fn_indexed 26#usize
    (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci)
    (fun idx v => 16 ≤ idx → idx < 26 → v.val = (mask_only[idx - 16]!).val)
    (fun c => c = (noised, mask_only)) (noised, mask_only) c1 rfl ?_ h
  · intro j hj
    have hk := key (16 + j) (by change 16 + j < 26; omega) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using hk
  · intro c i x c' hc hi hcall
    subst hc
    simp only [host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31,
      host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut] at hcall
    split at hcall
    · rename_i hlt
      obtain ⟨v, _, hcall⟩ := I1.bind_returns _ _ _ hcall
      obtain ⟨v1, _, hcall⟩ := I1.bind_returns _ _ _ hcall
      cases Result.ok_injective hcall
      refine ⟨fun hge _ => False.elim ?_, rfl⟩
      have hlt' : i.val < 16 := hlt
      omega
    · rename_i hlt
      obtain ⟨i2, hi2, hcall⟩ := I1.bind_returns _ _ _ hcall
      obtain ⟨v, hv, hcall⟩ := I1.bind_returns _ _ _ hcall
      obtain ⟨v1, hv1, hcall⟩ := I1.bind_returns _ _ _ hcall
      cases Result.ok_injective hcall
      refine ⟨?_, rfl⟩
      intro hge hlt26
      have hi2_val : i2.val = i.val - 16 := by
        have hsub : i2 = i.wrapping_sub 16#usize := (Result.ok_injective hi2).symm
        subst hsub
        rw [Usize.wrapping_sub_val_eq]
        have h16 : (16#usize).val = 16 := rfl
        have hsz : 26 < UScalar.size .Usize := by
          rcases System.Platform.numBits_eq with hbits | hbits
          · simp [UScalar.size, Usize.size, Usize.numBits, UScalarTy.numBits, hbits]
          · simp [UScalar.size, Usize.size, Usize.numBits, UScalarTy.numBits, hbits]
        rw [h16]
        have heq : i.val + (UScalar.size .Usize - 16) = UScalar.size .Usize + (i.val - 16) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [I3.vec_clone_m31_23 v x hv1, I2.index_read _ _ _ hv, hi2_val]

/-- From `Stage5EntryRelation`, all 26 columns of the merged `c1` array have length 1024 and
canonical M31 entries. Reuses `I3.c1_from_fn_lanes23`. -/
theorem c1_merged_shape_and_canon
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest))
      (noised_c1, mask_only) = ok c1) :
    (∀ k, k < 26 → (c1[k]!).val.length = 1024) ∧
    (∀ k, k < 26 → ∀ r, r < 1024 → PVQM31.CanonM31 (c1[k]!).val[r]!) := by
  have h015 := I3.c1_from_fn_lanes23 oracleDigest
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest)
    noised_c1 mask_only c1 hfrom
  have h1625 := c1_from_fn_mask_only oracleDigest
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest)
    noised_c1 mask_only c1 hfrom
  constructor
  · intro k hk
    by_cases hlt : k < 16
    · rw [h015 k hlt]; exact hEntry.noised_c1_len k hlt
    · have hj : k - 16 < 10 := by omega
      have hk_eq : 16 + (k - 16) = k := by omega
      have hm := h1625 (k - 16) hj
      rw [hk_eq] at hm
      rw [hm]; exact hEntry.mask_only_len (k - 16) hj
  · intro k hk r hr
    by_cases hlt : k < 16
    · rw [h015 k hlt]; exact hEntry.noised_c1_canon k hlt r hr
    · have hj : k - 16 < 10 := by omega
      have hk_eq : 16 + (k - 16) = k := by omega
      have hm := h1625 (k - 16) hj
      rw [hk_eq] at hm
      rw [hm]; exact hEntry.mask_only_canon (k - 16) hj r hr

/-- `host_semantic.noncanonical_inputs c1 d_arr g_arr = ok false` from `Stage5EntryRelation`.
Reuses `I3.noncanonical_inputs_of_canon36` (`ColumnShape36o`). -/
theorem stage5_noncanonical_inputs_false (platform : I1.PlatformWord64)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest))
      (noised_c1, mask_only) = ok c1) :
    host_semantic.noncanonical_inputs c1 d_arr g_arr = ok false := by
  obtain ⟨hc1_len, hc1_canon⟩ := c1_merged_shape_and_canon hEntry c1 hfrom
  apply I3.noncanonical_inputs_of_canon36 platform c1 d_arr g_arr
  · intro i hi
    refine ⟨hc1_len i hi, fun y hy => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hy
    have hr1024 : r < 1024 := by rw [← hc1_len i hi]; exact hr
    rw [← getElem!_pos (c1[i]!).val r hr]
    exact hc1_canon i hi r hr1024
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
    have hr1024 : r < 1024 := by simpa [d_arr.property] using hr
    rw [← getElem!_pos d_arr.val r hr]
    exact hEntry.d_canon r hr1024
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
    have hr1024 : r < 1024 := by simpa [g_arr.property] using hr
    rw [← getElem!_pos g_arr.val r hr]
    exact hEntry.g_canon r hr1024

/-- Complete 29-column value equivalence for `host_semantic.semantic_columns c1 h1 g_arr d_arr`:
reuses `I3.c1_from_fn_lanes23`, `I3.semantic_columns_lane23`, `I3.semantic_columns_h1_26`,
`I3.semantic_columns_gd36`, `I3.nativeLiftM31_canonical`, and `I3.columns_agree_poseidon25`. -/
theorem stage5_columns_all_29_eq (platform : I1.PlatformWord64)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    (hst : I2.CompilationStorage compiled)
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 : Array aspis_core.field.QM31 1024#usize)
    (hh1_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest))
      (noised_c1, mask_only) = ok c1)
    (hsem : host_semantic.semantic_columns c1 h1 g_arr d_arr = ok columns) :
    (∀ i, i < 16 → (columns[i]!).val = (noised_c1.c1[i]!).val.map I3.nativeLiftM31) ∧
    (∀ j, j < 10 → (columns[16 + j]!).val = (mask_only[j]!).val.map I3.nativeLiftM31) ∧
    (columns[26]!).val = h1.val ∧
    (columns[27]!).val = g_arr.val ∧
    (columns[28]!).val = d_arr.val ∧
    Pin3Fold.ColumnShape columns ∧
    (∀ l, l < 29 → ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x) ∧
    I3.ColumnsAgreePoseidon25 columns compiled := by
  obtain ⟨hc1_len, hc1_canon⟩ := c1_merged_shape_and_canon hEntry c1 hfrom
  have hle : ∀ i, i < 26 → (c1[i]!).val.length ≤ 1024 := fun i hi => by rw [hc1_len i hi]
  have h015 := I3.c1_from_fn_lanes23 oracleDigest
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest)
    noised_c1 mask_only c1 hfrom
  have h1625 := c1_from_fn_mask_only oracleDigest
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest)
    noised_c1 mask_only c1 hfrom
  have hlane := I3.semantic_columns_lane23 c1 h1 g_arr d_arr columns hle hsem
  have hh1 := I3.semantic_columns_h1_26 c1 h1 g_arr d_arr columns hsem
  have hgd := I3.semantic_columns_gd36 c1 h1 g_arr d_arr columns hsem
  have hpos := I3.columns_agree_poseidon25 platform compiled hst oracleDigest
    (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest)
    noised_c1 mask_only c1 h1 g_arr d_arr columns hfrom hle hsem hEntry.noised_c1_poseidon
  refine ⟨?_, ?_, hh1, hgd.1, hgd.2, ?_, ?_, hpos⟩
  · intro i hi; rw [hlane i (by omega), h015 i hi]
  · intro j hj; rw [hlane (16 + j) (by omega), h1625 j hj]
  · intro l hl
    rw [← Array.getElem!_Nat_eq]
    by_cases h26 : l < 26
    · rw [hlane l h26, List.length_map, hc1_len l h26]
    · by_cases h26eq : l = 26
      · subst h26eq; rw [hh1]; exact h1.property
      · by_cases h27eq : l = 27
        · subst h27eq; rw [hgd.1]; exact g_arr.property
        · have h28eq : l = 28 := by omega
          subst h28eq; rw [hgd.2]; exact d_arr.property
  · intro l hl x hx
    rw [← Array.getElem!_Nat_eq] at hx
    by_cases h26 : l < 26
    · rw [hlane l h26, List.mem_map] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hm
      have hr1024 : r < 1024 := by rw [← hc1_len l h26]; exact hr
      have hget : (c1[l]!).val[r] = (c1[l]!).val[r]! := by
        rw [getElem!_pos (c1[l]!).val r hr]
      rw [hget]
      exact pvCanonQM31_to_pin3 (I3.nativeLiftM31_canonical _ (hc1_canon l h26 r hr1024))
    · by_cases h26eq : l = 26
      · subst h26eq; rw [hh1] at hx
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
        have hr1024 : r < 1024 := by simpa [h1.property] using hr
        have hget : h1.val[r] = h1.val[r]! := by rw [getElem!_pos h1.val r hr]
        rw [hget]; exact pvCanonQM31_to_pin3 (hh1_canon r hr1024)
      · by_cases h27eq : l = 27
        · subst h27eq; rw [hgd.1] at hx
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
          have hr1024 : r < 1024 := by simpa [g_arr.property] using hr
          have hget : g_arr.val[r] = g_arr.val[r]! := by rw [getElem!_pos g_arr.val r hr]
          rw [hget]; exact pvCanonQM31_to_pin3 (hEntry.g_canon r hr1024)
        · have h28eq : l = 28 := by omega
          subst h28eq; rw [hgd.2] at hx
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
          have hr1024 : r < 1024 := by simpa [d_arr.property] using hr
          have hget : d_arr.val[r] = d_arr.val[r]! := by rw [getElem!_pos d_arr.val r hr]
          rw [hget]; exact pvCanonQM31_to_pin3 (hEntry.d_canon r hr1024)

#print axioms c1_from_fn_mask_only
#print axioms c1_merged_shape_and_canon
#print axioms stage5_noncanonical_inputs_false
#print axioms stage5_columns_all_29_eq

end PTOP.R2L.S57
end
