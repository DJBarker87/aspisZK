import AspisBlitzRustNV4Defs
import AspisBlitzRustNV3Codec5After

/-! Part 1 (JOB nv4b): `r1_pool_adapter.scan_proof_buffer` on abstract
`d : HonestSpend.Data`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Semantic
open AspisR1 OraclePortCompactDraft OraclePortStoredExperimentC4
open AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_statement.pool_v1.pair_terminal
attribute [local instance] Classical.propDecidable

private theorem spec_res_scan {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

private theorem byte_slice_eq_scan (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b (by
    intro x y; simp)
  obtain ⟨out, he, hp⟩ := spec_res_scan hs
  rw [he]
  cases out <;> simp_all

private theorem byte_slice_ne_self_scan (a : Slice U8) :
    core.cmp.impls.PartialEqShared.ne
      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a a = .ok false := by
  change (do let eq ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a a
             Result.ok (!eq)) = .ok false
  rw [byte_slice_eq_scan a a]
  simp [bind_tc_eq]

theorem nv_wire_tag (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    (nvStored d n0 n1 n2).wire[8]? = some 2 := by
  have h := (HonestStoredAlignment.physical
    (HonestAcceptedWitnessData.roots d 0) (HonestAcceptedWitnessData.roots d 2)
    (HonestStoredRoots.setRoot (HonestSemanticTerminal.payloads d 0)
      (HonestAcceptedWitnessData.roots d 1))
    (HonestStoredRoots.setFoldedRoot
      (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
      (HonestAcceptedWitnessData.roots d 2)).row25
    (HonestStoredRoots.setFoldedRoot
      (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
      (HonestAcceptedWitnessData.roots d 2)).row26
    (HonestStoredRoots.setFoldedRoot
      (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
      (HonestAcceptedWitnessData.roots d 2)).row27
    (HonestStoredOpening.inactive
      (HonestStoredRoots.setFoldedRoot
        (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
        (HonestAcceptedWitnessData.roots d 2)))
    (HonestStoredOpening.polynomials
      (HonestStoredRoots.setFoldedRoot
        (HonestRestoredFoldChecks.openingData d HonestRestoredFunctionals.zeroCS 0)
        (HonestAcceptedWitnessData.roots d 2)))
    (HonestAcceptedWitnessData.c1 d) (HonestAcceptedWitnessData.c2 d)
    (HonestAcceptedWitnessData.folded d) HonestAcceptedWitnessData.salts
    n0 n1 n2 (HonestFinalPairs.pairs d)).2
  exact h

theorem nv_scan_proof_buffer
    (d : HonestSpend.Data)
    (afterstateArr : Array U8 688#usize)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (hDecA : decode_pool_v1_pair_verified_afterstate_v1 (Array.to_slice afterstateArr) =
      .ok (.Ok (nvAfterstate d)))
    (hEncA : encode_pool_v1_pair_verified_afterstate_v1 (nvAfterstate d) =
      .ok (.Ok afterstateArr)) :
    r1_pool_adapter.scan_proof_buffer
      (alloc.vec.Vec.deref (nvAcc0VecOf d afterstateArr n0 n1 n2)) =
      .ok (.Ok { candidate_afterstate := nvAfterstate d, proof_length := 55815#usize }) := by
  have hlen_val : (alloc.vec.Vec.deref (nvAcc0VecOf d afterstateArr n0 n1 n2)).val.length = 56503 := by
    rw [vec_deref_val_nv, nvAcc0VecOf, alloc.vec.Vec.from_val, List.length_append,
      afterstateArr.property, nv_proofSlice_len]
    scalar_tac
  have hlen : Slice.len (alloc.vec.Vec.deref (nvAcc0VecOf d afterstateArr n0 n1 n2)) = 56503#usize := by
    apply UScalar.val_eq_imp
    simp only [Slice.len, hlen_val]
    scalar_tac
  have hadd : Usize.checked_add 688#usize 55815#usize = some 56503#usize :=
    AspisRefine.Messages.checked_add_small 688#usize 55815#usize (by scalar_tac)
  have hw0 : Usize.wrapping_add 0#usize 688#usize = 688#usize :=
    Parser.usize_wrapping_add_eq 0#usize 688#usize 688#usize (by decide)
  have hw8 : Usize.wrapping_add 688#usize 8#usize = 696#usize :=
    Parser.usize_wrapping_add_eq 688#usize 8#usize 696#usize (by decide)
  have hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (alloc.vec.Vec.deref (nvAcc0VecOf d afterstateArr n0 n1 n2))
      { start := 0#usize, «end» := 688#usize } =
      .ok (Array.to_slice afterstateArr) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Slice.length, hlen_val]
    split_ifs with hcond
    · congr 1
      apply (Slice.eq_iff _ _).mpr
      simp only [Slice.from_val, Array.to_slice, vec_deref_val_nv, nvAcc0VecOf,
        alloc.vec.Vec.from_val, List.slice]
      have h0 : (0#usize).val = 0 := rfl
      have h688 : (688#usize).val = 688 := by scalar_tac
      rw [h0, h688, Nat.sub_zero, List.drop_zero]
      exact List.take_left' (by rw [afterstateArr.property]; scalar_tac)
    · exfalso; apply hcond; scalar_tac
  have htag696 : Slice.index_usize (alloc.vec.Vec.deref (nvAcc0VecOf d afterstateArr n0 n1 n2))
      696#usize = .ok 2#u8 := by
    apply slice_index_usize_nv
    rw [vec_deref_val_nv, nvAcc0VecOf, alloc.vec.Vec.from_val]
    have h696 : (696#usize).val = 696 := by scalar_tac
    have ha : afterstateArr.val.length = 688 := by rw [afterstateArr.property]; scalar_tac
    rw [h696, List.getElem?_append_right (by omega), ha]
    have hsub8 : 696 - 688 = 8 := by decide
    rw [hsub8]
    simp only [nvProofSlice, Slice.from_val, List.getElem?_map, nv_wire_tag d n0 n1 n2]
    rfl
  have hasref : Array.Insts.CoreConvertAsRefSlice.as_ref afterstateArr =
      .ok (Array.to_slice afterstateArr) := rfl
  unfold r1_pool_adapter.scan_proof_buffer
  rw [Parser.packed_proof_bytes, nv_afterstate_bytes_eq]
  simp! only [hadd, hlen, hw0, hw8, hsub, hDecA, hEncA,
    hasref, byte_slice_ne_self_scan, htag696,
    aspis_r1_cost_probe.transport.Variant.tag,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    lift, bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, bne_self_eq_false,
    Bool.false_eq_true, not_true_eq_false, ite_false, ite_true, eq_self_iff_true, ↓reduceIte]

theorem nv_scan_proof_buffer_wire
    (d : HonestSpend.Data)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256) :
    r1_pool_adapter.scan_proof_buffer
      (alloc.vec.Vec.deref (nvAcc0VecOf d (nvAfterstateWire (nvAfterstate d)) n0 n1 n2)) =
      .ok (.Ok { candidate_afterstate := nvAfterstate d, proof_length := 55815#usize }) :=
  nv_scan_proof_buffer d (nvAfterstateWire (nvAfterstate d)) n0 n1 n2
    (nv_decode_afterstate d) (nv_encode_afterstate d)

#check @nv_scan_proof_buffer
#check @nv_scan_proof_buffer_wire
#print axioms nv_scan_proof_buffer
#print axioms nv_scan_proof_buffer_wire
end AspisBlitzRustNV
end
