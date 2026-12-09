import AspisTraceLinkRecords

/-! Emitted `pair_forest_trace.late_append` and `compile_forest_from_copies`
(both withdrawal and transfer branches), composing `CopyRecords.banks` and
`fee_conservation.write_partial_bits` into the closed-form cell specification
of `semantic_c1.c1` and `trace.{stable, late}`. -/
set_option autoImplicit false

namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result ProverAspis.aspis_statement.pool_v1.pair_forest_copy_builder
open ProverAspis.aspis_statement.pool_v1.pair_forest_trace
open ProverAspis.aspis_statement.pool_v1.payment_relation
open ProverAspis.aspis_statement.pool_v1.pair_tree_profile
open ProverAspis.aspis_statement.pool_v1.pair_trace
open ProverAspis.aspis_statement.pool_v1.pair_terminal
open ProverAspis.aspis_statement.pool_v1.incremental_merkle

private local instance : Inhabited ProverAspis.aspis_core.field.M31 := ⟨(0#u32 : U32)⟩

theorem m31_array_ne_refl (a : Array ProverAspis.aspis_core.field.M31 8#usize) :
    core.array.equality.PartialEqArray.ne ProverAspis.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = ok false := by
  unfold core.array.equality.PartialEqArray.ne core.array.equality.PartialEqArray.eq
  have hall : ∀ (l : List ProverAspis.aspis_core.field.M31),
      List.allM
        (fun x : ProverAspis.aspis_core.field.M31 × ProverAspis.aspis_core.field.M31 => ok (decide (x.1 = x.2)))
        (l.zip l) = ok true := by
    intro l
    induction l with
    | nil => rfl
    | cons x tl ih => simp [List.zip_cons_cons, List.allM, ih]
  simp [core.cmp.PartialEq.ne.default, ProverAspis.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, hall a.val]

theorem value_aux_row_start_ok :
    ProverAspis.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok 1008#usize := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1
  have hmax : 63 * 16 ≤ UScalar.max .Usize := by
    have h := System.Platform.numBits_eq
    rcases h with h | h <;> simp [UScalar.max, h]
  obtain ⟨v, hv, hval⟩ := result_of_spec _ _
    (UScalar.mul_spec (x := 63#usize) (y := 16#usize) (by simpa using hmax))
  have hveq : v = 1008#usize := UScalar.eq_of_val_eq (by simpa using hval)
  rw [hv, hveq]

theorem late_append_spec (cr : CopyRecords) (snapshot : PoolV1PairLiveSnapshotV1)
    (output_pair : Array ProverAspis.aspis_core.field.M31 8#usize)
    (hseq : snapshot.sequence = snapshot.next_pair_index)
    (empty : Array (Array ProverAspis.aspis_core.field.M31 8#usize) 21#usize)
    (hempty : pair_empty_roots = ok empty)
    (tree : IncrementalMerkleTreeV1)
    (hfrom : IncrementalMerkleTreeV1.from_parts_with_empty_roots
      snapshot.next_pair_index snapshot.current_root snapshot.frontier empty =
      ok (core.result.Result.Ok tree))
    (next : IncrementalMerkleTreeV1) (appInfo : AppendOneV1)
    (happ : IncrementalMerkleTreeV1.append_one_with_empty_roots tree output_pair empty =
      ok (core.result.Result.Ok (next, appInfo)))
    (hroot : CopyRecords.append_root cr = ok next.root) :
    late_append cr snapshot output_pair =
      ok (core.result.Result.Ok {
        next_pair_index := next.next_leaf_index,
        next_root := next.root,
        next_frontier := next.frontier
      }) := by
  unfold late_append
  rw [if_neg (by simp [hseq])]
  rw [hempty]; simp only [bind_ok]
  rw [hfrom]; simp only [bind_ok]
  simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, happ, hroot, m31_array_ne_refl]

/-- Closed-form cell value (as a `Nat`) of the compiled semantic C1 trace (`merged`
after `fee_conservation.write_partial_bits` at base row 1008). -/
def compiledCellVal (pt : Parts) (c r : Nat) : Nat :=
  match feeBitOf 1008 r c with
  | some bit => (copyCellSpec pt 2 1014).val / 2 ^ bit % 2
  | none => (copyCellSpec pt c r).val

theorem compile_forest_from_copies_withdrawal_spec
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option PoolV1OutputNoteWitnessV1) (change : PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (lane_anchor : Array ProverAspis.aspis_core.field.M31 8#usize)
    (snapshot : PoolV1PairLiveSnapshotV1)
    (hrec_none : pub.recipient_commitment = none)
    (cr : CopyRecords) (hnew : CopyRecords.new input out_value recipient change snapshot pub.asset = ok cr)
    (pt : Parts) (hparts : parts cr.w cr.p = ok pt) (hpt : pt.blocks.val.length = 57)
    (sel : Array ProverAspis.aspis_core.field.M31 8#usize)
    (hsel : PoolV1PairLeafWitnessV1.selected_commitment input.pair.pair_leaf input.pair.selected_second = ok sel)
    (hinleaf : CopyRecords.input_leaf cr = ok sel)
    (leafd : Array ProverAspis.aspis_core.field.M31 8#usize)
    (hp1 : CopyRecords.path_digest cr 1#usize = ok leafd)
    (hleafd : PoolV1PairLeafWitnessV1.leaf_digest input.pair.pair_leaf = ok (core.result.Result.Ok leafd))
    (hp21 : CopyRecords.path_digest cr 21#usize = ok lane_anchor)
    (hnul : CopyRecords.nullifier cr = ok pub.nullifier)
    (hnul_fmt : ProverAspis.aspis_statement.pool_v1.format.pool_v1_nullifier input.pair.nullifier_key input.pair.salt = ok pub.nullifier)
    (hchg : CopyRecords.change cr = ok pub.change_commitment)
    (outLeaf : PoolV1PairLeafWitnessV1)
    (hsingle : PoolV1PairLeafWitnessV1.single_output pub.change_commitment = ok (core.result.Result.Ok outLeaf))
    (outPair : Array ProverAspis.aspis_core.field.M31 8#usize)
    (houtPair : CopyRecords.output_pair cr = ok outPair)
    (after : PoolV1PairVerifiedAfterstateV1)
    (hlate : late_append cr snapshot outPair = ok (core.result.Result.Ok after))
    (hcan : compile_forest_from_copies_loop0 input.super_root_siblings false 0#usize = ok false)
    (hp24 : CopyRecords.path_digest cr 24#usize = ok pub.anchor)
    (hval_rows : ∀ cb : CopyBanks,
      (∀ c < 16, (cb.stable.val[c]!).val.length = 1024 ∧ (cb.late.val[c]!).val.length = 1024 ∧
        (cb.merged.val[c]!).val.length = 1024 ∧
        ∀ r < 1024, (cb.stable.val[c]!).val[r]! = (if isLateRow r then 0#u32 else copyCellSpec pt c r) ∧
          (cb.late.val[c]!).val[r]! = (if isLateRow r then copyCellSpec pt c r else 0#u32) ∧
          (cb.merged.val[c]!).val[r]! = copyCellSpec pt c r) →
      validate_forest_poseidon_rows cb = ok (core.result.Result.Ok ()))
    (dirs : Array ProverAspis.aspis_core.field.M31 24#usize)
    (hdirs : compile_forest_from_copies_loop1 input.super_root_directions input.pair.selected_second
      input.pair.membership (Array.repeat 24#usize ProverAspis.aspis_core.field.M31.ZERO) 0#u32 = ok dirs)
    (vb0 vb1 vb2 : Array ProverAspis.aspis_core.field.M31 30#usize)
    (hvb0 : value_bits input.pair.value = ok vb0)
    (hvb1 : value_bits out_value = ok vb1)
    (hvb2 : value_bits change.value = ok vb2) :
    ∃ comp : PoolV1PairForestMergedC1CompilationV1,
      compile_forest_from_copies input out_value recipient change pub lane_anchor snapshot =
        ok (core.result.Result.Ok comp) ∧
      comp.trace.variant = PoolV1PairTraceVariantV1.Withdrawal ∧
      comp.trace.afterstate = after ∧
      ∀ c < 16,
        (comp.semantic_c1.c1.val[c]!).val.length = 1024 ∧
        ∀ r < 1024, ((comp.semantic_c1.c1.val[c]!).val[r]!).val = compiledCellVal pt c r := by
  obtain ⟨cb, hcb, hcb_spec⟩ := copy_records_banks_of_parts cr pt hparts hpt
  have hst_len : ∀ c < 16, 1008 + 11 ≤ (cb.stable.val[c]!).val.length := fun c hc => by
    rw [(hcb_spec c hc).1]; omega
  have hmg_len : ∀ c < 16, 1008 + 11 ≤ (cb.merged.val[c]!).val.length := fun c hc => by
    rw [(hcb_spec c hc).2.2.1]; omega
  obtain ⟨st', hst', hst'_len, _⟩ := write_partial_bits_spec cb.stable 1008#usize (by simp) hst_len
  obtain ⟨mg', hmg', hmg'_len, hmg'_spec⟩ := write_partial_bits_spec cb.merged 1008#usize (by simp) hmg_len
  have hvr : validate_forest_poseidon_rows cb = ok (core.result.Result.Ok ()) := hval_rows cb hcb_spec
  refine ⟨{
    trace := {
      stable := { c1 := st' },
      late := cb.late,
      variant := PoolV1PairTraceVariantV1.Withdrawal,
      private_directions := dirs,
      value_bits := Array.make 3#usize [vb0, vb1, vb2],
      public_outputs := PoolV1PairTracePublicOutputsV1.Withdrawal pub.anchor pub.nullifier pub.change_commitment outPair,
      afterstate := after
    },
    semantic_c1 := { c1 := mg' },
    public_statement := {
      live_snapshot := snapshot,
      candidate_afterstate := after
    }
  }, ?_, rfl, rfl, ?_⟩
  · unfold compile_forest_from_copies
    simp [hnew, hsel, hinleaf, hp1, hleafd, m31_array_ne_refl,
      hp21, hnul, hnul_fmt, hchg, hrec_none, hsingle, houtPair, hlate, hcan, hp24,
      hcb, hvr, hdirs, value_aux_row_start_ok, hst', hmg', hvb0, hvb1, hvb2,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
  · intro c hc
    refine ⟨by rw [hmg'_len c hc, (hcb_spec c hc).2.2.1], fun r hr => ?_⟩
    have hcell := hmg'_spec c hc r
    have hpartial : (cb.merged.val[2]!).val[1008 + 6]! = copyCellSpec pt 2 1014 :=
      ((hcb_spec 2 (by omega)).2.2.2 1014 (by omega)).2.2
    have horig : (cb.merged.val[c]!).val[r]! = copyCellSpec pt c r :=
      ((hcb_spec c hc).2.2.2 r hr).2.2
    rw [hcell]
    simp only [UScalar.ofNatCore_val_eq, hpartial, horig]
    rfl

theorem compile_forest_from_copies_transfer_spec
    (input : PoolV1PairForestInputNoteWitnessV1) (out_value : U32)
    (recipient : Option PoolV1OutputNoteWitnessV1) (change : PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (lane_anchor : Array ProverAspis.aspis_core.field.M31 8#usize)
    (snapshot : PoolV1PairLiveSnapshotV1)
    (expected : Array ProverAspis.aspis_core.field.M31 8#usize)
    (hrec_some : pub.recipient_commitment = some expected)
    (cr : CopyRecords) (hnew : CopyRecords.new input out_value recipient change snapshot pub.asset = ok cr)
    (pt : Parts) (hparts : parts cr.w cr.p = ok pt) (hpt : pt.blocks.val.length = 57)
    (sel : Array ProverAspis.aspis_core.field.M31 8#usize)
    (hsel : PoolV1PairLeafWitnessV1.selected_commitment input.pair.pair_leaf input.pair.selected_second = ok sel)
    (hinleaf : CopyRecords.input_leaf cr = ok sel)
    (leafd : Array ProverAspis.aspis_core.field.M31 8#usize)
    (hp1 : CopyRecords.path_digest cr 1#usize = ok leafd)
    (hleafd : PoolV1PairLeafWitnessV1.leaf_digest input.pair.pair_leaf = ok (core.result.Result.Ok leafd))
    (hp21 : CopyRecords.path_digest cr 21#usize = ok lane_anchor)
    (hnul : CopyRecords.nullifier cr = ok pub.nullifier)
    (hnul_fmt : ProverAspis.aspis_statement.pool_v1.format.pool_v1_nullifier input.pair.nullifier_key input.pair.salt = ok pub.nullifier)
    (hchg : CopyRecords.change cr = ok pub.change_commitment)
    (hrec : CopyRecords.recipient cr = ok expected)
    (outLeaf : PoolV1PairLeafWitnessV1)
    (htwo : PoolV1PairLeafWitnessV1.two_outputs expected pub.change_commitment = ok (core.result.Result.Ok outLeaf))
    (outPair : Array ProverAspis.aspis_core.field.M31 8#usize)
    (houtPair : CopyRecords.output_pair cr = ok outPair)
    (after : PoolV1PairVerifiedAfterstateV1)
    (hlate : late_append cr snapshot outPair = ok (core.result.Result.Ok after))
    (hcan : compile_forest_from_copies_loop2 input.super_root_siblings false 0#usize = ok false)
    (hp24 : CopyRecords.path_digest cr 24#usize = ok pub.anchor)
    (hval_rows : ∀ cb : CopyBanks,
      (∀ c < 16, (cb.stable.val[c]!).val.length = 1024 ∧ (cb.late.val[c]!).val.length = 1024 ∧
        (cb.merged.val[c]!).val.length = 1024 ∧
        ∀ r < 1024, (cb.stable.val[c]!).val[r]! = (if isLateRow r then 0#u32 else copyCellSpec pt c r) ∧
          (cb.late.val[c]!).val[r]! = (if isLateRow r then copyCellSpec pt c r else 0#u32) ∧
          (cb.merged.val[c]!).val[r]! = copyCellSpec pt c r) →
      validate_forest_poseidon_rows cb = ok (core.result.Result.Ok ()))
    (dirs : Array ProverAspis.aspis_core.field.M31 24#usize)
    (hdirs : compile_forest_from_copies_loop3 input.super_root_directions input.pair.selected_second
      input.pair.membership (Array.repeat 24#usize ProverAspis.aspis_core.field.M31.ZERO) 0#u32 = ok dirs)
    (vb0 vb1 vb2 : Array ProverAspis.aspis_core.field.M31 30#usize)
    (hvb0 : value_bits input.pair.value = ok vb0)
    (hvb1 : value_bits out_value = ok vb1)
    (hvb2 : value_bits change.value = ok vb2) :
    ∃ comp : PoolV1PairForestMergedC1CompilationV1,
      compile_forest_from_copies input out_value recipient change pub lane_anchor snapshot =
        ok (core.result.Result.Ok comp) ∧
      comp.trace.variant = PoolV1PairTraceVariantV1.PrivateTransfer ∧
      comp.trace.afterstate = after ∧
      ∀ c < 16,
        (comp.semantic_c1.c1.val[c]!).val.length = 1024 ∧
        ∀ r < 1024, ((comp.semantic_c1.c1.val[c]!).val[r]!).val = compiledCellVal pt c r := by
  obtain ⟨cb, hcb, hcb_spec⟩ := copy_records_banks_of_parts cr pt hparts hpt
  have hst_len : ∀ c < 16, 1008 + 11 ≤ (cb.stable.val[c]!).val.length := fun c hc => by
    rw [(hcb_spec c hc).1]; omega
  have hmg_len : ∀ c < 16, 1008 + 11 ≤ (cb.merged.val[c]!).val.length := fun c hc => by
    rw [(hcb_spec c hc).2.2.1]; omega
  obtain ⟨st', hst', hst'_len, _⟩ := write_partial_bits_spec cb.stable 1008#usize (by simp) hst_len
  obtain ⟨mg', hmg', hmg'_len, hmg'_spec⟩ := write_partial_bits_spec cb.merged 1008#usize (by simp) hmg_len
  have hvr : validate_forest_poseidon_rows cb = ok (core.result.Result.Ok ()) := hval_rows cb hcb_spec
  refine ⟨{
    trace := {
      stable := { c1 := st' },
      late := cb.late,
      variant := PoolV1PairTraceVariantV1.PrivateTransfer,
      private_directions := dirs,
      value_bits := Array.make 3#usize [vb0, vb1, vb2],
      public_outputs := PoolV1PairTracePublicOutputsV1.PrivateTransfer pub.anchor pub.nullifier expected pub.change_commitment outPair,
      afterstate := after
    },
    semantic_c1 := { c1 := mg' },
    public_statement := {
      live_snapshot := snapshot,
      candidate_afterstate := after
    }
  }, ?_, rfl, rfl, ?_⟩
  · unfold compile_forest_from_copies
    simp [hnew, hsel, hinleaf, hp1, hleafd, m31_array_ne_refl,
      hp21, hnul, hnul_fmt, hchg, hrec_some, hrec, htwo, houtPair, hlate, hcan, hp24,
      hcb, hvr, hdirs, value_aux_row_start_ok, hst', hmg', hvb0, hvb1, hvb2,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
  · intro c hc
    refine ⟨by rw [hmg'_len c hc, (hcb_spec c hc).2.2.1], fun r hr => ?_⟩
    have hcell := hmg'_spec c hc r
    have hpartial : (cb.merged.val[2]!).val[1008 + 6]! = copyCellSpec pt 2 1014 :=
      ((hcb_spec 2 (by omega)).2.2.2 1014 (by omega)).2.2
    have horig : (cb.merged.val[c]!).val[r]! = copyCellSpec pt c r :=
      ((hcb_spec c hc).2.2.2 r hr).2.2
    rw [hcell]
    simp only [UScalar.ofNatCore_val_eq, hpartial, horig]
    rfl

#print axioms m31_array_ne_refl
#print axioms value_aux_row_start_ok
#print axioms late_append_spec
#print axioms compile_forest_from_copies_withdrawal_spec
#print axioms compile_forest_from_copies_transfer_spec
end AspisRefine.TraceLink
