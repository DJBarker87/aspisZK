# Final axiom audit

`PHASH2-audit-02`.

```text
'AspisRefine.PoolHash2.absorb_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.absorb_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.deposit_lane_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.digest_encoding_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.nodeListCanon_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.empty_data_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.node_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.empty_roots_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.empty_roots_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.one_canonical2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.zero_ne_one2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.canonical_table_does_not_imply_first_step2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AspisRefine.PoolHash2.canon_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.hash_fields_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.PoolHash2.hash_fields_success_weaker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.PoolHash2.hash_fields_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.PoolHash2.append_digest_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.note_commitment_success_weaker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.PoolHash2.note_commitment_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.PoolHash2.value_limit2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.checked_add_small2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.instruction_max2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.payment_check2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.decode_encoded2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.shared_array_slice2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.request_decode_cases2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash2.request_corrected_success2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash2.request_exact_amount_domain2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash2.request_counterexample2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash2.request_goal_false2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne]
'AspisRefine.PoolHash2.request_wire_length2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.request_bytes_returns2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.request_wire_parts2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.root_append_bytes_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.root_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.root_location_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.canonical_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.canonical_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.profile_canonical_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.zero_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.single_validate' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.single_output_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.sponge_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.PoolHash2.parent_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.nodes_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.carry_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.reconstruct_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.canon_setSlice' depends on axioms: [propext]
'AspisRefine.PoolHash2.small_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.permutation_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.tree_parent_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisContracts.CoreSliceIteratorModel.full_implies_eight2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.PoolHash2.closed_targets2' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.PoolHash2.conditional_on_unadopted_targets2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```
