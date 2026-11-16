# P2-SEM round 5

Continuation from 2bf4787031f. Read /Users/dominic/ZK/AGENTS.md completely.
Initial environment check passed all four pinned emission hashes. No HOLD at
the first launch. No Rust, emission, model, library or wallet key changed.

## Four-row group step

AspisSemanticPoseidonGroupStep.lean:16 proves actual successful execution of
one external_linear_lazy_loop0 body, preservation of canonicality, and its
four addressed lanes equal to the existing R0P.poseidonMat4. stateGroupMat
only names this existing model operation and address expression.

```lean
theorem state_external_group_step (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize) (g : Usize) (hg : g.val < 4)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ b, external_linear_lazy_loop0.body state g =
        .ok (.cont (b,Usize.wrapping_add g 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val / 4 = g.val then
        stateGroupMat state ⟨g.val,hg⟩ ⟨j.val % 4,Nat.mod_lt _ (by decide)⟩
        else absQM31 (arrayAt state j))
```

Hypotheses: canonical input is the named arithmetic domain; group<4 is the
active source-loop domain. The named CoreArraySliceOps.arrayMap contract
is reused unchanged from round 4, with the same CoreArraySliceOps HM-D trust
row and ordered map justification. All address bounds, four actual array
reads/writes and row calls are discharged. No width premise. This is a local
source-loop-step refinement, not the entire external layer or oracle.

P2-SEM-r5-groupstep-4: exit 0, wall 4.29s, peak RSS 4,212,932 KiB,
swap 0. Axioms: propext, Classical.choice, Quot.sound, core.array.Array.map
(the pinned external, CoreArraySliceOps HM-D, used under its explicit contract).
Attempts 1–3 failed on local proof elaboration: read-lemma names, coordinate
reconstruction, numeric scalar normalization and monadic pure normalization.
No domain weakening or resource-limit increase. Full source hashes, exact
commands, revisions, cap/admission and receipts for every attempt are in
P2-SEM-ROUND5-COMPILES.json. Every launch checks HOLD, uses fv_slot with
8 GiB/no swap, and runs one lane scope. Dependencies reused by reference
from the round-4 source-matched cache; no full replay.

Status: target not yet established.

## Complete four-group loop

AspisSemanticPoseidonGroupLoop.lean:11 establishes actual execution of the
complete group loop with every processed block equal to existing model mat4.
Exhausted starts (including >4) return unchanged. The proof establishes that
later groups read lanes untouched by earlier updates. This closes the entire
four-group update, before the column sums; the full external layer is pending.
Hypotheses: only canonical input and the same named arrayMap contract as above.
No group-bound premise; loop progress and all active-group bounds discharged.

```lean
theorem state_external_group_loop (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize) (g : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ b, external_linear_lazy_loop0 state g = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if g.val ≤ j.val / 4 then
        stateGroupMat state ⟨j.val/4,by have := j.isLt; scalar_tac⟩
          ⟨j.val%4,Nat.mod_lt _ (by decide)⟩ else absQM31 (arrayAt state j))
```

P2-SEM-r5-grouploop-2: exit 0, wall 1.91s, peak RSS 4,184,576 KiB,
swap 0. Axioms exactly propext, Classical.choice, Quot.sound,
core.array.Array.map (CoreArraySliceOps HM-D, explicit contract above).
Attempt 1 failed solely on a redundant tactic after scalar_tac solved the
bound. Full command/hash/revision/receipts in ROUND5-COMPILES.json.
Focused compile only, reused dependencies, same 8 GiB/no-swap cap and HOLD
check. Status: target not yet established.

## Exact column-sum raw cells

AspisSemanticPoseidonColumnCell.lean:16

```lean
theorem state_column_offsets (c : Usize) (hc : c.val < 4) :
    (Usize.wrapping_add 4#usize c).val = 4+c.val ∧
    (Usize.wrapping_add 8#usize c).val = 8+c.val ∧
    (Usize.wrapping_add 12#usize c).val = 12+c.val
```

AspisSemanticPoseidonColumnCell.lean:31

```lean
theorem state_external_column_cell (state : Array aspis_core.field.QM31 16#usize)
    (c limb : Usize) (hc : c.val < 4) (hl : limb.val < 4) :
    ∃ raw, external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        (state,c) limb = .ok (raw,(state,c)) ∧
      raw.val = stateColumnNat state ⟨c.val,hc⟩ ⟨limb.val,by scalar_tac⟩ ∧
      raw.val < 2^34
```

These local source helpers prove exact addresses and each complete column
raw-cell execution with three no-wrap additions and output below 2^34.
All u32 limb values are covered, without canonicality. The only hypotheses
are column<4 and limb<4 (the successful model index domains); callers owe
those bounds. This does not yet close the column arrays or the external layer.
No width or external contract premise. Both audits: propext,
Classical.choice, Quot.sound only. P2-SEM-r5-columncell-5: exit 0,
wall 2.62s, peak RSS 4,202,004 KiB, swap 0. Attempts 1–4 failed on local
let/monad simplification, implicit array-size inference and total-view bounds.
No resource increase. Full receipts/hashes/revisions/commands are in
ROUND5-COMPILES.json; focused only, same HOLD check and capped scope.

Status: target not yet established.

## Complete column-sum construction

AspisSemanticPoseidonColumns.lean:11

```lean
theorem state_external_column_loop (state : Array aspis_core.field.QM31 16#usize) (output : Usize)
    (ho : output.val < 4) (a : Array U64 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (state,output) a i = .ok b ∧
      (∀ j, (arrayAt b j).val = if i.val ≤ j.val then
        stateColumnNat state ⟨output.val,ho⟩ j else (arrayAt a j).val)
```

AspisSemanticPoseidonColumns.lean:11

```lean
theorem state_external_column_loop (state : Array aspis_core.field.QM31 16#usize) (output : Usize)
    (ho : output.val < 4) (a : Array U64 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (state,output) a i = .ok b ∧
      (∀ j, (arrayAt b j).val = if i.val ≤ j.val then
        stateColumnNat state ⟨output.val,ho⟩ j else (arrayAt a j).val)
```

AspisSemanticPoseidonColumns.lean:65

```lean
theorem state_external_columns_loop (state : Array aspis_core.field.QM31 16#usize)
    (a : Array (Array U64 4#usize) 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
        state a i = .ok b ∧
      (∀ c j, (arrayAt (arrayAt b c) j).val = if i.val ≤ c.val then
        stateColumnNat state ⟨c.val,by have := c.isLt; scalar_tac⟩ j
        else (arrayAt (arrayAt a c) j).val)
```

AspisSemanticPoseidonColumns.lean:65

```lean
theorem state_external_columns_loop (state : Array aspis_core.field.QM31 16#usize)
    (a : Array (Array U64 4#usize) 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
        state a i = .ok b ∧
      (∀ c j, (arrayAt (arrayAt b c) j).val = if i.val ≤ c.val then
        stateColumnNat state ⟨c.val,by have := c.isLt; scalar_tac⟩ j
        else (arrayAt (arrayAt a c) j).val)
```

The actual nested array_from_fn_copy loops construct all sixteen exact raw
column limbs. Inner helper assumes output<4, the model column domain;
the outer theorem discharges this bound at every call. No canonicality,
width or external contract hypothesis. Arbitrary exhausted loop starts
preserve the original arrays. All four audits exactly propext,
Classical.choice, Quot.sound. P2-SEM-r5-columns-2: exit 0, wall 2.06s,
peak RSS 4,186,776 KiB, swap 0. Attempt 1 failed on an implicit result type
annotation. No cap increase or full replay; receipts in ROUND5-COMPILES.json.
This closes source column-sum construction, before the final state-plus-sum
loop and model external-layer composition.

Status: target not yet established.

## Output raw-cell arithmetic

AspisSemanticPoseidonOutputCell.lean:11

```lean
theorem state_column_index (i : Usize) : (i &&& 3#usize).val = i.val%4
```

AspisSemanticPoseidonOutputCell.lean:17

```lean
theorem state_nat_bound (state : Array aspis_core.field.QM31 16#usize)
    (k : Nat) (j : Fin (4#usize).val) : stateNat state k j < 2^32
```

AspisSemanticPoseidonOutputCell.lean:26

```lean
theorem state_column_bound (state : Array aspis_core.field.QM31 16#usize)
    (c : Fin 4) (j : Fin (4#usize).val) : stateColumnNat state c j < 2^34
```

AspisSemanticPoseidonOutputCell.lean:36

```lean
theorem state_external_output_cell (xs : Array U32 4#usize)
    (sums : Array (Array U64 4#usize) 4#usize) (index limb : Usize)
    (hl : limb.val < 4) (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) :
    ∃ raw, external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        (xs,sums,index) limb = .ok (raw,(xs,sums,index)) ∧
      raw.val = (arrayAt xs ⟨limb.val,by scalar_tac⟩).val +
        (arrayAt (arrayAt sums ⟨index.val%4,by have := Nat.mod_lt index.val (by decide : 0<4); scalar_tac⟩)
          ⟨limb.val,by scalar_tac⟩).val ∧ raw.val < 2^35
```

Local source helpers: low-bit/modulo-four agreement is width-generic;
total source limbs and four-limb column sums have unconditional u32-derived
bounds. Actual final raw-cell execution and no-wrap addition require only
limb<4 (model limb domain) and sums<2^34, the bound proved for the constructed
columns. Every source index is covered; masking always yields a bounded column.
The complete output loop must discharge the sum premise using column_bound.
No canonicality, width or external contract premise. Four audits exactly
propext, Classical.choice, Quot.sound. P2-SEM-r5-outputcell-2: exit 0,
wall 1.91s, peak RSS 4,185,540 KiB, swap 0. Attempt 1 failed on a local
Fin-index alias in read simplification. Full receipts in ROUND5-COMPILES.json.
Focused only, same HOLD check/8 GiB/no-swap scope. Full layer/oracle pending.

Status: target not yet established.

## Complete final state-plus-column loop

AspisSemanticPoseidonOutput.lean:16

```lean
theorem state_external_output_array_loop (xs : Array U32 4#usize) (sums : Array (Array U64 4#usize) 4#usize) (index : Usize)
    (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) (a : Array U64 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (xs,sums,index) a i = .ok b ∧
      (∀ j, (arrayAt b j).val = if i.val ≤ j.val then
        (arrayAt xs j).val + (arrayAt (arrayAt sums
          ⟨index.val%4,by have := Nat.mod_lt index.val (by decide : 0<4); scalar_tac⟩) j).val else (arrayAt a j).val)
```

AspisSemanticPoseidonOutput.lean:60

```lean
theorem state_external_output_value (q : aspis_core.field.QM31)
    (sums : Array (Array U64 4#usize) 4#usize) (index : Usize)
    (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) :
    ∃ raw out, aspis_statement.array_from_fn_copy 4#usize core.marker.CopyU64
        external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        0#u64 (stateLimbs q,sums,index) = .ok raw ∧
      extension_from_raw_limbs raw = .ok out ∧ CanonQM31 out ∧
      absQM31 out = absQM31 q + stateColumnTower sums index.val
```

AspisSemanticPoseidonOutput.lean:82

```lean
theorem state_external_output_step (state : Array aspis_core.field.QM31 16#usize)
    (sums : Array (Array U64 4#usize) 4#usize) (i : Usize) (hi : i.val < 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j))
    (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) :
    ∃ b, external_linear_lazy_loop1.body sums state i =
        .ok (.cont (b,Usize.wrapping_add i 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=i.val then
        absQM31 (arrayAt state j)+stateColumnTower sums j.val else absQM31 (arrayAt state j))
```

AspisSemanticPoseidonOutput.lean:106

```lean
theorem state_external_output_loop (state : Array aspis_core.field.QM31 16#usize)
    (sums : Array (Array U64 4#usize) 4#usize) (i : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j))
    (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) :
    ∃ b, external_linear_lazy_loop1 state sums i = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if i.val ≤ j.val then
        absQM31 (arrayAt state j)+stateColumnTower sums j.val else absQM31 (arrayAt state j))
```

Complete actual output-array construction, raw reduction, state update and
suffix loop. stateColumnTower names the existing coordinate reconstruction,
not a changed model. Output value needs only sums<2^34; step/loop additionally
need canonical input to preserve untouched lanes. Step needs i<16; loop proves
all active bounds and accepts arbitrary exhausted starts. These arithmetic
helper domains are discharged by the upcoming external-layer composition.
No width/external contract premise. All audits exactly propext,
Classical.choice, Quot.sound. P2-SEM-r5-output-2: exit 0, wall 2.48s,
peak RSS 4,189,192 KiB, swap 0. Attempt 1 failed on a local index alias and
a tactic that left reflexive case goals. Full receipts in ROUND5-COMPILES.json.
Focused only, same HOLD check/cap; no full replay. Full oracle remains open.

Status: target not yet established.

## Complete external_linear_lazy source-to-model refinement

AspisSemanticPoseidonExternal.lean:11

```lean
theorem state_nat_tower (state : Array aspis_core.field.QM31 16#usize)
    (k : Nat) (hk : k < 16) :
    stateTower (fun j => (stateNat state k j : M31Exact)) =
      absQM31 (arrayAt state ⟨k,by scalar_tac⟩)
```

AspisSemanticPoseidonExternal.lean:19

```lean
theorem state_column_nat_tower (state : Array aspis_core.field.QM31 16#usize) (c : Fin 4) :
    stateTower (fun j => (stateColumnNat state c j : M31Exact)) =
      absQM31 (arrayAt state ⟨c.val,by have := c.isLt; scalar_tac⟩) +
      absQM31 (arrayAt state ⟨4+c.val,by have := c.isLt; scalar_tac⟩) +
      absQM31 (arrayAt state ⟨8+c.val,by have := c.isLt; scalar_tac⟩) +
      absQM31 (arrayAt state ⟨12+c.val,by have := c.isLt; scalar_tac⟩)
```

AspisSemanticPoseidonExternal.lean:32

```lean
theorem state_external_linear_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ out, external_linear_lazy state = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonExternalLinear (fun k => absQM31 (arrayAt state k)) j)
```

The first two are symbolic coordinate/model helper theorems; the first
has exactly its in-bounds lane domain, the second no premise. The top theorem
closes actual pinned external_linear_lazy against unchanged
R0P.poseidonExternalLinear, with successful execution and canonical output.
Only canonical input and the existing named arrayMap contract remain.
All group, offset, limb, raw-sum, output-addition and progress bounds are
discharged internally; no PlatformWord64, source-success or model-equation
premise. The map external is CoreArraySliceOps HM-D, under the same contract
and Rust justification recorded above/round 4. Top audit: propext,
Classical.choice, Quot.sound, core.array.Array.map; helper audits only the
three logical axioms. P2-SEM-r5-external-1: exit 0, wall 3.09s,
peak RSS 4,193,804 KiB, swap 0. Full exact command, hashes/revision, admission
and receipt in ROUND5-COMPILES.json. Focused dependent bridge only; no full
manifest. The full projected oracle, item 7 and semantic endpoint remain open.

Status: target not yet established.

## Complete ordinary full round

AspisSemanticPoseidonFullRound.lean:12

```lean
theorem state_full_nonlinear_step (state constants : Array aspis_core.field.QM31 16#usize)
    (s e : Usize) (hs : s.val < e.val) (he : e.val ≤ 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt constants j)) :
    ∃ t b, t.val=s.val+1 ∧
      full_round_loop.body constants {start:=s,«end»:=e} state =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=s.val then
        R0P.poseidonPow5 (absQM31 (arrayAt state j)+absQM31 (arrayAt constants j))
        else absQM31 (arrayAt state j))
```

AspisSemanticPoseidonFullRound.lean:38

```lean
theorem state_full_nonlinear_loop (state constants : Array aspis_core.field.QM31 16#usize)
    (s e : Usize) (he : e.val ≤ 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt constants j)) :
    ∃ b, full_round_loop {start:=s,«end»:=e} state constants = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val ≤ j.val ∧ j.val < e.val then
        R0P.poseidonPow5 (absQM31 (arrayAt state j)+absQM31 (arrayAt constants j))
        else absQM31 (arrayAt state j))
```

AspisSemanticPoseidonFullRound.lean:71

```lean
theorem state_full_round_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state constants : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt constants j)) :
    ∃ out, full_round state constants = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonFullRound (fun k => absQM31 (arrayAt state k))
          (fun k => absQM31 (arrayAt constants k)) j)
```

Actual full_round refines unchanged R0P.poseidonFullRound for arbitrary
canonical state/constant arrays, with successful execution and canonical
output. Range helpers require only active/exclusive end<=16 as shown; the
full-round theorem discharges them. The named arrayMap contract is inherited
only from the actual external layer. No constant-table/model-result premise.
Nonlinear helpers audit only three logical axioms; full-round audit additionally
core.array.Array.map (CoreArraySliceOps HM-D, same explicit contract).
P2-SEM-r5-fullround-1: exit 0, wall 2.06s, peak RSS 4,193,252 KiB, swap 0.
Full receipts in ROUND5-COMPILES.json; focused only, same HOLD check/cap.
This closes ordinary full_round, before packed rounds and interpolated pairs.

Status: target not yet established.

## Packed-path matrix construction

AspisSemanticPoseidonPackedMatrix.lean:18

```lean
theorem state_packed_matrix_cell_eq (input : StateMatInput) (output limb : Usize) :
    external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb =
    external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb
```

AspisSemanticPoseidonPackedMatrix.lean:25

```lean
theorem state_packed_matrix_row (input : StateMatInput) (output : Usize) (ho : output.val<4) :
    ∃ a : Array U64 4#usize, core.array.from_fn 4#usize
        external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (input,output) = .ok a ∧
      ∀ j, (arrayAt a j).val = stateMatCell input ⟨output.val,ho⟩ j
```

AspisSemanticPoseidonPackedMatrix.lean:18

```lean
theorem state_packed_matrix_cell_eq (input : StateMatInput) (output limb : Usize) :
    external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb =
    external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (input,output) limb
```

AspisSemanticPoseidonPackedMatrix.lean:75

```lean
theorem state_packed_matrix_bound (input : StateMatInput)
    (hc : ∀ k j, (arrayAt (arrayAt input k) j).val < 2147483647)
    (o : Fin 4) (j : Fin (4#usize).val) :
    stateMatCell input o j < 7*2147483647
```

Local source helpers identify the packed-path raw matrix cell with the
already-refined matrix cell on its entire emitted domain, and prove actual
nested from_fn execution and exact natural cells. Row helper needs output<4;
outer theorem discharges every row bound. The strict 7P bound requires only
canonical input limbs; callers owe it. No external contract/width premise.
These do not yet close external_local_packed_raw or packed rounds.
All four audits: propext, Classical.choice, Quot.sound.
P2-SEM-r5-packedmatrix-2: exit 0, wall 2.79s, peak RSS 4,186,292 KiB,
swap 0. Attempt 1 failed on Fin numeral normalization in the bound proof.
Full receipts in ROUND5-COMPILES.json. Same focused capped/HOLD workflow.

Status: target not yet established.

## Packed raw-bound inspection loops

AspisSemanticPoseidonPackedCheck.lean:10

```lean
theorem state_packed_bound_constant : EXTERNAL_LOCAL_LIMB_MODULUS_BOUND = .ok 15032385529#u64
```

AspisSemanticPoseidonPackedCheck.lean:15

```lean
theorem state_packed_check_inner (a : Array (Array U64 4#usize) 4#usize)
    (flag : Bool) (o i : Usize) (ho : o.val < 4) :
    ∃ b, external_local_packed_raw_loop0_loop0 a flag o i = .ok b
```

AspisSemanticPoseidonPackedCheck.lean:15

```lean
theorem state_packed_check_inner (a : Array (Array U64 4#usize) 4#usize)
    (flag : Bool) (o i : Usize) (ho : o.val < 4) :
    ∃ b, external_local_packed_raw_loop0_loop0 a flag o i = .ok b
```

These local source helpers prove the literal bound constant and actual
nested inspection-loop termination. The outer source returns unit; the inner
Boolean is not a returned assertion of the outer function. Matrix bounds
are proved separately above. Inner helper requires only output<4; outer
source discharges it and accepts arbitrary exhausted starts. No canonicality,
width/external contract premise. All three audits exactly propext,
Classical.choice, Quot.sound. P2-SEM-r5-packedcheck-4: exit 0, wall 7.06s,
peak RSS 4,184,172 KiB, swap 0. Attempts 1–3 failed on simplification of the
single checked literal multiplication; replacement computes just that small
constant, not a recurrence or field expression. Full receipts in
ROUND5-COMPILES.json. Same focused capped/HOLD workflow; no full replay.
Full packed arithmetic and oracle remain pending.

Status: target not yet established.

## Shared endpoint statement inspection (compile-free)

Inspected future-version 56165654f414682d2d8d7f3dbbf1d03de3379518,
lean/refine/AspisJoinInterface.lean, SHA256 31414d0e5129af5c32ea56709279cca99838d317510825c76fd11fb6ba62260a.
The final intended conclusion remains exactly AspisRefine.Join.SemEndpoint;
no alternate endpoint has been defined in this lane. The current definition
accepts tr as an argument but has no explicit premise relating tr to the
actual verify_unobserved/Prepared.new executions in its antecedent. Its
conclusion requires queries (take33 tr)=some q and input ...=some i. The
parser/source antecedents mention proof/source/sem/p/g, while tr is absent.
This is a statement-level join issue to resolve before an unconditional
all-tr SemEndpoint theorem can be claimed. No accepting-run counterexample
has been constructed in this lane, and no model or shared interface was
modified. It is not discharged by the arithmetic work above.

## Final audit, host admission review and handoff

Source-only head for the compiled results: 96cbc4bca3e. ROUND5-FINAL-AUDIT.json
records all 29 public theorem declarations in ten new modules, full statements
and lines, final hashes and matching successful compile receipts, exact commands,
source revisions, exit/wall/RSS/swap, limits and complete axiom outputs. The
per-attempt source_revision is HEAD at receipt collection; the exact compiled
uncommitted source is identified by source_sha256 and matches the committed
source. Final source/cache validation in ROUND5-DEPENDENCIES.json checks 43
local transitive sources against the selected host object/source paths. This
reuses source-matched caches by reference, not a coherent release rebuild.
All compiled new sources exclude sorry/admit, new axioms, native_decide and
ofReduceBool. All axiom audits contain only propext, Classical.choice,
Quot.sound, with core.array.Array.map additionally appearing only under the
explicit named CoreArraySliceOps.arrayMap contract (CoreArraySliceOps HM-D).

P2-SEM-r5-packedtail-1 did NOT launch Lean. fv_slot's admission policy withheld
admission from 15:49:25 UTC through the review/stop at 15:59:29 UTC, with
one-minute load 20–23. Its admission log/slot reservation are in
ROUND5-COMPILES.json; no limits.txt, Lean exit status, compile wall/RSS/swap
or axiom output exists because no compile started. At the ten-minute review,
stopped only this lane's identified queued fv_slot wrapper (PID 454843), after
checking the exact attempt command and absence of limits.txt. No owner or
other lane process was changed. No resource limit was raised or bypassed.

Three uncompiled drafts are retained at
W/p0/sem/quarantine/round5-uncompiled/, with local copies in
/tmp/p2-sem-round5-uncompiled/. Exact hashes/paths are in ROUND5-DRAFTS.json.
They are not committed Lean results. They prepare the per-site no-wrap/cast
proof of the packed arithmetic tail, the whole local matrix-and-pack bridge,
and the three-product constant interpolator. The exact uploaded queued tail
is also retained as AspisSemanticPoseidonPackedTail.uploaded.lean there.
Before resuming, inspect the tail's proof shape, check HOLD/admission, restore
it by write-new/rename into lane src, and use a new attempt name. The tail
statement is a local arithmetic lemma under the matrix's already-proved 7P
bound; it is not the full projected oracle.

The final environment check passed all four pinned emission hashes again.
Lane footprint was 21,435,701 bytes before draft retention, far below 3 GB.
No Rust, pinned emission, model, library, wallet/account key or toolchain was
modified. git diff --check passed. No frozen manifest, unrelated runtime,
adversarial or reproducible-build suite was run: the full oracle is not green.

Established this round: complete actual external four-group updates and
column-sum construction; complete final state-plus-column output loop; whole
pinned external_linear_lazy against unchanged R0P.poseidonExternalLinear;
ordinary full_round against unchanged R0P.poseidonFullRound. Both whole
refinements prove source success and canonical output. Their retained premises
are canonical source state/constants as applicable and the existing named
arrayMap library contract. Every intermediate address, progress, u64 sum,
subtraction/reduction-domain obligation used by these completed layers is
proved from its stated input domain. No source-success or model-equation
hypothesis is added. Packed-path raw matrix execution and its strict 7P bound,
and actual bound-inspection loops, are separately compiled local helpers.

Remaining in prescribed order: finish packed external arithmetic/layer,
constant interpolation/table joins and leading/full/internal pairs, then
actual evaluate_state_only_poseidon_oracle_projected against existing model
permutation/projection. Item 7's optimized statement kernels remain open;
composition_parts and terminal_parts remain open; carried fields sem.claims,
sem.extra, sem.before_z1, sem.roots, sem.alpha, sem.z and EquationEndpoint
remain open. Final conclusion must be exactly the shared SemEndpoint; its
currently unlinked transcript argument is recorded above for interface review.
Decoded public statement remains the endpoint input; public parse stays with
R-BIND. No model-domain counterexample was established this round.

Immediate validation blocker: host admission prevented the next focused proof
from starting. Next concrete deliverable: compile/fix the retained symbolic
packed-tail lemma, then compile its prepared external_local_packed bridge.

Status: target not yet established.
