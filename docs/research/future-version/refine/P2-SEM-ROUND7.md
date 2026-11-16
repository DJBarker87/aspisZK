# P2-SEM round 7

Merged origin/future-version in one git operation, merge cdef2afd5ca,
from round-six b6715726127. Read /Users/dominic/ZK/AGENTS.md completely.
The initial host check_env.sh passed all four pinned emission hashes.
No Rust, emitted source, model, library, or wallet/account key was changed.

The endpoint target remains the exact hsem parameter of acceptance_join,
AspisAcceptanceJoin.lean:63–66, and the corresponding Stage2TransportOCA
section variable. The transcript is Messages.transcript D X mpub
(codecModelBytes proof) parsed H 40, built by msgsOf. Despite the brief's
wording “Context-guarded”, these lines quantify mpub/parsed and guard by
absPublic and parseSummed; Context is the subsequent endpoint families'
guard. No change to the requested statement is made.

P0-DIG's landed DigFact_readers (AspisDigFactReaders.lean:13) supplies Guard,
queries/input/read, query decoding, and native rho canonicality/value.
It replaces the round-six pending DigFact_guard assumption in the planned
composition. No DigFact_guard hypothesis is authorized or needed henceforth.
Its requirements include the named sliceArrayNe/arrayMap trust contracts,
public abstraction and decoded corrected public parse, actual buffered parser
path and abstraction, verify_unobserved success, and Prepared.new success.
EquationEndpoint and RelationInputs remain arithmetic obligations here.

All new compiles use bind/objs FIRST, then sem/objs and referenced lane
objects, then lean_path_verifier_bind.txt. Exact LEAN_PATH, argv, source hash,
source revision, exit, wall time, peak RSS, swap, admission and scope limits,
and complete axiom output are retained in P2-SEM-ROUND7-COMPILES.json.
Every launch checks HOLD, uses a unique FV_CAP_G=8 fv_slot scope, no swap,
and lean -j1 -M7000 -DElab.async=false. One lane compile runs at a time.
No package or frozen-manifest replay has been run.

Status: target not yet established.

## Bounded preweighted closure

Local source-helper refinement. `preweighted_offsets` proves all multiplication
and addition addresses exact on either supported word width. `preweighted_cell`
proves the actual closure returns exactly the zero-extended window lane.
Hypotheses: start+N≤96 (semantic 96-lane caller domain), group<24
(packed destination domain), lane<4 (packing domain). No canonicality,
contract, platform-width, success or assumed model-result premise.
The complete loop and accumulation are not established by this file.
Attempts cells-1/2 failed at local subtraction/index rewriting; cells-3
passed: exit 0, wall 1.81s, peak RSS 4,192,348 KiB, swap 0. Both axiom
audits contain only propext, Classical.choice, Quot.sound.

AspisSemanticPreweightedCells.lean:17

```lean
theorem preweighted_offsets {N : Usize} (start g k : Usize)
    (h : start.val+N.val≤96) (hg : g.val<24) (hk : k.val<4) :
    (Usize.wrapping_mul 4#usize g).val=4*g.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize g) k).val=4*g.val+k.val ∧
    (Usize.wrapping_add start N).val=start.val+N.val
```

AspisSemanticPreweightedCells.lean:37

```lean
theorem preweighted_cell {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g k : Usize) (h : start.val+N.val≤96) (hg : g.val<24) (hk : k.val<4) :
    add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      (g,start,a) k = .ok (preweightedLane a start.val (4*g.val+k.val),(g,start,a))
```


## Four-lane preweighted pack

Local source-helper refinement: the actual from_fn and pack succeed and equal the existing poseidonPackingFormula on the zero-extended lanes. Hypotheses: start+N≤96 and group<24 are caller address domains; canonicality of each input lane is the arithmetic domain. No contract, width, source-success or assumed model-value premise. Does not yet establish add_preweighted or accumulation. pack-1 failed only at WP and slice/numeral normalization; pack-2 passed.

AspisSemanticPreweightedPack.lean:18

```lean
theorem preweighted_lanes {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Usize) (h : start.val+N.val≤96) (hg : g.val<24) :
    ∃ lanes : Array aspis_core.field.QM31 4#usize,
      core.array.from_fn 4#usize
        (add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
        (g,start,a) = .ok lanes ∧
      ∀ j, arrayAt lanes j = preweightedLane a start.val (4*g.val+j.val)
```

AspisSemanticPreweightedPack.lean:45

```lean
theorem preweighted_pack {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Usize) (h : start.val+N.val≤96) (hg : g.val<24)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ lanes out, core.array.from_fn 4#usize
        (add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
        (g,start,a) = .ok lanes ∧
      aspis_core.field.qm31_pack_base4 (Array.to_slice lanes) = .ok out ∧
      CanonQM31 out ∧ absQM31 out=preweightedGroup a start.val g.val
```

Validation: P2-SEM-r7-pack-2, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.67.
Maximum resident set size (kbytes): 4187348.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.preweighted_lanes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.preweighted_pack' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Single destination accumulation

Local source-helper refinement: the actual bounded read/pack/add/write tail succeeds, preserves canonicality, and adds the group contribution to exactly its destination. Hypotheses: start+N≤96 and group<24 (caller address domains), and canonicality of all source and packed lanes (arithmetic domains). No external contract or width premise. The inclusive iterator and complete function are not yet included. update-1 failed on let-bound index rewriting; update-2 passed.

AspisSemanticPreweightedUpdate.lean:11

```lean
theorem preweighted_update {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start g : Usize)
    (h : start.val+N.val≤96) (hg : g.val<24)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ b, (do
      let lanes ← core.array.from_fn 4#usize
        (add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) (g,start,a)
      let q ← Array.index_usize packed g
      let q1 ← aspis_core.field.qm31_pack_base4 (Array.to_slice lanes)
      let q2 ← aspis_core.field.QM31.add q q1
      Array.update packed g q2) = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = absQM31 (arrayAt packed j) +
        if j.val=g.val then preweightedGroup a start.val g.val else 0)
```

Validation: P2-SEM-r7-update-2, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.65.
Maximum resident set size (kbytes): 4179300.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.preweighted_update' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Complete preweighted inclusive loop

Local source-loop refinement: every actual from_fn/read/pack/add/write succeeds, canonicality is preserved, and each destination in the nonexhausted inclusive interval receives its own group contribution exactly once. Descending and exhausted ranges return the original array. Hypotheses: start+N≤96 (source window), end<24 (destination bound), canonicality of input and destination arrays (arithmetic domains). No external contract, width, source-success or model-value premise. The top-level first/last calculation remains. loop-1/2/3 failed on notation, last-element propositional proof, and monadic associativity; loop-4 passed. No memory kill or cap increase.

AspisSemanticPreweightedLoop.lean:18

```lean
theorem preweighted_loop {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start : Usize)
    (iter : core.ops.range.RangeInclusive Usize)
    (h : start.val+N.val≤96) (he : iter.«end».val<24)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_preweighted_loop iter packed start a = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) +
        if iter.exhausted=false ∧ iter.start.val≤j.val ∧ j.val≤ iter.«end».val then
          preweightedGroup a start.val j.val else 0)
```

Validation: P2-SEM-r7-loop-4, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.16.
Maximum resident set size (kbytes): 4191344.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.preweighted_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Bounded add_preweighted bridge

Source-to-model refinement of the complete emitted add_preweighted on the named bounded nonempty window domain. Actual execution succeeds, every destination remains canonical, and its abstract value is the old value plus the existing four-way packing of its zero-extended source window. All wrapping add/subtract/multiply and inclusive iterator preconditions are discharged internally. Hypotheses: start+N≤96 (semantic lane bound), N>0 (all current call-site arrays are nonempty), canonical source/destination lanes. No contract, width, source-success or model-result premise. Callers must establish those domains. This theorem makes no whole-emitted-domain claim for empty or out-of-range windows; those branches remain separate domain-case obligations before claiming such total coverage. The helper proves groups outside the nonempty window contribute zero symbolically. bridge-1 passed on first focused check. It does not yet establish semantic_packed, EquationEndpoint or hsem.

AspisSemanticPreweighted.lean:11

```lean
theorem preweighted_group_zero {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Nat) (h : g < start/4 ∨ (start+N.val-1)/4 < g) (hn : 0<N.val) :
    preweightedGroup a start g = 0
```

AspisSemanticPreweighted.lean:24

```lean
theorem add_preweighted_refines {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start : Usize)
    (h : start.val+N.val≤96) (hn : 0<N.val)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_preweighted packed start a = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) +
        preweightedGroup a start.val j.val)
```

Validation: P2-SEM-r7-bridge-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.73.
Maximum resident set size (kbytes): 4185968.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.preweighted_group_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.add_preweighted_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Selector high-range accumulation

Local source-loop refinement of the actual high-selector range accumulator. It succeeds, preserves the selector object and canonicality, and adds the exact bounded abstract high-word sum, including descending/exhausted ranges. Hypotheses: end≤64 (source high-array domain), canonical initial sum and high selector words (arithmetic domains). No source-success, model-result, width or contract premise. The outer slice runner and schedule/path consumers remain separate. highsum-1 failed on targeted unfolding and highsum-2 on an extra completed-goal tactic; highsum-3 passed.

AspisSemanticHighSum.lean:19

```lean
theorem sum_high_range_refines (s : Selectors) (sum : aspis_core.field.QM31)
    (a b : Usize) (he : b.val≤64) (cs : CanonQM31 sum)
    (hc : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out, sum_high_loop0_loop0 {start:=a,«end»:=b} s sum = .ok (s,out) ∧
      CanonQM31 out ∧ absQM31 out=absQM31 sum+highSum s a.val (b.val-a.val)
```

Validation: P2-SEM-r7-highsum-3, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.80.
Maximum resident set size (kbytes): 4191820.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.sum_high_range_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Abstract packing window

Local representation bridge: the source group packing equals the unchanged packing formula on the ordered abstract list, zero-extended at the window boundaries. No hypotheses beyond the displayed source array and natural addresses. Does not assert whole semantic residual correctness. window-1 failed on a dependent list-bound elaboration; window-2 passed.

AspisSemanticPackedWindow.lean:15

```lean
theorem preweighted_group_window {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Nat) :
    preweightedGroup a start g =
      packedWindow (List.ofFn (fun j => absQM31 (arrayAt a j))) start g
```

Validation: P2-SEM-r7-window-2, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.59.
Maximum resident set size (kbytes): 4179620.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.preweighted_group_window' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## TrustedStd range clone contract

The first outer high-sum attempt failed because the pinned Range.clone is
opaque. This is an emitted external, not a false arithmetic obligation.
Added contracts/TrustedStd_rangeClone.lean:13, Prop-valued definition:

```lean
def AspisContracts.TrustedStd.rangeClone : Prop :=
  ∀ r : core.ops.range.Range Usize,
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize r = .ok r
```

Trust map row: `core::ops::range::{impl core::clone::Clone for
core::ops::range::Range<Idx>}::clone`, std, TrustedStd, sum_high caller
pair_forest_semantic_terminal.rs:177. TRUST-ROWS section “Externals re-classed”
explicitly retains Range clone in TrustedStd. Pinned external declaration:
FunsExternal_Template.lean:99–101. Its specialized contract is identity for
Range<usize>; it carries no semantic arithmetic or endpoint conclusion.

Read the installed pinned Rust source on the host:
/home/dombarker/.rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu/lib/rustlib/src/rust/library/core/src/ops/range.rs:83–93.
It derives Clone over the two start/end fields; usize Clone is identity.
rustc reports 1.100.0-nightly (923c95cdf 2026-09-16), matching PIN-RECORD.
Source SHA256 5d791bd2ee8997e93ac72c35db831815d9acbb7aed05cd1539799b7677a13d20.
The attempted public GitHub source fetch was unavailable; the installed exact
pinned source was read instead.

Validation rangeclone-2: exit 0, wall 1.01s, RSS 2,722,568 KiB, swap 0.
Axiom output: propext, Quot.sound, and the pinned Range.clone external
(TrustedStd). rangeclone-1 upload failed before any compile or scope launch;
created the lane's src/contracts and objs/contracts directories, then retried.
This definition states a library trust contract; it does not prove it.

## One-range high selector runner

Local source-helper refinement of the complete actual one-range sum_high slice runner. It proves successful execution, canonical output and exact high-word sum. Hypotheses: end≤64 and canonical high words (caller and arithmetic domains), plus AspisContracts.TrustedStd.rangeClone, the pinned library identity-clone contract justified above. External axiom Range.clone is TrustedStd. The initial attempt exposed the opaque clone; attempts 2/3 fixed module lookup and explicit contract application; attempt 4 passed. To keep bind/objs first, the new contract is compiled with src/contracts as its module root and imported as TrustedStd_rangeClone; its repository file remains contracts/TrustedStd_rangeClone.lean. The nested contracts import would resolve the first bind/objs/contracts directory and cannot find the new lane module. The root-module environment rebuild rangeclone-root-1 passed: exit 0, wall 1.00s, RSS 2,722,468 KiB, swap 0, same axiom audit. No object tree is copied or modified.

AspisSemanticHighRanges.lean:12

```lean
theorem sum_high_one_refines (contract : AspisContracts.TrustedStd.rangeClone) (s : Selectors) (a b : Usize) (he : b.val≤64)
    (hc : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out, sum_high s (Array.to_slice (Array.make 1#usize
        [({start:=a,«end»:=b} : core.ops.range.Range Usize)])) = .ok out ∧
      CanonQM31 out ∧ absQM31 out=highSum s a.val (b.val-a.val)
```

Validation: P2-SEM-r7-highranges-4, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.60.
Maximum resident set size (kbytes): 4179044.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.sum_high_one_refines' depends on axioms: [propext,
```

Status: target not yet established.

## Complete occupancy accumulation consumer

Source-to-model refinement of add_occupancy_lanes: the exact input/output occupancy row constants, actual high/low tensor selector calls, actual variant expected-output, complete factored occupancy kernel and bounded packing/accumulation are composed. Output is canonical and equals the old packed value plus the existing occupancyLanesLiteral packed at slot zero. Hypotheses: canonical high/low selector arrays, opened z, and packed array, all named arithmetic domains. No inverse/Booleanity, source-success, model-result, width or external contract premise. Does not establish the remaining semantic_packed families or endpoint. Attempts 1/2 failed on constant/finite-index normalization; attempt 3 uses checked scalar multiplication/addition specs for exact row constants and passed.

AspisSemanticOccupancyAccumulate.lean:20

```lean
theorem occupancy_expected_refines (v : CompiledVariant) :
    ∃ out, variant_expected_output v = .ok out ∧ CanonM31 out ∧
      (⟨⟨absM31 out,0⟩,0⟩ : QM31Exact)=R0P.occupancyExpected (absVariant v)
```

AspisSemanticOccupancyAccumulate.lean:30

```lean
theorem add_occupancy_refines (pub : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_occupancy_lanes packed pub o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) + packedWindow
        (R0P.occupancyLanesLiteral
          (R0P.copySelectorRow (absSelectors s) 1017)
          (R0P.copySelectorRow (absSelectors s) 1018)
          (R0P.occupancyExpected (absVariant pub.variant))
          (fun k => absQM31 (arrayAt o.z k))) 0 j.val)
```

Validation: P2-SEM-r7-occupancyacc-3, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.78.
Maximum resident set size (kbytes): 4191696.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.occupancy_expected_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.add_occupancy_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Complete path accumulation consumer

Source-to-model refinement of add_path_lanes: actual range 57..63 high sum, low selectors 1/5/9/13, selector multiplication, complete factored path kernel, and bounded packing at scalar slot 32. Output is canonical and equals the old value plus packed unchanged R0P.pathLanes at the exact computed selector. Hypotheses: canonical high/low selector arrays, opened z and succ_z, packed array (arithmetic domains), and the named TrustedStd.rangeClone identity library contract. No Booleanity, source-success, model-value or width premise. External Range.clone uses the TrustedStd row described above. First focused check passed. Not yet complete semantic_packed or EquationEndpoint.

AspisSemanticPathAccumulate.lean:13

```lean
theorem add_path_refines (contract : AspisContracts.TrustedStd.rangeClone)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_path_lanes packed o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) + packedWindow
        (R0P.pathLanes (highSum s 57 6 *
          (((absQM31 (arrayAt s.low ⟨1,by scalar_tac⟩)+absQM31 (arrayAt s.low ⟨5,by scalar_tac⟩))+
            absQM31 (arrayAt s.low ⟨9,by scalar_tac⟩))+absQM31 (arrayAt s.low ⟨13,by scalar_tac⟩)))
          ⟨fun k => absQM31 (arrayAt o.z k),fun k => absQM31 (arrayAt o.succ_z k),
            fun k => absQM31 (arrayAt o.xor12_z k)⟩) 32 j.val)
```

Validation: P2-SEM-r7-pathacc-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.77.
Maximum resident set size (kbytes): 4184712.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.add_path_refines' depends on axioms: [propext,
```

Status: target not yet established.

## Schedule initial-state map

Local source-helper refinement: actual initial closure chooses the prepared multiplier by lane<8, and the actual from_fn constructs all sixteen canonical products with the exact low/high lane split. Hypotheses: PreparedInv for the two prepared multipliers (named representation invariant; the complete schedule caller must construct them), canonical opened z, and lane<16 for the cell only. No Booleanity, field equation, source-success, width or contract premise. This does not yet include domain/length correction writes or the complete schedule consumer. First focused check passed.

AspisSemanticScheduleInitialMap.lean:11

```lean
theorem initial_cell_refines
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (p0 p1 : aspis_core.field.PreparedQm31Multiplier) (x0 x1 : aspis_core.field.QM31)
    (hp0 : PreparedInv p0 x0) (hp1 : PreparedInv p1 x1)
    (hc : ∀ j, CanonQM31 (arrayAt o.z j)) (i : Usize) (hi : i.val<16) :
    ∃ out, semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (p0,o,p1) i = .ok (out,(p0,o,p1)) ∧ CanonQM31 out ∧
      absQM31 out=(if i.val<8 then absQM31 x0 else absQM31 x1)*
        absQM31 (arrayAt o.z ⟨i.val,by scalar_tac⟩)
```

AspisSemanticScheduleInitialMap.lean:45

```lean
theorem initial_map_refines
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (p0 p1 : aspis_core.field.PreparedQm31Multiplier) (x0 x1 : aspis_core.field.QM31)
    (hp0 : PreparedInv p0 x0) (hp1 : PreparedInv p1 x1)
    (hc : ∀ j, CanonQM31 (arrayAt o.z j)) :
    ∃ out : Array aspis_core.field.QM31 16#usize, core.array.from_fn 16#usize
        semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (p0,o,p1) = .ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=(if j.val<8 then absQM31 x0 else absQM31 x1)*
        absQM31 (arrayAt o.z j))
```

Validation: P2-SEM-r7-initialmap-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.60.
Maximum resident set size (kbytes): 4177944.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.initial_cell_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.initial_map_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Two-range high selector runner

Extended the same source runner with sum_high_pair_refines: both actual ranges share one accumulator and occur in source order. Hypotheses: each end≤64, canonical high words, and the unchanged TrustedStd.rangeClone contract. Exact abstract output is the sum of the two highSum ranges, not an assumed selector identity. This supplies the schedule node ranges 4..25 then 33..57. First focused pair check passed. External Range.clone remains TrustedStd.

AspisSemanticHighRanges.lean:12

```lean
theorem sum_high_one_refines (contract : AspisContracts.TrustedStd.rangeClone) (s : Selectors) (a b : Usize) (he : b.val≤64)
    (hc : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out, sum_high s (Array.to_slice (Array.make 1#usize
        [({start:=a,«end»:=b} : core.ops.range.Range Usize)])) = .ok out ∧
      CanonQM31 out ∧ absQM31 out=highSum s a.val (b.val-a.val)
```

AspisSemanticHighRanges.lean:40

```lean
theorem sum_high_pair_refines (contract : AspisContracts.TrustedStd.rangeClone)
    (s : Selectors) (a b c d : Usize) (hb : b.val≤64) (hd : d.val≤64)
    (hc : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out, sum_high s (Array.to_slice (Array.make 2#usize
        [({start:=a,«end»:=b} : core.ops.range.Range Usize),{start:=c,«end»:=d}])) = .ok out ∧
      CanonQM31 out ∧ absQM31 out=highSum s a.val (b.val-a.val)+highSum s c.val (d.val-c.val)
```

Validation: P2-SEM-r7-highranges-pair-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.64.
Maximum resident set size (kbytes): 4182972.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.sum_high_one_refines' depends on axioms: [propext,
'AspisRefine.Semantic.sum_high_pair_refines' depends on axioms: [propext,
```

Status: target not yet established.

## Base-word tower multiplication

Local source-helper refinement re-expressing the landed canonical QM31-by-M31 multiplication theorem with its ordinary tower natural cast. Hypotheses: canonical QM31 and M31 inputs, the named arithmetic domain. No contract or new source/model operation, no width or success premise. First focused check passed. This normalizes schedule domain/length constants without reducing concrete field kernels.

AspisSemanticBaseMultiply.lean:8

```lean
theorem mul_base_word_refines (x : aspis_core.field.QM31) (y : aspis_core.field.M31)
    (hx : CanonQM31 x) (hy : CanonM31 y) :
    ∃ out, aspis_core.field.QM31.mul_m31 x y = .ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 x*(y.val : QM31Exact)
```

Validation: P2-SEM-r7-basemul-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.19.
Maximum resident set size (kbytes): 3105584.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.mul_base_word_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Complete initial and absorption setup

Local source-helper refinement of semantic_initial_and_absorption on arbitrary canonical native tensor selectors. Proves actual success, canonicality of both returned arrays, exact initial selector/domain/length corrections, and the existing scheduleAbsorptionLiteral after the actual variant-selector and high-range computations. Hypotheses: canonical high/low selector words and opened z (arithmetic domains), plus the named TrustedStd.rangeClone identity contract. All prepared invariants and wrapping RATE+1 bounds are constructed internally; no Booleanity, source-success, width or model-result premise. This is a local tensor formula, not yet identification with the model g2 marginal selectors or the complete semantic_packed endpoint. Attempts 1–10 corrected finite numeral instances, scalar domains, duplicate source additions, and symbolic projection rewriting. An unconstrained apply_ite rewrite hit recursion depth (setup-6); replacement restricts it to absQM31. setup-8 hit the default heartbeat limit during repeated case congruence; replacement prunes impossible branches before the finite-index rewrite. No resource or heartbeat cap was increased. setup-11 passed. External Range.clone is TrustedStd.

AspisSemanticScheduleSetup.lean:17

```lean
theorem initial_absorption_refines (contract : AspisContracts.TrustedStd.rangeClone)
    (pub : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) :
    let high := fun j : Fin (64#usize).val => absQM31 (arrayAt s.high j)
    let low := fun j : Fin (16#usize).val => absQM31 (arrayAt s.low j)
    let nodes := highSum s 4 21+highSum s 33 24
    let (transfer,fixed,eight,two) := R0P.scheduleVariantSelectors (absVariant pub.variant)
      (high ⟨27,by scalar_tac⟩) (high ⟨28,by scalar_tac⟩) (high ⟨29,by scalar_tac⟩)
    let full := low ⟨0,by scalar_tac⟩*((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨25,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+transfer+fixed)
    let rate := low ⟨0,by scalar_tac⟩*nodes
    let note := (high ⟨1,by scalar_tac⟩+high ⟨30,by scalar_tac⟩)+transfer
    let domain := (high ⟨0,by scalar_tac⟩*1095958529+note*1095958531)+high ⟨25,by scalar_tac⟩*1095958530
    let length := (high ⟨0,by scalar_tac⟩*8+note*18)+high ⟨25,by scalar_tac⟩*16
    let initial := fun j : Fin (16#usize).val =>
      (if j.val<8 then full+rate else full)*absQM31 (arrayAt o.z j)
    ∃ a b, semantic_initial_and_absorption pub o s = .ok (a,b) ∧
      (∀ j, CanonQM31 (arrayAt a j)) ∧ (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt a j)=if j.val=9 then initial j-low ⟨0,by scalar_tac⟩*length
        else if j.val=8 then initial j-low ⟨0,by scalar_tac⟩*domain else initial j) ∧
      (∀ j, absQM31 (arrayAt b j)=R0P.scheduleAbsorptionLiteral (low ⟨12,by scalar_tac⟩) fixed
        ((high ⟨3,by scalar_tac⟩+high ⟨32,by scalar_tac⟩)+two)
        (((((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨2,by scalar_tac⟩)+high ⟨25,by scalar_tac⟩)+high ⟨26,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+high ⟨31,by scalar_tac⟩)+eight)
        nodes (fun k => absQM31 (arrayAt o.z k)) j)
```

Validation: P2-SEM-r7-setup-11, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:08.60.
Maximum resident set size (kbytes): 4235772.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.initial_absorption_refines' depends on axioms: [propext,
```

Status: target not yet established.

## Named schedule source formulas

AspisSemanticScheduleValues.lean:13 and :31 define scheduleInitialValues and
scheduleAbsorptionValues, the complete pure tensor formulas printed in the
initial_absorption_refines statement above. They name source-helper values;
they do not alter or replace R0P.scheduleInitial/scheduleAbsorption or assert
the selector-marginal/model identification. No hypotheses or new axioms.

The first three schedule consumer attempts and three attempted wrapper
proofs encountered default-heartbeat limits while comparing expanded formula
and finite-index terms. Replacement: compile the pure named definitions first,
then prove the original setup directly against these definitions, then compile
the consumer using their names. No memory/heartbeat limit is increased.
The attempted wrapper theorem is not retained in the source; all failed
receipts remain in COMPILES.json. schedulevalues-defs-1 passed: exit 0,
wall 2.28s, RSS 4,195,816 KiB, swap 0. Each definition's axiom audit is only
propext, Classical.choice, Quot.sound. The named setup keeps precisely the
same quantifiers and canonical-input/library-contract hypotheses; the earlier
full formula statement above remains the before statement for comparison.

## Named setup statement: same obligations

Recompiled the complete setup theorem with scheduleInitialValues/scheduleAbsorptionValues naming exactly its earlier printed formulas. The proof unfolds only these pure definitions and establishes the same actual source success, canonicality and two value functions. No quantifier, carrier, hypothesis, failure event or source/model definition was changed. Named attempt 1 found an extra completed-goal dsimp; named attempt 2 passed. This direct proof replaces the failed large definitional-equality wrapper; all failed evidence is retained. TrustedStd.rangeClone remains the only contract, with the same pinned external audit.

AspisSemanticScheduleSetup.lean:18

```lean
theorem initial_absorption_refines (contract : AspisContracts.TrustedStd.rangeClone)
    (pub : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) :
    ∃ a b, semantic_initial_and_absorption pub o s = .ok (a,b) ∧
      (∀ j, CanonQM31 (arrayAt a j)) ∧ (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt a j)=scheduleInitialValues pub.variant o s j) ∧
      (∀ j, absQM31 (arrayAt b j)=scheduleAbsorptionValues pub.variant o s j)
```

Validation: P2-SEM-r7-setup-named-2, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:09.10.
Maximum resident set size (kbytes): 4223768.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.initial_absorption_refines' depends on axioms: [propext,
```

Status: target not yet established.

## Complete schedule accumulation consumer

Source-helper refinement of complete add_schedule_lanes: composes the actual setup with both complete bounded add_preweighted calls, at slots 0 and 16, with exact source ordering and canonical output. Output is the old packed value plus the two named exact source formulas packed through the unchanged packing formula. Hypotheses: canonical native high/low selectors, opened z and packed lanes; the named TrustedStd.rangeClone contract. No width, assumed source success or model result. The g2-marginal selector identification and remaining semantic_packed families are still open. scheduleacc-named-1 passed in 1.62 seconds after naming the pure formulas and directly proving setup against them; earlier default-heartbeat failures were not rerun with larger limits. Range.clone remains the pinned TrustedStd external.

AspisSemanticScheduleAccumulate.lean:13

```lean
theorem add_schedule_refines (contract : AspisContracts.TrustedStd.rangeClone)
    (pub : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_schedule_lanes packed pub o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=
        (absQM31 (arrayAt packed j)+packedWindow (List.ofFn (scheduleInitialValues pub.variant o s)) 0 j.val)+
          packedWindow (List.ofFn (scheduleAbsorptionValues pub.variant o s)) 16 j.val)
```

Validation: P2-SEM-r7-scheduleacc-named-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.62.
Maximum resident set size (kbytes): 4180556.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.add_schedule_refines' depends on axioms: [propext,
```

Status: target not yet established.

## Shared-selector destination update

Local source-helper refinement of the actual shared-selector update. The two source from_fn lane builders are proved identical as symbolic functions; the already refined four-lane pack is then multiplied by the canonical shared selector before the actual destination addition/write. Output canonicality and exact scaled contribution are proved. Hypotheses: canonical selector, source/destination lanes, start+N≤96 and group<24 (the named arithmetic/address domains). No new contract or model/source-result premise. First focused check passed; the inclusive loop and top-level shared consumer are next.

AspisSemanticSharedPreweightedUpdate.lean:11

```lean
theorem shared_preweighted_lanes_eq {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Usize) :
    core.array.from_fn 4#usize
      (add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) (g,start,a) =
    core.array.from_fn 4#usize
      (add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) (g,start,a)
```

AspisSemanticSharedPreweightedUpdate.lean:19

```lean
theorem shared_preweighted_update {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start g : Usize) (selector : aspis_core.field.QM31)
    (cs : CanonQM31 selector) (h : start.val+N.val≤96) (hg : g.val<24)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ b, (do
      let lanes ← core.array.from_fn 4#usize
        (add_preweighted_shared_selector.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N) (g,start,a)
      let q ← Array.index_usize packed g
      let q1 ← aspis_core.field.qm31_pack_base4 (Array.to_slice lanes)
      let weighted ← aspis_core.field.QM31.mul selector q1
      let q2 ← aspis_core.field.QM31.add q weighted
      Array.update packed g q2) = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = absQM31 (arrayAt packed j) +
        if j.val=g.val then absQM31 selector*preweightedGroup a start.val g.val else 0)
```

Validation: P2-SEM-r7-sharedupdate-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.49.
Maximum resident set size (kbytes): 4182180.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.shared_preweighted_lanes_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.shared_preweighted_update' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Complete shared-selector inclusive loop

Local source-loop refinement of the complete shared-selector inclusive iterator. It scales each actual packed group by the canonical selector, updates exactly its destination once, and preserves canonicality; descending/exhausted starts preserve the input. Hypotheses: canonical selector and input/destination words, bounded window start+N≤96 and end<24. All address and range-step facts are discharged; no contract, width or success premise. First focused check passed. The complete shared-selector top-level first/last calculation is next.

AspisSemanticSharedPreweightedLoop.lean:18

```lean
theorem shared_preweighted_loop {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start : Usize)
    (iter : core.ops.range.RangeInclusive Usize)
    (selector : aspis_core.field.QM31) (cs : CanonQM31 selector) (h : start.val+N.val≤96) (he : iter.«end».val<24)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_preweighted_shared_selector_loop iter packed start a selector = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) +
        if iter.exhausted=false ∧ iter.start.val≤j.val ∧ j.val≤ iter.«end».val then
          absQM31 selector*preweightedGroup a start.val j.val else 0)
```

Validation: P2-SEM-r7-sharedloop-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:04.92.
Maximum resident set size (kbytes): 4191264.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.shared_preweighted_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Complete bounded shared-selector bridge

Source-to-model refinement of complete add_preweighted_shared_selector on canonical nonempty windows within the 96 semantic lanes. It proves success and canonicality, with each abstract destination equal to its old value plus selector times the unchanged four-lane packing of the zero-extended window. Hypotheses: canonical selector/source/destination lanes, start+N≤96 and N>0 (caller arithmetic/address domains). All wrapping and loop obligations are discharged internally. No contract, width, source-success or assumed model-result premise. Empty/out-of-range windows remain separate whole-emitted-domain cases; the theorem does not claim them. First focused check passed.

AspisSemanticSharedPreweighted.lean:13

```lean
theorem add_shared_preweighted_refines {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start : Usize)
    (selector : aspis_core.field.QM31) (cs : CanonQM31 selector) (h : start.val+N.val≤96) (hn : 0<N.val)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_preweighted_shared_selector packed start a selector = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) +
        absQM31 selector*preweightedGroup a start.val j.val)
```

Validation: P2-SEM-r7-sharedbridge-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.82.
Maximum resident set size (kbytes): 4186488.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.add_shared_preweighted_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Complete ten-bit reconstruction

Source-to-model refinement of actual reconstruct_10 with its nine reverse-fold steps. Proves success, canonical output and equality to unchanged R0P.valueReconstruct10 on arbitrary canonical view words. Every wrapping decrement is exact; the eighteen field additions stay symbolic. The only hypothesis is canonicality of view words (named arithmetic domain). No Booleanity, width, source-success or model-result premise, and no external contract. First focused check passed.

AspisSemanticReconstruct10.lean:12

```lean
theorem reconstruct10_refines (view : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt view j)) :
    ∃ out, reconstruct_10 view = .ok out ∧ CanonQM31 out ∧
      absQM31 out=R0P.valueReconstruct10 (fun j => absQM31 (arrayAt view j))
```

Validation: P2-SEM-r7-reconstruct10-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:05.48.
Maximum resident set size (kbytes): 3962344.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.reconstruct10_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## First value bit-range loop

Local source-loop refinement of add_value_lanes_loop0. The actual ten opened z words are squared, subtracted and written to slots 0–9, retaining canonicality and preserving other slots; exhausted starts are exact identity. Hypotheses: canonical opened z and range-array inputs. Every increment and source/write index bound is proved; no Booleanity, source-success, width or contract premise. The bit polynomial is exactly x^2-x, the unchanged valueRange component. Attempts 1–3 fixed let-bound address/index normalization; attempt 4 passed.

AspisSemanticValueBits0.lean:17

```lean
theorem value_bits0_refines (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (a : Array aspis_core.field.QM31 33#usize) (i : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt o.z j)) (ca : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ out, add_value_lanes_loop0 o a i = .ok (o,out) ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=if i.val≤j.val ∧ j.val<10 then
        valueBit o.z (j.val-0) else absQM31 (arrayAt a j))
```

Validation: P2-SEM-r7-bits0-4, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.69.
Maximum resident set size (kbytes): 4199316.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.value_bits0_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Second value bit-range loop

Local source-loop refinement of add_value_lanes_loop1: actual succ_z bit polynomials are written to slots 10–19, canonicality is preserved, and exhausted starts retain the array. Hypotheses: canonical succ_z and range-array words only. Each wrapping offset 10+index and increment is exact on both supported machine widths. No Booleanity, source-success, width or library contract premise. First focused check passed.

AspisSemanticValueBits1.lean:12

```lean
theorem value_bits1_refines (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (a : Array aspis_core.field.QM31 33#usize) (i : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt o.succ_z j)) (ca : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ out, add_value_lanes_loop1 o a i = .ok (o,out) ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=if 10+i.val≤j.val ∧ j.val<20 then
        valueBit o.succ_z (j.val-10) else absQM31 (arrayAt a j))
```

Validation: P2-SEM-r7-bits1-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.74.
Maximum resident set size (kbytes): 4198580.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.value_bits1_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Third value bit-range loop

Local source-loop refinement of add_value_lanes_loop2: actual xor12_z bit polynomials are written to slots 20–29 with canonicality, exact wrapping offsets/increments and unchanged exhausted behavior. Hypotheses: canonical xor12_z and range-array words only. No Booleanity, source-success, width or library-contract premise. First focused check passed.

AspisSemanticValueBits2.lean:12

```lean
theorem value_bits2_refines (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (a : Array aspis_core.field.QM31 33#usize) (i : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt o.xor12_z j)) (ca : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ out, add_value_lanes_loop2 o a i = .ok (o,out) ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=if 20+i.val≤j.val ∧ j.val<30 then
        valueBit o.xor12_z (j.val-20) else absQM31 (arrayAt a j))
```

Validation: P2-SEM-r7-bits2-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.68.
Maximum resident set size (kbytes): 4198564.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.value_bits2_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Complete unweighted value-range segment

Local source-helper refinement of the exact unweighted range segment of add_value_lanes, factored as valueRangeSource. It composes all three actual bit loops, actual reconstruct_10 calls, exact u32 shifts by 10/20, base-word multiplication, reconstruction comparison and both padding cells. Proves the openings object is carried unchanged, successful execution, canonical range output and ordered list equality to unchanged R0P.valueRange. Hypotheses: canonical z/succ_z/xor12_z words only. No Booleanity, width, source-success, model-result or contract premise. valuerange-1 failed on a reserved identifier before a valid source helper was parsed; valuerange-2 passed. The carried-source version strengthens the helper result to return the unchanged openings object so the actual surrounding source can factor through it; valuerange-carry-1 passed. Whole add_value_lanes selector/packing composition remains next.

AspisSemanticValueRange.lean:40

```lean
theorem value_range_refines (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cv : ∀ j, CanonQM31 (arrayAt o.xor12_z j)) :
    ∃ out, valueRangeSource o = .ok (o,out) ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      List.ofFn (fun j : Fin 33 => absQM31 (arrayAt out j)) = R0P.valueRange
        ⟨fun j => absQM31 (arrayAt o.z j),fun j => absQM31 (arrayAt o.succ_z j),
          fun j => absQM31 (arrayAt o.xor12_z j)⟩
```

Validation: P2-SEM-r7-valuerange-carry-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:09.20.
Maximum resident set size (kbytes): 4187484.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.value_range_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Value selector map

Local source-helper refinement of the actual three-element external map. Computes auxiliary-block addresses exactly on both machine widths, proves each source selector callback succeeds canonically, and proves the external ordered map returns precisely model tensor rows 1008, 1010 and 1012. Hypotheses: canonical high/low selector arrays and the existing AspisContracts.CoreArraySliceOps.arrayMap contract (CoreArraySliceOps HM-D, sequential stateful map, same contract as rounds 5/6). External core.array.Array.map is the pinned HM-D item; no new contract is introduced. Attempt 1 fixed a let-bound row rewrite and dependent finite cases; attempt 2 passed. Does not yet compose all of add_value_lanes.

AspisSemanticValueSelectors.lean:10

```lean
theorem value_row_address (k : Usize) (hk : k.val<16) :
    (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK).val=1008 ∧
    (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK) k).val=1008+k.val
```

AspisSemanticValueSelectors.lean:27

```lean
theorem value_selector_cell (s : Selectors) (k : Usize) (hk : k.val<16)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut s k = .ok (out,s) ∧
      CanonQM31 out ∧ absQM31 out=R0P.copySelectorRow (absSelectors s) ⟨1008+k.val,by omega⟩
```

AspisSemanticValueSelectors.lean:42

```lean
theorem value_selectors_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (s : Selectors) (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out : Array aspis_core.field.QM31 3#usize, core.array.Array.map
        add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (Array.make 3#usize [0#usize,2#usize,4#usize]) s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=R0P.copySelectorRow (absSelectors s)
        ⟨1008+2*j.val,by have := j.isLt; scalar_tac⟩)
```

Validation: P2-SEM-r7-valueselectors-2, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.64.
Maximum resident set size (kbytes): 4162692.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.value_row_address' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.value_selector_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Semantic.value_selectors_refines' depends on axioms: [propext,
```

Status: target not yet established.

## Whole-domain source factoring

Local source-helper theorem: actual add_value_lanes equals valueAccumulationSource on its entire emitted domain, preserving aborts/divergence as well as successful results. The factored code uses the exact native unweighted-range segment and retains its returned openings in the surrounding continuation. No hypotheses, arithmetic facts or library behavior are assumed. The pinned external array.map occurs identically on both sides (CoreArraySliceOps HM-D); this syntactic equality does not use a behavioral contract. Attempts 1/2 corrected noncomputability and tuple eta normalization; attempt 3 passed.

AspisSemanticValueFactor.lean:38

```lean
theorem add_value_factor (packed : Array aspis_core.field.QM31 24#usize)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    add_value_lanes packed o s=valueAccumulationSource packed o s
```

Validation: P2-SEM-r7-valuefactor-3, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.67.
Maximum resident set size (kbytes): 4155976.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.add_value_factor' depends on axioms: [propext, Classical.choice, Quot.sound, core.array.Array.map]
```

Status: target not yet established.

## Native array-to-list order

Generic local representation theorem: List.ofFn of the native array abstraction equals mapping the native backing list in order, at every source size. No hypotheses or contracts. First focused check passed. Used to normalize the two conservation lanes without concrete field evaluation.

AspisSemanticArrayValues.lean:7

```lean
theorem array_value_list {N : Usize} (a : Array aspis_core.field.QM31 N) :
    List.ofFn (fun j => absQM31 (arrayAt a j))=a.val.map absQM31
```

Validation: P2-SEM-r7-arrayvalues-1, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.32.
Maximum resident set size (kbytes): 4146808.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.array_value_list' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Status: target not yet established.

## Complete value accumulation consumer

Source-to-model refinement of complete actual add_value_lanes. Composes the real external selector map and ordered selector accumulation, the whole native unweighted range, shared-selector packing at slot 49, actual conservation row and arithmetic, and the two conservation lanes at slot 82. Proves success, canonicality and exact existing R0P.valueRange plus conservation contribution, retaining both padding cells. Hypotheses: canonical high/low selectors, all three opening arrays, packed words, and the unchanged CoreArraySliceOps.arrayMap sequential-map contract (HM-D). No Booleanity, width, assumed native success or assumed model value. Attempts 1/2 corrected dependent array-list rewriting; attempt 3 localized the conservation-row comparison; attempt 4 passed. The pinned external is core.array.Array.map under HM-D. This does not close semantic_packed, composition_parts, EquationEndpoint or hsem.

AspisSemanticValueAccumulate.lean:12

```lean
theorem add_value_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cv : ∀ j, CanonQM31 (arrayAt o.xor12_z j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    let row := R0P.copySelectorRow (absSelectors s)
    let weight := ((0+row 1008)+row 1010)+row 1012
    let model := (⟨fun j => absQM31 (arrayAt o.z j),fun j => absQM31 (arrayAt o.succ_z j),
      fun j => absQM31 (arrayAt o.xor12_z j)⟩ : R0P.Openings _)
    ∃ out, add_value_lanes packed o s = .ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=(absQM31 (arrayAt packed j)+
        weight*packedWindow (R0P.valueRange model) 49 j.val)+
        packedWindow [row 1014*((model.z 0-model.z 1)-model.z 2),
          row 1014*(model.succ 0-model.succ 1)] 82 j.val)
```

Validation: P2-SEM-r7-valueacc-4, exit 0.
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:16.49.
Maximum resident set size (kbytes): 4170488.
Swaps: 0.
Axioms:

```text
'AspisRefine.Semantic.add_value_refines' depends on axioms: [propext,
```

Status: target not yet established.

## Focused final audit

AspisSemanticRound7Audit imports all round-seven proof pieces and the landed
DigFact_readers/Guard and SemEndpoint interface using source-matched cached
objects. This is not a frozen-manifest replay. audit-1 failed only at an
automatically generated `_root_` declaration name; audit-2 corrected that
source line and passed: exit 0, wall 5.74s, peak RSS 4,446,680 KiB, swap 0.
No theorem proof changed for the audit correction.

P2-SEM-ROUND7-AXIOMS.json records all 48 audited declarations:
46 new public declarations (including pure helper definitions/contract),
and two reused landed DIG theorems. New declarations use only propext,
Classical.choice, Quot.sound, plus pinned core.array.Array.map (HM-D) and
Range.clone (TrustedStd) at their recorded contract/syntactic uses. No sorryAx,
ofReduceBool, or non-emission axiom occurs in successful new declarations.
The reused DigFact_readers audit also lists allocator/boxed-vector items,
slice-array eq/ne, Option.eq and Result.unwrap_or_else; each external is mapped
to its exact existing row in AXIOMS.json. No new behavioral contract is inferred
from this reused audit. The full landed reader and transcript_guard types are
printed in the audit receipt, confirming the exact tr and Guard shape.

The current dependency inventory source-matches all 227 checked refinement
sources, resolving the bind/objs reference symlinks to their owning source
roots. No object tree is copied. It includes the landed reader closure.

## Definitions used in the statements

These are pure local representations or literal source segments, not new
protocol-model definitions or hypothesis fields. Their exact definitions are
retained here to make the statement audit self-contained.

AspisSemanticHighSum.lean:11

```lean
def highValue (s : Selectors) (k : Nat) : QM31Exact :=
  if h : k<64 then absQM31 (arrayAt s.high ⟨k,by scalar_tac⟩) else 0
```

AspisSemanticHighSum.lean:15

```lean
def highSum (s : Selectors) (start count : Nat) : QM31Exact :=
  (List.ofFn (fun k : Fin count => highValue s (start+k.val))).sum
```

AspisSemanticPackedWindow.lean:10

```lean
def packedWindow (xs : List QM31Exact) (start g : Nat) : QM31Exact :=
  R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (fun k : Fin 4 => if start≤4*g+k.val then (xs[4*g+k.val-start]?).getD 0 else 0)
```

AspisSemanticPreweightedCells.lean:11

```lean
def preweightedLane {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start source : Nat) : aspis_core.field.QM31 :=
  if h : start ≤ source ∧ source < start+N.val then
    arrayAt a ⟨source-start,by omega⟩ else aspis_core.field.QM31.ZERO
```

AspisSemanticPreweightedPack.lean:39

```lean
def preweightedGroup {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Nat) : QM31Exact :=
  R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (fun k : Fin 4 => absQM31 (preweightedLane a start (4*g+k.val)))
```

AspisSemanticScheduleValues.lean:13

```lean
def scheduleInitialValues (v : CompiledVariant)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    Fin (16#usize).val → QM31Exact :=
    let high := fun j : Fin (64#usize).val => absQM31 (arrayAt s.high j)
    let low := fun j : Fin (16#usize).val => absQM31 (arrayAt s.low j)
    let nodes := highSum s 4 21+highSum s 33 24
    let (transfer,fixed,eight,two) := R0P.scheduleVariantSelectors (absVariant v)
      (high ⟨27,by scalar_tac⟩) (high ⟨28,by scalar_tac⟩) (high ⟨29,by scalar_tac⟩)
    let full := low ⟨0,by scalar_tac⟩*((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨25,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+transfer+fixed)
    let rate := low ⟨0,by scalar_tac⟩*nodes
    let note := (high ⟨1,by scalar_tac⟩+high ⟨30,by scalar_tac⟩)+transfer
    let domain := (high ⟨0,by scalar_tac⟩*1095958529+note*1095958531)+high ⟨25,by scalar_tac⟩*1095958530
    let length := (high ⟨0,by scalar_tac⟩*8+note*18)+high ⟨25,by scalar_tac⟩*16
    let initial := fun j : Fin (16#usize).val =>
      (if j.val<8 then full+rate else full)*absQM31 (arrayAt o.z j)
    fun j : Fin (16#usize).val =>
      if j.val=9 then initial j-low ⟨0,by scalar_tac⟩*length
      else if j.val=8 then initial j-low ⟨0,by scalar_tac⟩*domain else initial j
```

AspisSemanticScheduleValues.lean:32

```lean
def scheduleAbsorptionValues (v : CompiledVariant)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    Fin (16#usize).val → QM31Exact :=
    let high := fun j : Fin (64#usize).val => absQM31 (arrayAt s.high j)
    let low := fun j : Fin (16#usize).val => absQM31 (arrayAt s.low j)
    let nodes := highSum s 4 21+highSum s 33 24
    let (transfer,fixed,eight,two) := R0P.scheduleVariantSelectors (absVariant v)
      (high ⟨27,by scalar_tac⟩) (high ⟨28,by scalar_tac⟩) (high ⟨29,by scalar_tac⟩)
    let full := low ⟨0,by scalar_tac⟩*((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨25,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+transfer+fixed)
    let rate := low ⟨0,by scalar_tac⟩*nodes
    let note := (high ⟨1,by scalar_tac⟩+high ⟨30,by scalar_tac⟩)+transfer
    let domain := (high ⟨0,by scalar_tac⟩*1095958529+note*1095958531)+high ⟨25,by scalar_tac⟩*1095958530
    let length := (high ⟨0,by scalar_tac⟩*8+note*18)+high ⟨25,by scalar_tac⟩*16
    let initial := fun j : Fin (16#usize).val =>
      (if j.val<8 then full+rate else full)*absQM31 (arrayAt o.z j)
    fun j : Fin (16#usize).val => R0P.scheduleAbsorptionLiteral
      (low ⟨12,by scalar_tac⟩) fixed ((high ⟨3,by scalar_tac⟩+high ⟨32,by scalar_tac⟩)+two)
      (((((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨2,by scalar_tac⟩)+
        high ⟨25,by scalar_tac⟩)+high ⟨26,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+high ⟨31,by scalar_tac⟩)+eight)
      nodes (fun k => absQM31 (arrayAt o.z k)) j
```

AspisSemanticValueBits0.lean:12

```lean
def valueBit (view : Array aspis_core.field.QM31 16#usize) (k : Nat) : QM31Exact :=
  if h : k<16 then
    (absQM31 (arrayAt view ⟨k,by scalar_tac⟩))^2-absQM31 (arrayAt view ⟨k,by scalar_tac⟩) else 0
```

AspisSemanticValueFactor.lean:9

```lean
noncomputable def valueAccumulationSource (packed : Array aspis_core.field.QM31 24#usize)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    Result (Array aspis_core.field.QM31 24#usize) := do
  let selectors ← core.array.Array.map
    add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (Array.make 3#usize [0#usize,2#usize,4#usize]) s
  let q0 ← Array.index_usize selectors 0#usize
  let a ← aspis_core.field.QM31.add aspis_core.field.QM31.ZERO q0
  let q1 ← Array.index_usize selectors 1#usize
  let b ← aspis_core.field.QM31.add a q1
  let q2 ← Array.index_usize selectors 2#usize
  let rangeSelector ← aspis_core.field.QM31.add b q2
  let (o3,range) ← valueRangeSource o
  let packed1 ← add_preweighted_shared_selector packed 49#usize range rangeSelector
  let row := Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK) 6#usize
  let conservationSelector ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s row
  let x0 ← Array.index_usize o3.z 0#usize
  let x1 ← Array.index_usize o3.z 1#usize
  let d0 ← aspis_core.field.QM31.sub x0 x1
  let x2 ← Array.index_usize o3.z 2#usize
  let d1 ← aspis_core.field.QM31.sub d0 x2
  let r0 ← aspis_core.field.QM31.mul conservationSelector d1
  let y0 ← Array.index_usize o3.succ_z 0#usize
  let y1 ← Array.index_usize o3.succ_z 1#usize
  let d2 ← aspis_core.field.QM31.sub y0 y1
  let r1 ← aspis_core.field.QM31.mul conservationSelector d2
  add_preweighted packed1 82#usize (Array.make 2#usize [r0,r1])
```

AspisSemanticValueRange.lean:15

```lean
def valueRangeSource (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) :
    Result (aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings × Array aspis_core.field.QM31 33#usize) := do
  let a := Array.repeat 33#usize aspis_core.field.QM31.ZERO
  let (o1,a1) ← add_value_lanes_loop0 o a 0#usize
  let (o2,a2) ← add_value_lanes_loop1 o1 a1 0#usize
  let (o3,a3) ← add_value_lanes_loop2 o2 a2 0#usize
  let z ← reconstruct_10 o3.z
  let u ← reconstruct_10 o3.succ_z
  let hi := U32.wrapping_shl 1#u32 10#u32
  let u1 ← aspis_core.field.QM31.mul_m31 u hi
  let sum ← aspis_core.field.QM31.add z u1
  let v ← reconstruct_10 o3.xor12_z
  let hi1 := U32.wrapping_shl 1#u32 20#u32
  let v1 ← aspis_core.field.QM31.mul_m31 v hi1
  let total ← aspis_core.field.QM31.add sum v1
  let opened ← Array.index_usize o3.z 10#usize
  let diff ← aspis_core.field.QM31.sub opened total
  let a4 ← Array.update a3 30#usize diff
  let x ← Array.index_usize o3.succ_z 10#usize
  let a5 ← Array.update a4 31#usize x
  let y ← Array.index_usize o3.xor12_z 10#usize
  let out ← Array.update a5 32#usize y
  .ok (o3,out)
```

TrustedStd_rangeClone.lean:12

```lean
def _root_.AspisContracts.TrustedStd.rangeClone : Prop :=
  ∀ r : core.ops.range.Range Usize,
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize r = .ok r
```

## Closing state and handoff

The final dependency inventory checks 247 local refinement sources, including
the audit and SemEndpoint interface closure, against the selected cached
objects and their resolved source roots; every source hash matches.
CLOSING.json ties each of the 29 compiled files (audit included) to its exact
committed source revision and matching successful receipt. A receipt's
source_revision is the workspace parent when the check was launched; the
separate source_sha256 is the exact then-working file content. The closing
mapping supplies the eventual committed revision, avoiding any claim that
uncommitted file content was already present at its parent revision.

The closing host check again passes all four pinned emission hashes. Lane
footprint is 66,637,450 bytes, including retained quarantine; no keys or source
artifacts were deleted. Maximum RSS of a successful round-seven check is
4,446,680 KiB (focused audit), with swap zero throughout. No package build,
adversarial/runtime/reproducible-build suite, or frozen-manifest replay ran.
The source-matched shared dependencies and round-six proof objects are reused
by reference, not represented as newly rebuilt.

Established: bounded nonempty add_preweighted and its shared-selector variant;
complete actual path, occupancy, schedule and value accumulation consumers;
complete schedule initial/absorption source formulas; exact high-range sums,
bit loops and reconstruction; whole-domain source factoring for the value
consumer. The schedule formulas remain local tensor expressions; their
identification with the model's marginal selectors is not claimed.

Hypotheses retained: canonical source arithmetic domains and explicit bounded
nonempty window/range domains. The unchanged arrayMap contract is HM-D.
The new rangeClone contract is the existing TrustedStd library identity clone
for Range<usize>, not a new cryptographic assumption. No PlatformWord64,
source-success or assumed arithmetic-model-result hypothesis was added to
these refinement producers.

DigFact_guard is no longer a proposed hypothesis: the landed transcript_guard
and DigFact_readers producer types/axioms are imported and audited against the
corrected public environment. Their final consumption into SemEndpoint still
awaits the missing equation and relation-input producers; no completed hsem
or premise-removal theorem is asserted here.

Remaining in item 1: public-digest selector tensors, windowed copy consumers,
selector construction/marginal identities, scalar/tensor finish and complete
semantic_packed. The empty/out-of-range preweighted branches remain separate
whole-emitted-domain cases before any total-domain claim. Items 2–4 remain:
composition_parts and terminal_parts; carried sem.claims/extra/before_z1/roots/
alpha/z, EquationEndpoint and RelationInputs; then the exact transcript-linked
hsem of acceptance_join and Stage2TransportOCA. No model-domain counterexample
was found. The next concrete deliverable is the public_digest_packed selector
tensor bridge followed by full semantic_packed composition.

Status: target not yet established.
