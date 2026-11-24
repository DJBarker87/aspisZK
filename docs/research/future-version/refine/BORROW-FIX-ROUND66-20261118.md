# BORROW-FIX round 66 — boxed checkpoint conversion

Status: target not yet established. This is a partial result within item 1. The lane decoder and source-shaped checkpoint run are not proved; items 2 and 3 were not reached. Owner item 31 remains suspended.

[Compile receipts](BORROW-FIX-ROUND66-20261118-evidence/COMPILES.json) and [ordered search path](BORROW-FIX-ROUND66-20261118-evidence/LEAN-PATH.txt) identify the X21 pin `25693841f3e`, source hashes, attempts and resource measurements. The source base is `ad4dfd02f0ad33ede9ecb972a7b16628b18d82d8`; the pre-existing build overlay was reused. Each compile ran in a separate 8 GiB scope with swap zero. The first bridge attempt failed elaboration; its source changed before the successful attempt. The first vector contract was revised to quantify the allocator parameter, and the revised source compiled. No unchanged compile was repeated.

## Contracts and local helper

[Box conversion contract](../lean/refine/contracts/AllocatorABICompilerSourceToELF_boxTryFrom66.lean) `AspisContracts.AllocatorABICompilerSourceToELF.boxTryFrom66` and [vector conversion contract](../lean/refine/contracts/AllocatorABICompilerSourceToELF_intoBoxedSlice66.lean) `AspisContracts.AllocatorABICompilerSourceToELF.intoBoxedSlice66` are Prop definitions, not proved facts. They are hypotheses representing instances of the adopted `AllocatorABICompilerSourceToELF + TrustedStd` class, as listed in [JOIN-STATEMENT-CENSUS](../JOIN-STATEMENT-CENSUS-20261118.md), Pool members PM:20–21. The box contract gives an array with the same elements when the length is `N`, and the original slice on unequal length. The emitted carrier does not represent allocation identity; the class also specifies the same allocation on success. The vector contract says a successful conversion preserves elements; it does not assert allocation success. [Rust Box documentation](https://doc.rust-lang.org/stable/std/boxed/struct.Box.html) describes the in-place conversion and returned original box on length mismatch; [Rust Vec documentation](https://doc.rust-lang.org/std/vec/struct.Vec.html) describes conversion and capacity adjustment. These documents are supporting references, not an independent pinned-toolchain replay.

[AspisCheckpointBox66.lean](../lean/refine/AspisCheckpointBox66.lean:10) proves the following local emitted-source helper, whose full statement is:

```lean
theorem checkpoint_box66
    (boxRow : AspisContracts.AllocatorABICompilerSourceToELF.boxTryFrom66)
    (vecRow : AspisContracts.AllocatorABICompilerSourceToELF.intoBoxedSlice66)
    {T : Type} (v : alloc.vec.Vec T) (s : Slice T)
    (length8 : v.val.length = (8#usize).val)
    (boxed : alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s) :
    ∃ a : Array T 8#usize,
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s = .ok (.Ok a) ∧
      a.val = v.val
```

`boxRow` and `vecRow` are the adopted-class hypotheses described above. `length8` is the required vector length; `boxed` is the explicit allocation-success observation. `v`, `s`, and `T` are arbitrary inputs. The theorem proves the last conversion preserves the elements of a length-eight vector; it does not show that checkpoint execution constructs that vector or that the allocator returns. It is a local helper, not a source-to-model refinement or security theorem. The printed externals `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` and `alloc.vec.Vec.into_boxed_slice` are the two adopted-class members cited above; the other printed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Item 31 scope

No item-31 witness is established. The existing withdrawal tower is V1 and uses the index-2 lane and its deposit shape, but this round proves no common-table composition and fixes no new amounts or observation premises. `joint_load64` still assumes a successful checkpoint run and its documented bounds and observations. It does not establish the later withdrawal stages or the deposit-lane image relation.

## Stopping point

Stopped in item 1 after the two external contracts and the boxed-conversion helper. The next work is to prove the eight source lane decodes and vector pushes, including a justified successful `into_boxed_slice` observation, then the checkpoint plan and handler run. The emitted `alloc.vec.Vec.into_boxed_slice` allocation-success case remains an observation, not a contract established here. Owner item 33 supplies `each_ref` and `map` for the later checkpoint plan; item 32 supplies row R for the later call-tree derivation. Neither is used by this helper. The source-shaped run, composition with `tx_class60_withdrawalV1`, `AtSuccessfulSites26`, `AtSitesCk59`, and `history65` remain open. No counterexample is claimed.

landing check exits 0.

Status: target not yet established.
