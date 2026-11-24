# BORROW-FIX round 82 — first-checkpoint planner

Status: target not yet established. This round works on the first-checkpoint path: `has_checkpoint = false`, next sequence zero, and `masterValue3`, the master shape covered by `master_codec3`. The requested twelve-account run and composed withdrawal witness are not established.

## Established local source helpers

The complete statements and every binder are in [STATEMENTS.md](BORROW-FIX-ROUND82-20261118-evidence/STATEMENTS.md). These are emitted-source helpers, not complete source-to-model refinements or security theorems.

- [`checkpoint_plan_first82`](../lean/refine/AspisCheckpointPlanFirst82.lean:22) proves existence of a pure plan from initial and updated master validation, full mask, root canonicality, first-checkpoint and zero-sequence conditions, and per-position lane master, order and capacity conditions. It applies `checkpoint_lane_sequence80` to all eight positions. The validation equations are intermediate premises of this helper, not claimed as new trust rows.
- [`checkpoint_plan_concrete82`](../lean/refine/AspisCheckpointPlanConcrete82.lean:11) discharges those validation equations for `masterValue3` using `master_valid3` and `checkpoint_master_valid61`. Its hypotheses are nonzero identity/policy bindings, the root check, and the eight lane master/order/capacity conditions. It proves existence of a pure plan, not the account planner.
- [`checkpoint_plan_encode82`](../lean/refine/AspisCheckpointPlanEncode82.lean:14) derives the root check from `CanonicalWords11`, uses `plan_value60` to recover the plan's exact checkpoint and next master, and proves that both emitted encoders succeed. It retains the nonzero and lane conditions above. It does not link the supplied lanes or root to account decoding.
- [`checkpoint_global_plan82`](../lean/refine/AspisCheckpointGlobalPlan82.lean:11) uses `global_root57` to obtain a canonical global root from a canonical array of eight roots and combines it with the pure plan and encoders. Its hypotheses are the same nonzero and lane conditions and canonical roots. It does not state that its roots are the decoded lanes' roots.
- [`checkpoint_address_reuse82`](../lean/refine/AspisCheckpointAddress82.lean:10) connects the zero-sequence checkpoint address to the supplied checkpoint account and proves the program-owned reuse selection. It assumes `Fixed10`, the adopted as-ref contract, the master key bytes and exact find-address observation, account owner and flags, and a successful borrow/read of the zero image. These observations do not construct the physical account.
- [`checkpoint_account_plan82`](../lean/refine/AspisCheckpointAccountPlan82.lean:12) joins the emitted account-planner control flow conditional on the individual stage equations: length, alias gate, master and lane decoders, each_ref/map, global root, address, pure plan, reuse selection and both encoders. Its explicit stage-success premises make it an intermediate composition lemma; it is not a source-shaped satisfier. The statements above establish several of those premises separately, but their simultaneous instantiation on the twelve-account table is still open.

The first four helpers have only the three logical axioms. The address and account-planner helpers also print pinned emitted externals: Pubkey and key operations are SdkTypeModels; Rc, Ref, RefCell and account-data operations are S2TrustedSdkBorrow; slice comparison is CoreArraySliceOps; Option/Result operations are CoreOptionResultCombinators; iterator operations are CoreSliceIteratorModel; account-meta constructors are SdkInstructionBuilders; system id is SdkConstant. Box conversion and Vec conversion are instances of AllocatorABICompilerSourceToELF + TrustedStd, and each_ref/map are the array rows adopted by owner item 33. The per-site trust mapping is in [round 12](BORROW-FIX-ROUND12-20261118-evidence/EXTERNAL-SITES.md), with the boxed conversion in rounds 65–66. Owner item 32 adopts row R; this round does not derive a call-tree observation from it.

## Evidence

The X21 environment pin is `25693841f3e`. The [compile receipts](BORROW-FIX-ROUND82-20261118-evidence/COMPILES.json) identify every attempt, exact source hash, source base, resources and axiom output; [LEAN-PATH.txt](BORROW-FIX-ROUND82-20261118-evidence/LEAN-PATH.txt) gives the ordered relative search path. All six final source hashes have focused exit-0 compiles in eight-GiB, zero-swap scopes. Earlier changed-source attempts failed on syntax, elaboration or unresolved goals; their `sorryAx` output is not proof evidence. No unchanged failed compile was repeated. No declaration limit was raised. Existing dependencies were reused and no package-wide replay was run. No background job remains.

## Item 31 scope and stopping point

Stopped during item 1 before the twelve-account instantiation: `checkpoint_account_plan82` has not yet been applied to `checkpoint_master_from_image76`, `checkpoint_decoder_roots73`, the lane-slice and alias lemmas, and the new global/plan/address/encoding results on the same table. The wire, count, unique-key and payer prechecks, row S and item 32, zeroed validation, and two writes have not been joined into `checkpoint_run_success77`. In particular, no successful handler run is assumed to manufacture the result.

Item 2 was not reached: `joint_load64` still needs a successful run and its stated observations; the later withdrawal stages have not been composed over that table. Item 31 remains suspended. No counterexample is claimed. The next deliverable is to instantiate the conditional account-planner join with the actual decoded lanes and root mapping, then combine it with the handler entry and write stages before attempting the withdrawal witness.

landing check exits 0.

Status: target not yet established.
