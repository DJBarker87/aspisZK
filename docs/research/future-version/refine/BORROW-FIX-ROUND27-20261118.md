Consumer: Layer 2, through `deposit_layer2_plug11` for the deposit as before; for the genesis mode the tail is `layer2_of_local26` with `deposit_layer2_plug26_genesis` (AspisDepositLayer2Plug26.lean), over the Layer 1 target `Statement26 .genesis`. This round supplies computation targets and a body-shape fact for that target; it does not prove a clause of it.

Answer (3): **not decided.** The relative joint witness for `Statement26 .genesis` with the program-owned zeroed preparation was NOT built, so neither "handler success holds relative to ..." nor "UNSATISFIABLE" is established. No conflict among the clauses of `Statement26 .genesis` was found and none was refuted by a compiled counterexample. The exact site where the construction stops is stated under "Vacuity answer" below.

# Round 27 -- genesis computation targets and body shape (ProgramOwnedZeroed preparation)

21 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND27-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND27-20261118-evidence/LEAN-PATH.txt).

## Results

All four modules compile in X21 (pin 25693841f3e), exit 0, no declared sorry, no raised limit. Axiom outputs are in COMPILES.json; the permitted logical axioms plus pinned emitted external declarations only (rows named below).

1. **The index-0 lane and the first-leaf append (new computation target; AspisGenesisTargets27.lean, sha256 `30de9009fced5a0bb9a0a882e1d2d8829a1679883163d0839b54008ae26234f5`).** `GenesisTree27 empty` is the lane tree before the first deposit: index 0, the empty frontier (first twenty entries of the fixed table) and the table entry at the tree depth as root. `genesis_valid27`: it passes the emitted `validate_with_empty_roots` for any table. `genesis_counter27`: the counter word of its encoded image is eight zero bytes (the form `LaneNext26` reads). `genesis_lane_targets27` (under the adopted `poolSliceArrayNe` row, printed as `Slice.Insts.CoreCmpPartialEqArray.ne`): for any nonzero master bytes, lane id below 8 and canonical leaf, there are the emitted fixed table `empty` (canonical, `EmptyChain3`), an encoding of the index-0 lane that decodes back to the same lane, and, through the unchanged `PrepareAppendGoal12` (`prepare_append3`), a successful `prepare_deposit_append_v1` with append leaf index 0, root sequence 1 and a canonical root. No tree level, hash or recurrence is evaluated; the validation uses `validate_shape3` and the root comparison only.
2. **The 128-byte two-root prefix (new target; AspisGenesisPrefix27.lean, sha256 `90c77587f5b6bc88ec4508dfa2c8f8392a9b690f7d6c0fa09b427805824c8061`).** `prefix_two27`: given one observation `Pubkey.to_bytes key = ok laneBytes` (the same observation `ObsSelect14` already carries), the emitted `new_root_page_prefix_two_v1 key 0 0 first second` returns exactly `PagePrefix27 laneBytes (digestEncoderBytes first) (digestEncoderBytes second)`: the 64-byte header (magic, version, capacity log2, digest version, lane key, page number 0, first sequence 0, filled 2) followed by the two canonical-digest encodings. Auxiliary: `header_probe27` (the header function), `prefix96_27` and `prefix128_27` (the two emitted prefix-length constants, `64+32` and `64+64`, as Result values). The proof steps through the emitted array and slice operations with the Aeneas step tactic and closes by list algebra; no byte list is evaluated for a concrete key or digest. Printed externals: `solana_pubkey.Pubkey`, `solana_pubkey.Pubkey.to_bytes` (SdkTypeModels row, as in round 14).
3. **The genesis page image (AspisGenesisPage27.lean, sha256 `a3f2c9d38e221481fe010d4355a07225814657ffa2852e2dbc086b3e5f0e2352`).** `page_image_prefix27`: `PageImage13` (the image the proved `page_image_decodes3` reads) equals the prefix followed by 8128 zero bytes. `genesis_page_write27`: take 0 ++ prefix ++ drop 128 of the all-zero 8256-byte page is `PageImage13`; this is the form the `WriteAt10` post state takes at the genesis page write. Pure list algebra, standard axioms only.
4. **The body of the program-owned zeroed genesis (AspisGenesisBody27.lean, sha256 `4f6f26761d1a78f71df328801bc25a2c2022cbb8d29b0665ed78392ed5ee874e`).** `body26_zeroed`: `Body26 [] token rest = seq token rest`; `prefix_shape26_zeroed`: `PrefixShape26 ... ProgramOwnedZeroed sys` holds exactly for the empty list of System calls. `system_bodies26_zeroed`: for a root whose body is the Token call followed by the two writes, `SystemBodies26 system root` (candidate row S) holds when the Token child's program id is `token` and `system ≠ token` (the SdkConstant `poolSystemTokenDistinct` row, already imported by round 26). So in this mode the System-call frame gap of round 26 does not arise and candidate row S is not a premise. The Token child's frame is still the adopted unpassed-account clause, unchanged.

## Vacuity answer (item 3)

**not decided.** The construction stops before the ten-account joint witness. What exists and what does not:

- Compiled and reusable: the computation targets of the genesis mode (items 1 to 3), which round 26 listed as new; the body shape (item 4); the round-26 layout, statement and plug.
- Not built, in order (the exact next site is item (a)):
  (a) the ten-account tables and the Entry26 slice: round 13's `Accounts13` and round 14's key, image and observation tables are stated for `Fin 8`; the genesis tuple adds the payer (index 8, signer, writable, System-owned, not executable) and the System program (index 9, executable, not signer, not writable), and its lane image and page image differ (index-0 lane, `LaneCounter10` fixes counter 1);
  (b) `load_deposit_inputs_v1` over the ten-account slice with the index-0 lane (a re-statement of `load_relative13`, replacing its entry-lane target by `genesis_lane_targets27`);
  (c) `select_deposit_page_mode_v1` returning `FreshGenesis ProgramOwnedZeroed bump, 3, 10` from observations of the page (owner, `data_is_empty`, `data_len`, `try_borrow_data` and deref, `page_bytes_are_zero` through the symbolic zero-scan of round 14, `find_program_address` of the page seeds at page number 0, the `plan_fresh_program_pda` flag and owner reads);
  (d) `plan_deposit_transfer_v1` at token start 3 with expected count 10 (the settlement indices are those of the eight-account witness, but `require_exact_account_count` and `require_unique_accounts` read the whole slice);
  (e) the preparation: `require_payer_and_system_program` on indices 8 and 9, and `require_program_owned_zeroed` on the page (owner, length 8256, zero, rent exemption through `Rent`);
  (f) settlement (a re-statement of round 14's with the ten-account slice);
  (g) `write_deposit_accounts_v1` for the genesis mode using `prefix_two27`, `genesis_page_write27`, `account_data_len_v1` (8256, created length `none`), the two fit checks (768 and 128 against 8256) and the two writes;
  (h) the handler composition for the genesis tuple, the execution tree `root = call entryIx (Entry26 ...) [] b w2 true (Body26 [] (token call) (seq (atom c w1) (atom w1 w2)))`, `AtSuccessfulSites26`, every other conjunct of `Antecedent26` including `ModeEntry26` and `ChildFrames26`, and the finite `ObsConsistent` check for the ten-account observation list.
- Shape review (reading, not a compiled consistency proof): the three borrows of the page data before the write (`account_is_zeroed_program_page` and `plan_fresh_program_pda` in the selection, `require_program_owned_zeroed` in the preparation) have equal arguments and take one guard under the function-of-arguments discipline of `ObsConsistent13`; the guard's release is discarded by the emitted code. The payer and System-program checks are flag and owner conditions on entry fields that no adopted row contradicts. No clause was found to contradict another.
- Observation list for the genesis tuple, each item an instance of one adopted row (owner decisions of 19 November, items 12 and 13, included): the master and lane items of round 13 (borrow, deref, `to_bytes`, `create_program_address`); the page items of (c); the settlement items of round 14; the three account-info clones (`poolAccountInfoClone`); `Pubkey.to_bytes` of every distinct key (item 12, `PubkeyBytesTotality14`); the distinct-address separation of data cells and guards for the ten supplied accounts (item 13, extended from eight to ten, one invocation, no statement about the same address listed twice); the metadata reads. This list is not compiled as a set and was not checked for consistency.

## Hypotheses

Items 1 to 4 take: the adopted `poolSliceArrayNe` row (item 1); the observation `Pubkey.to_bytes key = ok laneBytes` (item 2, the same observation as round 14's selection); the program-id equation of the Token child and `system ≠ token` (item 4). No hypothesis carries a conclusion. No candidate row is added or used. Candidate row S is not a premise of the genesis ProgramOwnedZeroed statement.

## What this round does not establish

No clause of `Statement26 .genesis` is proved, no ten-account observation list exists, and the System-call preparation (CreateOrAllocateSystemOwned) and the rollover mode are not touched. Candidate row S stays with the owner for those. No suspension is lifted. Out of scope: other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation.

## Validation

Source revision of every compile: base commit recorded in COMPILES.json (the merge of `origin/future-version` was already up to date). Environment: X21, pin 25693841f3e, the lane overlay first and the read-only POOL-HASH, rekey, vault, vcons and sraw overlays and reference roots after it (ordered list in LEAN-PATH.txt, SHA256 `3b1232a43217f861bf52ed1f6cc12444f706e18351ef93b189cc2212480f083a`, the same list as round 26). Each compile used the capped slot: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and a 7000 MiB limit. Peak RSS at most 6,499,004 KiB (one superseded attempt; the four final attempts at most 5,782,168 KiB), swap 0, wall time at most 9.64 s. No memory kill, no raised limit. Reused unchanged: the POOL-HASH rounds 2 to 4 objects and all earlier BORROW-FIX objects. No package-wide build, concrete tree or hash normalisation, or adversarial/runtime suite was run.

## Handoff

Established: the genesis computation targets (index-0 lane encode and decode, first-leaf append, 128-byte prefix, genesis page image), and that the zeroed genesis body has no System call and satisfies the candidate row S condition from `system ≠ token`. Retained: adopted rows, stated domains. Added: nothing adopted or candidate. Remaining blocker: the ten-account re-statements (a) to (h) above; the next deliverable is (a) with (b), then (c). 

landing check exits 0.

Status: target not yet established.
