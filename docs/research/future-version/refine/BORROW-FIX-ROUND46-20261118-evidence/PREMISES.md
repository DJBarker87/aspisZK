# Round 46 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit. Classes as in rounds
40 to 45: ADOPTED row, PROJECTION of an adopted row, CANDIDATE (not adopted), OCCURRENCE, DOMAIN, STRUCTURE, DERIVED.

## Classification of `transferPacks45` (AspisKeepTree45.lean:39)

Verdict: NOT derived from `poolAmount12`. It follows from `poolAmount12` together with two further clauses, both new and both
CANDIDATE (not adopted); `AspisTransferPacks46.lean` compiles the derivation.

| Clause | Statement | Class | Why `poolAmount12` does not state it |
|---|---|---|---|
| `execLink46 u s exec` (AspisTransferPacks46.lean:35) | `forall ix b a, exec ix b = some a -> (exists infos, a = u ix infos b) \/ (exists infos seeds, a = s ix infos seeds b)` | CANDIDATE, RUNTIME linkage | `poolAmount12 u s` is about the post-state functions `u`, `s`; `transferPacks45 exec token` is about the abstract call interpreter `exec` of `Raw6`. No adopted row relates the two (`Invoke6` ignores the account infos and signers; `RuntimeFaithfulPool6` relates `u`, `s` to the root's endpoint, not to the call nodes). |
| `tag3Packs46 exec token` (AspisTransferPacks46.lean:41) | the conclusion of `transferPacks45` for instructions whose first data byte is 3 (legacy Transfer) | CANDIDATE, projection of the Token processor for tag 3 | `poolAmount12` quantifies over instructions with first byte 12 or 18 only; `instructionOp3` decodes tags 3 and 12 as transfers (`transfer_tag46`). |

`pack_tag12_of_rows46` (line 112): `poolAmount12` and `execLink46` give the packing conclusion for every successful tag-12 call.
`transferPacks45_of_rows46` (line 129): `poolAmount12`, `execLink46`, `tag3Packs46` give `transferPacks45`. `transfer_tag46`
(line 94): the transfer decodings are exactly the first bytes 3 and 12.

Statements, side by side.

`poolAmount12 u s` (AspisVaultPoolEffects12.lean:23): for `Initial11 token mint pda initial`, every `ix` with `ix.program_id = token` and
first data byte 12 or 18, every `before` and `key` with `Live11 (before key)` and `custodyConfigurationBytes (before key) =
custodyConfigurationBytes initial`: `72 <= length` and, for every `infos` (and `seeds`), `transferBytes4 (before key)
(u ix infos before key)` (and `(s ix infos seeds before key)`). No success hypothesis.

`transferPacks45 exec token` (AspisKeepTree45.lean:39): for `Initial11 token mint pda initial`, every `ix`, `anc`, `b`, `a`, `key` with
`exec ix b = some a`, `ix.program_id = token`, `instructionOp3 (ix, anc) = some (transfer s d n)`, `Live11 (b key)` and the same
configuration equation: `72 <= length` and `transferBytes4 (b key) (a key)`.

The reading of the SPL processor given in the round 45 premises supports both; neither is proved here. Not done: the
alternative of restricting `spl` to first byte 12 and proving that byte for the six kinds, which would leave `execLink46` as the
only extra clause.

## Joint satisfiability on real-shaped roots (kind class)

The fields `trace`, `rules`, `spl` of `TxClass45.kind` are PROVED for the constructed `writes` and `exec` of each witness (the `exec`
built by `owned_shape46`, `withdraw_shape46` knows only the call nodes of the root); they are premises when the class is used on a
history. That the real validator satisfies them is the release obligation recorded in round 45.

| Theorem | Extra hypotheses beyond the round 42 witness theorem it extends | Class |
|---|---|---|
| `tx_class46_genesisOwned`, `tx_class46_rolloverOwned` | none (same hypotheses; conclusion `TxClass45.kind` for every `initial`) | as round 42 |
| `withdraw_class46` | `unique`, `own12`, `own13`, `c12`, `c13` | DOMAIN (entry owners and entry images of the vault and destination) |
| `tx_class46_withdrawalV1`, `tx_class46_withdrawalV2` | none; `unique`, `own12`, `own13`, `c12`, `c13`, `selected`, `planProgram` are DERIVED from the witness tables (`Accounts22`, `AccountsTwoLoader36`, `FullImages22`, `FullImagesV2_36`, `PrefixImages21`) | DERIVED |
| row E `poolThenSomeUsize24` (withdrawal) | as round 42 | as round 42 |

## Shared-lane conflict (AspisSharedLaneConflict46.lean)

| Hypothesis of `shared_lane_conflict46` | Class |
|---|---|
| `emptyOk`, `masterNonzero`, `laneRange`, `leafCanonical`, `frontierCanonical`, `shape` | DOMAIN facts the deposit of round 23 satisfies at `load_relative14` (AspisDepositLoad14.lean:55-63) |
| `prep : prepare_deposit_append_v1 ... = ok (append, bytes)` | the construction of `inputs.next_lane_image` in `load_relative14` (nextImage) |
| `success`, `entry`, `carried`, `cells`, `root` | the hypotheses of `loaded_counter24` (round 24), the withdrawal input load of round 25 |
| `indexOne : inputs.lane.tree.next_leaf_index = 1#u64` | conclusion of `relative_whole_and_consistent25` |
| `shared : (root.pre (a 2).key).copied_data.deref.val = bytes.val` | the sharing requirement (the withdrawal's lane account holds the image the deposit wrote); not a fact of either witness |

`splice_lane46` (line 107) shows the deposit's whole-lane write leaves exactly `bytes` in a 768-byte lane account.
