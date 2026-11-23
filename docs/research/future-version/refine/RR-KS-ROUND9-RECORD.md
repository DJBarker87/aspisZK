Proved (all compiled, `#print axioms` of every theorem a subset of propext, Classical.choice, Quot.sound): (1) the frame grammar of `decFinal` (table below); (2) the candidate `0x12 || t || l || r` is NOT separated, for every tag byte `t` (`nodeA_not_separated`, `AspisRRKS9Counter.lean:295`), and two other 66-byte layouts are separated: `nodeC t = 0x12 || l || t || r` for a tag byte `t` outside `161 .. 199`, in particular `t = 0xFF` (`nodeC_separated` `AspisRRKS9Layout.lean:76`, `nodeC_ff_separated`), and `nodeB t = 0x12 || l[0..30] || t || l[31] || r` for `t <> 0` (`nodeB_separated` :66); (3) with the node reads of the verifier model rejected (`NodeSep`), a pass weighs at most `verifierCharge40` (`pass_expected_sep`), `campaign_attacker_count5` holds, and D4 holds for every `Q` and every `k >= 1` with a per-submission term of `0.152` units of `2^-100` (`campaign_D4_sep`, `campaign_sep_bound`). Open: `NodeSep` is FALSE of the pinned node input (`nodeInput_not_separated`); the campaign theorems apply to the redesigned verifier only after its node input replaces `nodeInput` in the verifier programs, which is not done here.
Obligation note: advances the D4 campaign theorem (OWNER-DECISIONS-20261117 item 4, "Still owed") by validating the design of the owner's item 29 (separate Merkle node hashing) before any code, and by deriving the campaign figure under the separation. It does not establish the campaign claim for the pinned verifier. Status: target not yet established.

# RR-KS round 9

New modules in `lean/refine/`: `AspisRRKS9Grammar`, `AspisRRKS9Layout`, `AspisRRKS9Counter`, `AspisRRKS9Campaign`. No earlier file is edited, no earlier theorem or premise is changed, and nothing constrains what the adversary submits or reads.

## Item 1: the frame grammar of `decFinal`

`decFinal = Starts.decAspis FinalByte.fin` (`AspisRows40FinalStarts.lean:30`): R1's byte decoder `dec` where it decodes, else `fin n` on a frame whose label row is `33 .. 39` (`finalRow`, `AspisRows40Starts.lean`). The dispatch by row is `UnifiedDecoder.component`.

`decFinal_grammar` (`AspisRRKS9Grammar.lean:85`): if `decFinal a T` decodes at any table `T`, then `a` is an initialisation frame (`InitFrame9`) or an absorb frame (`RowShape`, round 5). Every other byte string is rejected at every table (`decFinal_none_grammar`, :104). `dec_grammar` (:49) is the same statement for `dec` with the label range `161 .. 192`.

| Frame | Fixed offsets | Free bytes | Accepted total length |
|---|---|---|---|
| init (row 0, label 160) | byte 0 = 85 (`initFrame9_first`); the frame is `domain ++ [0] ++ 4-byte length ++ pub ++ 32-byte root state`, so bytes `0 .. 42` are fixed apart from the length field | the public bytes `pub` and the 32 root-state bytes | exactly `75 + P`, `P` the public length (`initFrame9_length`); for parsed statements `P` is 1427 or 1455 (`SemanticPublicByteBinding.parsed_length`) |
| absorb, rows 1 .. 25 (semantic), label 161 .. 185 | byte 32 = 0 (absorb domain byte), byte 33 = label = 160 + row | bytes 0 .. 31 (the running state; `decFinal_anchor`: some table cell answers exactly these bytes), bytes 34 .. (the message) | at least 34 (`decFinal_length_ge`); every message length up to the codec bound 3717 once one decodes (`decFinal_sub`, round 6), so 34 .. 3751 |
| absorb, row 26 (reseed), label 186 | as above | as above | at least 34; message length not established here |
| absorb, rows 27 .. 30 (opening), 31 (query), labels 187 .. 191 | as above | as above | at least 34; message length free as for rows 1 .. 25 (`decFinal_sub` covers rows 1 .. 31 except 26) |
| absorb, row 32 (joint/rho), label 192 | as above | as above | at least 34; message length not established here |
| absorb, rows 33 .. 39 (final), labels 193 .. 199 | as above | as above | at least 34; message length not established here |
| squeeze `bytes s ++ [1]`, advance `bytes s ++ [2]` | byte 32 = 1, resp. 2; 33 bytes | the state | none: rejected at every table (`frames_rejected`, :131) |
| any other shape (grind or other inputs) | | | none: rejected (`decFinal_none_grammar`) |

`frame66_decodes` (`AspisRRKS9Counter.lean:252`): 66 is an accepted length. At the three-cell table `Tb9 t` (the public-initialisation frame of the empty statement, the row-0 frame, the advance frame answering `bytes (0x12, t, 0, ..., 0)`), `decFinal` decodes the row-1 frame with a 32-byte message `bytes x ++ [0, 161] ++ 0^32`. The upper bound 3751 on absorb lengths and the lengths of rows 26 and 32 .. 39 are not proved here.
`decFinal_none_short` (:123): a frame of fewer than 75 bytes that does not have the absorb shape is rejected whatever its first byte.

## Item 2: the layouts

`NodeTagSeparated node` (`AspisRRKS9Layout.lean:35`): for all children `l`, `r` and every table `T`, `decFinal (node l r) T = none`.

(a) `nodeA t l r = 0x12 || t || l || r` (66 bytes): NOT separated, for every `t` (`nodeA_not_separated`). Byte 32 of the input is `l[30]` and byte 33 is `l[31]`, both free, and 66 is an accepted length (`frame66_decodes`); the explicit children are `l = 0^30 || 0 || 161`, `r = 0^32`, via `exists_nodeA` (:279). The condition stated for (a), byte 32 of every decodable frame being a domain byte or 66 not being accepted, fails on both counts. This is a model theorem about the decoder.

(c) `nodeC t l r = 0x12 || l || t || r` (66 bytes, the children contiguous, the tag at byte 33, the label offset): `NodeTagSeparated (nodeC t)` for every `t` with `t < 161` or `t > 199` (`nodeC_separated`); concretely `t = 0xFF` (`nodeC_ff_separated`). Proof: byte 0 is `0x12`, not 85, and byte 33 is outside the label range of `RowShape` (`decFinal_none`). Recommended layout for the implementation, `T = 0xFF`.

(b) `nodeB t l r = 0x12 || l[0..30] || t || l[31] || r` (66 bytes, the tag at byte 32, the absorb domain offset): `NodeTagSeparated (nodeB t)` for every `t <> 0` (`nodeB_separated`; `t = 0xFF`, `nodeB_ff_separated`). It depends only on the absorb domain byte 0, not on the label range, at the price of splitting the left child. Equivalent alternative.

Both (b) and (c) are separated at every table by the grammar alone; also `decFinal_none_short` makes them independent of the first byte. Both are functions of `(l, r)` only, one oracle call, no level, position or tree id, and no change to the leaves.

Widths (`width_not_listed`, `width_not_public_family`, compiled arithmetic against the list supplied for this round): 66 is not among 182, 184, 280, 110, 79, 83, 138, 514, 162, 65, 62, 39, 71, 935, 3751, 967, 966, 70, 262, 294, 2086, 38, 33, 102; `P`, `112 + P` and `75 + P` differ from 66 for `P` in {1427, 1455} (and `112 + P`, `75 + P` for every `P >= 0`). The first byte `0x12` is used only by nodes in the list of fixed first bytes supplied (85, 0x10, 0x12, 97). The width list itself is taken from the round's instructions and is not checked against the programs here.

## Item 3: the campaign theorem and D4 under the separation

`NodeSep` (`AspisRRKS9Campaign.lean:46`) is `NodeTagSeparated` for the verifier model's node read `BinMerkle32Path.nodeInput (children l r)`. `nodeInput_not_separated` (:50) proves `NodeSep` false (round 6's `node_class_inhabited`). So the theorems below are conditional on a premise that holds only for the redesigned verifier; nothing is concluded for the pinned one.

Under `NodeSep`: `chain_addr` (:75) every read of the node levels of a slot is a node frame (from round 8's `verifyMerged_shape`); `merged_weight0`, `mergedAll_weight0`, `dV_weight0` (:88 to :129) the decision's reads weigh 0 (leaf frames by `decFinal_leaf`, node frames by `NodeSep`); `pass_weight3` (:146) a pass weighs at most `verifierCharge40`; `pass_expected_sep` (:167) `PassExpected verifierCharge40`.

`campaign_attacker_count5` (:176): for every decoder, adversary, `k` and `Q` bounding the adversary's own reads, win at most `kappa (Q + (k+1)*1111) + (Q * capMax + k * verifierCharge40) + k * 2^-126` (round 7's count3 at `P = verifierCharge40`).

D4: `campaign_D4_sep` (:191): for every `Q`, every `k >= 1`, `win <= (Q + k) / 2^100`, `t = Q + k` the adversary's own reads plus one per submission, from `campaign_D4_all` with `pi = 151/1000` (`verifierCharge40_pi`, `verifierCharge40 <= 0.151 / 2^100`). No restriction to `Q <= 2^150` is needed; for `t >= 2^100` the bound is above 1. Per-submission margin (`campaign_sep_bound`, :201, for `Q, k <= 2^100`): `win <= ((3/100) Q + (152/1000) k + 1/10) / 2^100`, so each submission is charged `0.152` units of `2^-100` against the contract's 1 (spare `0.848` per submission), each adversary read `0.03` against 1, and the constant `0.1` is below the spare for `k >= 1`.

What this does not establish: that the verifier with node layout (b) or (c) is the programs `runLevel`, `runLevels`, `tailB`, `verifyMerged` with `nodeInput` substituted, and that the other results used (Merkle binding `kappa`, completeness of the honest prover, the transcript lemmas) hold for the substituted program; and the real program.

## Leaf layout

`decFinal_leaf` (round 5) rejects a leaf frame because byte 33 of a leaf frame of a scanned proof is the top byte of a canonical limb, below 128, hence below the label range 161 .. 199 (`leaf_label_lt`), and the first byte is `0x10`. The reason does not involve the node input, so it survives the node change; the leaf layout needs no change.

## Hypotheses of the new theorems

Grammar and layout theorems: none beyond the stated tag conditions (`t <> 0`, `t` outside `161 .. 199`). Counterexample: none. Campaign theorems: `NodeSep` (false of the pinned model, discharged only by the layout change and the substitution), plus round 7's `hadv` (the adversary's own read count) and `1 <= k` for D4. No axiom, no `sorry`.

## Receipts

`RR-KS-ROUND9-RECEIPTS.json` (search path in `RR-KS-ROUND9-LEAN-PATH.txt`, sha256 `e4fd81f4db36838c006314bfdc84ea8bce45b75181e64b1978f0c0675b60fb8d`; source revision `3f0a4a7a1ddbefb0b96f4772de2f54cda8982008`, `origin/future-version` merged afterwards without a change to any imported module). Accepted attempts, each exit 0, swap 0, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, wall time at most 2.2 s: `rr-ks-R9Layout-a2` and `-e1` (check, emit), `rr-ks-R9Counter-a2`, `rr-ks-R9Grammar-a1`, `rr-ks-R9Campaign-a2`. Replaced attempts (not cited): `rr-ks-R9Layout-a1` (an ambiguous name; a failed index computation), `rr-ks-R9Counter-a1` (simp argument forms; an omega side goal), `rr-ks-R9Campaign-a1` (a missing import; a membership rewrite). Modules reused, not recompiled: every import.

Source sha256: `AspisRRKS9Layout` 012b1d30..., `AspisRRKS9Counter` 31580ae1..., `AspisRRKS9Grammar` c1772a60..., `AspisRRKS9Campaign` 0c2ccc49... (full values in the receipts).

## Where this stopped

Items 1, 2 and 3 delivered in order. Next deliverable: the model change, the verifier programs with the node input as a parameter (or a proved transport of the node address under the tag), so that `NodeSep` becomes a theorem about the redesigned program rather than a premise.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
