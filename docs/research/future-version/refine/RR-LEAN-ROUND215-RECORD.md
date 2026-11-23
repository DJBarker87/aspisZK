Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT further established by this round. Round 214's `RR_end_N_comp` is restated as `RR_end_N_comp_Z` with a sharper FreshKS term (below); the restated term is still about `7.4 * 10^3` units of `2^-100` per observed payment, so the restated bound does not support a 100-bit figure. Status: target not yet established.

# Round 215

Four new modules in `lean/refine/`: `AspisRR215Dead.lean`, `AspisRR215Count.lean`, `AspisRR215Ks.lean`, `AspisRR215End.lean`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was merged first (fast-forward to `af1ad3c7ad2`, which carries RR-KS round 4 and round 214).

## Item 1: `decFinal` on the honest prover's own reads

The reads of the erased N-call run `genN` by origin: adversary reads (at most `Q_H`), and per honest call the sampler segment (262,144 derivation reads of width 138 and one empty read) and the simulator segment `jointLog` (262,143 tree-node reads of width 65, 262,144 leaf reads of width 514, 72 duplex-chain reads, the challenge read and two reopened leaf reads; 524,287 + 75 entries).

| class | per call | `decFinal` | theorem |
|---|---|---|---|
| sampler derivation reads (`Round84.privateTag 6 ++ ...`, width 138) and the empty read | 262,145 | `none` at every table | `decFinal_none_derivation` (`AspisRR215Dead.lean:92`) |
| honest leaf reads (`[16,t] ++ 480 zeros ++ salt`, width 514), including the two reopened leaf reads | 262,146 | `none` at every table | `decFinal_none_leaf` (`:209`) |
| tree-node reads (`0x12 ++ left ++ right`, width 65) | 262,143 | NOT excluded by frame shape: the frame parses as an absorb frame when `left`'s last byte is 0 and `right`'s first byte can be any label byte (`node_parse_witness`, `:226`) | no rejection theorem |
| 72 duplex-chain reads and the challenge read | 73 | not classified | none |

Mechanism of the two rejections. A derivation address has byte 0 = 97 (not the initialisation domain byte 85) and byte 32 = 108 (not an absorb frame): `decFinal_none_of_shape` (`:66`). A leaf address has byte 0 = 16 and byte 33 = 0; an absorb frame with label byte below 160 dispatches to row 0, whose decoder needs an initialisation frame (byte 85), and `finalRow` needs a label of 193 to 199: `unified_none_of_label` (`:125`), `decFinal_none_of_label` (`:145`). Both hold for every table and every public statement.

What the node class means. `node_parse_witness` is a statement about the frame parse only: some node address has `34 <= length` and byte 32 = 0. It does not say that any node address decodes at any table. A node read decodes only at a table that holds a chain of earlier cells whose output equals the node's first 32 bytes (`0x12` then the first 31 bytes of its left child), which depends on the oracle's answers and not on the address. A decode-level witness table was not constructed. No counterexample to a rejection claim was compiled, because no rejection claim was made for nodes.

Count, per call: the reads on which `decFinal` can start a decode, as bounded here, are `liveCall = (2^18 - 1) + 75 = 262,218` (`liveCall_val`, `AspisRR215Count.lean:165`): the nodes, the 72 chain reads, the challenge read and the two reopened leaf reads (counted although dead). Round 214's figure was `traceLenPerCall = 786,507`.

Supporting statements in `AspisRR215Count.lean`: `starts_le_liveB` (`:50`: decoded first reads of a trace are at most its entries not known to be rejected), `indexed_live` (`:64`: the entries of an indexed tree log that are not known to be rejected number at most `2^n - 1`), `joint_live` (`:89`), `sampler_live` (`:109`), `live_blocks` (`:129`), and

* `prodN_starts` (`:169`): for every `n`, tape, campaign `C : CampN n`, oracle `H` and `Q_H` with `AdvReads tape C H Q_H`: `decoderFirstReads decFinal emptyTable (eval H (prodN tape C)).1 <= Q_H + n * liveCall`.

## Item 2: the sharper FreshKS bound

`ksEpsZ Q Z = kappa(Q+1111) + (Z * capMax + verifierCharge40) + 2^-126 + 2^-454` (`AspisRR215Ks.lean:46`). `ksEpsZ_le_ksEps` (`:51`): `Z <= Q` implies `ksEpsZ Q Z <= ksEps Q`.

Single-pass endpoint with the decoded-first-read count as a premise (the proofs are those of the unchanged theorems with the one step `decoded first reads <= log length <= Q` replaced by the premise `hz`):

* `charged_weight40_Z` (`:79`), `restricted_union_bound_weighted40_Z` (`:97`), `failure_union_collision_bound40P_model_Z` (`:113`), `single_pass_KS_Z` (`:154`). Premises of the last: `hq : forall H, (eval H P).1.length <= Q` and `hz : forall H, decoderFirstReads decFinal emptyTable (eval H P).1 <= Z`. Conclusion: round 190's `single_pass_KS` with `ksEpsZ Q Z` for `ksEps Q`. `Q` still bounds the log length (it enters `kappa` and the collision and classifier events); only the read charge uses `Z`.

For the N-call run:

* `freshKS_N_pointwise_Z` (`:175`), `mean_freshKS_N_Z` (`:195`): for every `n`, `C : CampN n`, `D`, `Q_H` and `AdvBudgetN C Q_H`, the mean over injective tapes of the FreshKS score is at most `ksEpsZ (traceLenN n + Q_H) (Q_H + n * liveCall)`, that is `kappa(n*786,507 + Q_H + 1111) + ((Q_H + 262,218 n) * capMax + verifierCharge40) + 2^-126 + 2^-454`.

Restated theorems (`AspisRR215End.lean`): `RR_end_N_composed_Z` (`:30`) and `RR_end_N_comp_Z` (`:54`) are round 212's `RR_end_N_composed` and round 214's `RR_end_N_comp` with the first term `ksEps (traceLenN n + Q_H)` replaced by `ksEpsZ (traceLenN n + Q_H) (Q_H + n * liveCall)`. Premises are unchanged (`viewBudget`, `AdvBudgetN C Q_H`, and `RefBudget C D Q W` or `hcomp`). `ksEpsZ_le_units` (`:76`) writes the term with explicit constants: `ksEpsZ Q Z <= kappa(Q+1111) + ((Z * 9063/320000 + 15068/100000 + 2^-26 + 2^-354) / 2^100)`.

The form requested in the brief, with capMax charged only on reads that can decode, holds with "can decode" read as "not rejected by frame shape": the node, chain, challenge and reopened-leaf reads. The form in which the honest tree-node reads are also free is not proved.

## Item 3: the size of every term, in units of `2^-100` (arithmetic only)

Constants used (from `AspisNumeric`): `capMax` between `9061/(10^4 * 2^105)` and `9063/(10^4 * 2^105)`, that is `0.028316` to `0.028322` units; `verifierCharge40` between `0.150` and `0.15068` units. Exact rational evaluation by script of the definitions in the statement; values are not bit figures and no bit figure is claimed.

Terms of `RR_end_N_comp_Z`, for `n` observed payments and `Q_H` attacker reads (`c` the compression budget, `QRef = c + 4746 n + 4745 + 2,276,439`, `Qv` the view lengths, taken at most `786,507 n + Q_H`):

| term | size in units |
|---|---|
| `(Q_H + 262,218 n) * capMax` | `0.028316 (Q_H + 262,218 n)` to `0.028322 (Q_H + 262,218 n)`; per payment `7,424.9` to `7,426.5` (round 214 charged `786,507 n`: `22,270.4` to `22,275.4` per payment) |
| `verifierCharge40` | `0.150` to `0.15068` |
| `2^-126`, `2^-454` | `1.49 * 10^-8`, `2.7 * 10^-107` |
| `kappa(786,507 n + Q_H + 1111)` | `6 (786,507 n + Q_H + 1111)^2 / 2^156`; `4.1 * 10^-35` at `n = 1, Q_H = 0`; `7.9 * 10^-23` at `n = 1, Q_H = 2^40` |
| inventory `(Q_H + 262,145 n + 1111) * C(264,22)/C(262144,22)` (ratio `2^-220.3`) | `1.6 * 10^-31` at `n = 1, Q_H = 0`; `6.6 * 10^-25` at `n = 1, Q_H = 2^40` |
| `threeTermN n (64 QRef) QRef` | `4.3 * 10^-34` at `n = 1, c = 0` |
| alias, duplicate and `Pal` terms, summed over the `n` calls | `8.3 * 10^-36` at `n = 1, Q_H = 0`; `9.5 * 10^-30` at `n = 1, Q_H = 2^40` |
| `collisionEps(QN n Q_H)` | `4.1 * 10^-35` at `n = 1, Q_H = 0`; `7.9 * 10^-23` at `n = 1, Q_H = 2^40` |
| `sum_m (Qv m + KK Qv m) / 2^256` | `2.3 * 10^-36` at `n = 1, Q_H = 0`; `3.2 * 10^-30` at `n = 1, Q_H = 2^40` |
| `C(n,2) / 2^256` | `0` at `n = 1`; `1.1 * 10^-47` at `n = 2` |

Totals at `Q_H = 0`: `n = 1`: `7,425` to `7,427` units; `n = 2`: `14,850` to `14,853`; `n = 10`: `74,249` to `74,265`; `n = 1000`: `7.42 * 10^6` to `7.43 * 10^6`. The attacker-read slope is `0.028316` to `0.028322` units per read. Every term other than the first is below `10^-22` units at `n <= 1000` and `Q_H <= 2^40`, except `verifierCharge40` (0.15) and `2^-126`.

So the remaining size of the restated bound is the node reads' charge: `262,143 * capMax` is `7,422.7` to `7,424.4` units per payment, about `2^12.9` units. The contract's form (OWNER-DECISIONS-20261117 item 4) is `t/2^100` with `t` the attacker's hash work plus submissions; at `Q_H = 0`, `n = 1` the restated bound is about `7,425` units of `2^-100` against `t` of the order of `1`. No 100-bit figure for redirect resistance follows from this bound.

## Where this stopped, and the next deliverable

Item 1 is closed for the sampler and leaf classes. Not reached: the 262,143 node reads per call (and the 73 chain and challenge reads). A rejection by frame shape is not available for nodes (`node_parse_witness`). The next deliverable is the structural argument for nodes: a node read decodes only if its first 32 bytes equal the initial state or the output of an earlier advance cell, which is a coincidence between two oracle outputs; it has to be charged by the collision event of the single-pass proof (`binaryCollision`) rather than by `capMax` per read, which needs `weighted_decoded_first_read_bound` in a form that sums the charge only over reads decoded in a collision-free run. The RR-KS lane's open item (decoded first-read weight of the verifier's Merkle-tail reads) is the same obstruction: the leaf reads of its tail are rejected by `decFinal_none_leaf` when they have the honest leaf shape, the node reads are not rejected by frame shape.

## Hypotheses

`decFinal_none_of_shape`, `decFinal_none_of_label`: `e.length <= L`, the byte conditions displayed. `decFinal_none_derivation`, `decFinal_none_leaf`: the shape predicates `SamplerShape`, `LeafShape` (a leaf of length at most 514). `prodN_starts`: `AdvReads tape C H Q_H`. `single_pass_KS_Z`: `hq`, `hz`. `mean_freshKS_N_Z`: `AdvBudgetN C Q_H`. `RR_end_N_composed_Z`: `viewBudget`, `advBudget`, `RefBudget C D Q W`. `RR_end_N_comp_Z`: `viewBudget`, `advBudget`, `hcomp`. Nothing constrains what the adversary submits or queries; `AdvBudgetN` and `hcomp` are the read-count and compression-call budgets of rounds 203 and 214.

## Receipts

`RR-LEAN-ROUND215-RECEIPTS.json`; search path `RR-LEAN-ROUND215-LEAN-PATH.txt`. Cited attempts, each exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.7 GiB: `rr-r215-Dead-f1`, `rr-r215-Count-f1`, `rr-r215-Ks-f1` (emit) and `rr-r215-End-f1` (check); `rr-r215-Obj214-e1` produced the object of the unchanged round 214 source (sha256 `59bd8144...`), whose earlier receipt was a check only. `#print axioms` of every new theorem: `[propext, Classical.choice, Quot.sound]` or a subset of it. Development attempts (`rr-r215-Dead-a1` to `a6`, `e1`; `rr-r215-Count-a1` to `a3`, `e1`; `rr-r215-Ks-a1`, `a2`, `e1`; `rr-r215-End-a1`, `a2`) are not cited. Reused, not recompiled: every import.

## Obligation list after round 215

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls: `RR_end_N_comp_Z` (FreshKS term `ksEpsZ`), relative to `viewBudget`, `AdvBudgetN` and `hcomp`; open: realisation of root vectors; the FreshKS term still charges `capMax` for each of the 262,143 honest tree-node reads per call.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. FreshKS term for `N` calls: sampler and leaf reads removed from the charge (`mean_freshKS_N_Z`); open: node reads, chain and challenge reads.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
