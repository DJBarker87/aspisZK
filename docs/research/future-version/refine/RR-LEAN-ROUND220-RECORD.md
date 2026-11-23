Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT established. Round 217's `RR_end_N_comp_F` remains the strongest proved terminal-arm statement. This round delivers part of item 1 (byte-level and chain-level cross-phase binding, and the link from `binaryCollision` to `Coll`) and stops there. Items 2 and 3 are not delivered, and `RR_end_N_comp_G` is not stated. `ProverFirstPaid` is neither proved nor refuted. Status: target not yet established.

# Round 220

Two new modules in `lean/refine/`: `AspisRR220Bytes.lean`, `AspisRR220Cross.lean`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was merged before compiling.

## Where the round stopped

Item 1, delivered: the link from `binaryCollision` to `Coll`; cross-phase byte equality of the producing inputs; cross-phase chain binding and its form for two reads of one address. Item 1, NOT delivered: the forged transcript's row frames as `ChainAt` chains of the charged trace. The forged first cell of row `n` is `firstCell (chainR33 ...)`, the first read of `UnifiedSampler.samp` on a duplex address, whose state is the answer of the previous row's last read; relating that sampler program, row by row, to `producingInput` phases of the log of `chargedM` needs a structural theorem about the verifier rows' reads that is not in the earlier rounds. Item 2 (classification of honest-origin first reads; `ProverFirstPaid` under `NodeTagSeparated` and outside `Coll`) and item 3 (`RR_end_N_comp_G`, sizes) were not started beyond the finding below.

## Finding: the cross-phase obligation needs a second excluded event

Round 219's `chain_binding_root` compares chains of the same phase. For a start `a` read first by an honest call and later as a forged frame, the two frames may sit at different phases, and `Coll` does not cover every such pair. `producing_cross` (below) shows that, apart from equal phases, the only coincidences of two producing inputs are (i) two advance frames with the same state, and (ii) the reseed frame (phase 55) or the initial frame against an absorb frame, where the leading 32 bytes of the first are the state `bytes` of the second. Case (i) reduces to earlier phases and is handled by induction. Case (ii) is covered by `Coll` only when the reseed or initial frame is read BEFORE the state it contains is produced (the `fixed 0` target of the all-address event); if it is read after, it is not `Coll`. It then says that an oracle answer begins with the 27 domain bytes shared by the two domain separators. That event, `DomainPrefixAnswer`, is about answers only; it constrains nothing the adversary submits or queries. `ProverFirstPaid` for the real prover therefore cannot be derived from `Coll`, the budgets and `NodeTagSeparated` alone by this route; the corrected form carries `not DomainPrefixAnswer`, whose probability bound is not proved here. No counterexample to `ProverFirstPaid` was compiled (it is a statement about the real prover); this is a statement of what the proof route needs, not a refutation.

## Theorems

`AspisRR220Bytes.lean`:
* `binaryCollision_coll`, `coll_binaryCollision`: `binaryCollision Q run` and `Coll SelectedTranscriptParams.params.iv Q run` are the same proposition (definitional). This closes the link named in round 219.
* `producing_adv`, `producing_abs`, `producing_one`, `producing_reseed`: the producing input of an advance, absorb, row-zero, reseed phase. `IsAdv`, `IsAbs`, `rowOf`, `phase_kind` classify phases `1 <= n`.
* `advance_length`, `rowZero_length`, `reseed_length`, `absorb_length`, `absorb_label`, `rowZero_label`, `label_inj`, `rowOf_inj`, `advance_state`: byte facts used by the classification.
* `producing_cross`: for phases `1 <= n, m <= 88`, equal producing inputs `producingInput x c1 p n s = producingInput y c2 q m t` give `n = m`, or both advance frames with `s = t`, or `n = 55` with `m` an absorb phase and `(producingInput x c1 p 55 s).take 32 = bytes t` (or the symmetric case). No collision hypothesis.
* `DomainState`, `DomainPrefixAnswer`, `reseed_domain`, `start_cross`: a state with leading 27 bytes equal to the shared domain prefix; some answer of the log is such a state; the reseed frame's and the initial frame's coincidence with an absorb frame yields a `DomainState`.

`AspisRR220Cross.lean`:
* `chain_state_read`: the state of a `ChainAt` chain is the answer of a read of the log.
* `chain_binding_cross`: two chains of one consistent log (`L = v.1`, `R = v.1`) at phases `n, m <= 64` with equal states give: `n = m`, equal public bytes, equal first roots, equal tags from row 55; or `Coll`; or `DomainPrefixAnswer v.1`. Round 219's `chain_binding_root` is the same-phase case without the third alternative.
* `frame_binding`: two chains read the same address as their frames of phases `n+1` and `m+1` (`n+1, m+1 <= 64`); the conclusion of `chain_binding_cross` for the extended chains.

What these establish: model-level facts about the byte grammar and the existing `ChainAt` interface. What they do not: nothing about the forged proof's frames, the honest prover's reads, the decoder `decFinal`, or the mass of `DomainPrefixAnswer`. Phases above 64 (the Q22 and rho rows, `resume32`) are excluded in `chain_binding_cross` as in round 219.

## Sizes (units of 2^-100), conditional

No restated theorem exists. These are round 218's displayed values under the open condition `ProverFirstPaid` for `prodNM` (and, by this round, `not DomainPrefixAnswer`, whose mass is not included): at `n = 1, Q_H = 0`: 0.150 to 0.1507; at `n = 1000, Q_H = 0`: 0.150 to 0.1507; at `n = 1000, Q_H = 2^40`: 3.1133 * 10^10 to 3.1140 * 10^10 (almost all `Q_H * capMax`). Without the condition the proved bound is round 217's `RR_end_N_comp_F`: about 0.314 at `n = 1, Q_H = 0`, about 163.8 at `n = 1000, Q_H = 0`, about 3.11 * 10^10 at `n = 1000, Q_H = 2^40`. These figures are not a theorem of this round. No bit figure.

## What this establishes and what it does not

Established (model level, compiled): the `binaryCollision` to `Coll` link; the cross-phase byte classification; `chain_binding_cross` and `frame_binding`.

Not established: the forged row frames as `ChainAt` chains; the classification of honest-origin first reads; `ProverFirstPaid`; a mass bound for `DomainPrefixAnswer`; `RR_end_N_comp_G`; the real program; any bit figure.

## Hypotheses

`binaryCollision_coll`, `coll_binaryCollision`: none beyond the statement. `producing_cross`, `start_cross`: phase bounds as stated. `chain_binding_cross`, `frame_binding`: consistency of the log with `H`, the first-read budget, `L = v.1 = R`, phase bounds `<= 64`; `NodeTagSeparated` is not used.

## Receipts

`RR-LEAN-ROUND220-RECEIPTS.json`; search path `RR-LEAN-ROUND220-LEAN-PATH.txt`. Cited attempts, each exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.4 to 4.5 GiB, each 3 seconds or less: `rr-r220-Bytes-a7` (compile), `rr-r220-Bytes-a8` (emit, same source); `rr-r220-Cross-a4` (compile). `#print axioms` of every new theorem: `[propext, Classical.choice, Quot.sound]` or a subset. No raised heartbeat, recursion or memory limit and no `set_option` other than `autoImplicit false`. Development attempts not cited: `Bytes-a1` to `a6` and `Cross-a1` to `a3` (a1 compiled the first two lemmas; the others failed on an ambiguous `Byte`, a stuck `GetElem?` instance, a misplaced `start_root` import, and misnamed chain-step variables, each fixed in the next attempt). Reused, not recompiled: every import. `Cross` was not emitted; nothing imports it.

## Obligation list after round 220

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls: `RR_end_N_comp_F`; open: realisation of root vectors; the per-payment term is removed only if `ProverFirstPaid` is proved.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. FreshKS term for `N` calls: `mean_freshKS_N_F`; paid-hit mass `prefixHitAdv_mass_prodN`; `HitInPrefix40Adv` reduced to `ProverFirstPaid`. Open: `ProverFirstPaid` for the real prover, now with the extra excluded event `DomainPrefixAnswer` (its mass bound, about the leading 27 bytes of an answer, is owed); the forged row frames as `ChainAt` chains (new: the structural theorem about the verifier rows' reads); the classification of honest-origin first reads; then the restated FreshKS bound. Closed this round: `binaryCollision` to `Coll`; cross-phase byte equality; cross-phase chain binding for phases up to 64.
14. as after round 191.
15. as after round 196.
