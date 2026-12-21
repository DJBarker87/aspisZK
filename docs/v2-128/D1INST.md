# Which D1 payments can settle together?

The two [PIN-4 candidate proofs](pin4/pin4-fixtures.tsv) spend the same note. I proved in Lean that the pool cannot settle both offers in any order. I also proved that a prior settlement of the transfer excludes the withdrawal. The requested instance of [`V2Model.secureD1Adaptive`](d1sound/Adaptive.lean) therefore cannot exist with these fixtures as the two spends.

## The two frozen statements

The [fixture builder](v2_record_fixture.rs#L654-L747) samples the spending key and input salt before choosing the payment. The [candidate harness](pin4/patch_harnesses_pin4.py) derives the output salts from the nullifier state. Both runs start from pair zero in lane 3 and append at index 5 in lane 0.

| Field | Transfer | Withdrawal |
| --- | ---: | ---: |
| Input | 1,000 | 1,000 |
| Payment | 600 | 700 |
| Fee | 37 | 37 |
| Change | 363 | 263 |
| Input salt, first word | 1,611,721,312 | 1,611,721,312 |
| Change salt, first word | 1,850,774,615 | 1,850,774,615 |
| Change owner, first word | 957,342,240 | 76,746,791 |

I proved equality of all ten public nullifier words and recovered the same key and salt from the two normalised traces. Each trace satisfies the D1 payment equations and each extracted entry satisfies the spend relation. The withdrawal input salt differs from the transfer change salt. The wallet owner digest starts with 1,142,964,648, so neither change note returns to the spending account. At the deposit position the pool derives a salt beginning with 375,784,727. Neither trace opens a deposit with that salt.

In the adaptive model the pool records settled offer indices as right summands in [`Pool.slots`](redirect3/Ledger.lean#L93-L100). These entries correspond to the earlier `acceptedSpends` list. The pool requires distinct nullifiers across the whole list, including prior spends. Equality of two settled serials forces equality of the corresponding slots. A single slot cannot have both payment variants. I proved the [marker argument](d1inst/Markers.lean), [the contradictions for the frozen offers](d1inst/Frozen.lean) and [failure of the deposit opening required by the wallet](d1inst/Audit.lean). These conclusions hold independently of verifier replay. They leave open non-vacuity for other histories.

## Privacy and the sentinel

I proved the [joint privacy inequality](d1inst/Privacy.lean) for a fixed test key and a dialogue over the two valid requests. In the concrete example the client queries the oracle once, chooses the payment from the parity of the reply and records the public payment, recipient disclosure and prover result. The bound is `pin3PrivacyBound 1 1 0 0` in the D1 specialisation. The public statements include the change commitment and, for a transfer, the recipient commitment. I proved the [D1 equation for the disclosed recipient salt](d1inst/Opening.lean). In the real experiment I sampled the oracle table and prover seeds independently. In the simulated experiment the simulator receives the same public statements. For transfer, the model discloses the recipient owner, amount, asset and salt. The unused destination field has no transfer encoding.

For each fixture I also proved running privacy for a client that asks the captured verifier queries in order before a single payment request, with 1,242 queries for withdrawal and 1,272 for transfer. The oracle replies vary in this experiment. The separate wire checks establish format, public validation, the order of the recorded reads and the initial hash input. In Lean, acceptance remains equivalent to the ordered replay proposition for each offer. Constructing the producer schedule, coin reads and accepted opening checks remains open.

The account law in the privacy example is a point mass. The [meter](redirect3/Pin.lean#L109-L115) requires uniform keys for the composed result, so every key has positive mass. The [wallet](redirect3/Pin.lean#L21-L33) requires a successful witness for every key and request. I proved that a zero change sentinel at any index precludes this wallet, and that one constant opening cannot serve all keys. The frozen withdrawal and transfer pass the sentinel checks at the test key. For a withdrawal, two independent uniform sentinel words would give a zero with probability 1 − (1 − 1/p)², approximately 2/p for p = 2³¹ − 1. This estimate assumes uniformity and independence. I did not prove a frequency or exhibit a failing key for the fixed permutation.

## A separate single-account ledger

In a separate model example I constructed [two D1 spends](d1inst/Ledger.lean) with the same test key and asset 77. The pool derives the deposit salt at lane 3, pair zero. The transfer pays 600 from 1,000, charges 37 and returns 363 to the same owner in the second slot of the pair in lane 5. The withdrawal spends the 363, pays 300, charges 37 and returns 26. The two nullifiers start with 1,762,833,205 and 1,530,311,991. I checked the commitment equalities across both spends, the path equations with symbolic anchor roots, the sentinels, the D1 salt equations and ledger validity.

The [registry](d1inst/Registry.lean) contains the deposit and both change notes. For this ledger I proved both directions of the registry condition. Every listed origin has a matching owner and salt, and every created note owned by the account appears in the registry. The recipient has a different owner. The ledger has two spend entries. A complete adaptive registry would have to satisfy both conditions on every successful recovery tape. I have yet to construct native proofs and accepted offer indices for the separate ledger.

## Proposed statement

Keep both frozen proofs as independent verifier cases. For the composed example require one account, two successful requests and two settled offer indices in order on a supported run of a linked fixture. Require the transfer to spend the authenticated deposit and the withdrawal to open the transfer change with the same key, value, asset and derived salt. Publish both statements with their derived-salt commitments. Verify and settle each payment in one transaction after staging.

Keep the original key law and allow a visible refusal before proving when a required sentinel vanishes. Require honest data and the opening equality on successful branches. Include the same refusal and public history in the simulation. I proved [the common refusal rule](d1inst/Guard.lean) for a guard before a campaign. An adaptive failure after a payment still needs a proof for the observed prefix. Conditioning the entire experiment on good keys would require a new key-law and probability argument.

The [imported routing definition](unlink/Campaign.lean#L26-L38) indexes both spend rows and accounts by the account count and assigns accounts injectively. I proved that [a single row can only start from a public salt](d1inst/Routing.lean). Separate spend and account indices as in `unlink/Campaign.lean` on UNLINK2 (ab5bbb9d393), with a map from two spends to one account. Reprove the projected law and work bound for the revised ideal game. The present ideal hypothesis compares key and candidate prefixes, so the routing restriction alone does not prove inconsistency of all possible projected laws.

Target not yet established. The remaining obligations include a linked accepted replay, a wallet with explicit aborts, the adaptive registry and work records, and the single-key ideal law with justified collision and binding bounds. The SHA-256 birthday term, correspondence to the compiled programs and the verification and settlement cost for the linked case remain open for the objective of more than 128 classical bits without grinding within 1,300,000 CU.

## Measurements and reproduction

I ran the unchanged release fixture binary under [GDB](d1inst/capture.gdb) in a new build workspace. The native verifier accepted both 65,372-byte proofs on attempt zero and rejected 672 of 672 mutations per case. The [native measurements](d1inst/native.txt) include the debugger. The two runs exited zero in 6.12 and 6.08 seconds with peak RSS of 42,404 and 42,884 KiB respectively and zero swaps. I made no new LiteSVM measurement.

| Proof | SHA-256 |
| --- | --- |
| [Withdrawal](d1inst/withdrawal.proof) | `c22a6f19235bf312bda2959573bc6eb48c255593a2fe83f201c7494d4dedf734` |
| [Transfer](d1inst/transfer.proof) | `e0d9cd607778af282426f0e37842780fdb65f682f42664d3b4f0571ec5faebad` |

The [capture check](d1inst/capture.py) recomputes the SHA-256 requests and Merkle roots outside Lean. Each synthetic trace contains 27 columns of 1,024 little-endian 32-bit words. Each request starts with a little-endian 16-bit length. I checked 114 enabled links on withdrawal and 120 on transfer out of 141. I specialised the MODEL4 proof templates to D1 and split each permutation into 16 steps of at most two rounds. The transfer reuses certificates for unchanged blocks.

With Lean 4.36.0-rc2 and the cached [D1SOUND](D1SOUND.md) dependencies, all 93 [focused targets](d1inst/checks.tsv) exited zero. I measured 535.58 seconds summed over one successful compile per target, peak individual RSS 5,072,100 KiB and zero swaps. All 138 [axiom reports](d1inst/axioms.tsv) contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. The [source revision and hashes](d1inst/results.txt) identify the checked sources.

Two earlier checks reached the Lean memory limit. An attempt to expand the opening across 40 cases produced ambiguous names and failed at 7,168,680 KiB after 22.77 seconds. I separated privacy from opening and applied the generic opening theorem to certified absorb cells. Comparing the full derived salt directly failed at 7,168,656 KiB after 20.02 seconds. I isolated the first word and proved the squeeze equality symbolically. The final opening and fixture checks took 1.93 and 2.19 seconds under the original cap.

From `docs/v2-128`, generate the sources in a fresh Linux Lake workspace with its `lib` first on `LEAN_PATH`, followed by the focused D1SOUND library and its dependencies. Set `WORK` to the workspace. I ran `bash docs/v2-128/pin_check4.sh .` from the repository root before starting. All 35 checks passed.

```sh
set -eu
python3 -B d1inst/capture.py
python3 -B d1inst/stage.py "$WORK/src"
python3 -B d1inst/stage.py "$WORK/src" --check
cp d1sound/one.sh "$WORK/one.sh"
(
  cd "$WORK"
  tail -n +2 src/selection.tsv | cut -f1 | tr . / |
  while read -r target; do bash one.sh "$target"; done
)
python3 -B d1inst/receipts.py "$WORK/logs" ee1ef43da6569e8adc42c3e37d58a7c64e978983
```

Each compiler invocation runs in a separate user scope with a 6 GiB high threshold, an 8 GiB maximum and zero swap allowance. For a fresh native capture, copy the matching binary and debugger script into a separate directory and run the following commands there.

```sh
for c in withdrawal transfer; do
  systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    /usr/bin/time -f 'STATS %x %e %M %W' env CASE="$c" \
    gdb -q -nx -batch -x capture.gdb ./v2_record_fixture
done
```
