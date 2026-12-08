# Redirect resistance for the page function (wallet, kLive = 7)

Status: closed pending the release rebuild.

The redirect lane's audit of the final statement (record RR-HOSTILE-AUDIT-4) found no invalidating
flaw and requires these scope statements:

- On any error or abort the adversary sees one opaque failure, and on success it sees the proof
  and the selected account index, so the attempt index is visible.
- Randomness failures, store availability and the per-call upload are fixed before the draw, so
  adaptive fault injection is not covered.
- The witness term is for the derived campaign at budget work + 1526·calls and is not bounded
  numerically in Lean.

The audit record is `history/audits/redirect-page-4/RR-HOSTILE-AUDIT-4-RECORD.md`. It was written
against the lane's revision `9c618a9fc03`, before two of its smaller findings were acted on. Finding
F6 (a raised `maxHeartbeats` limit in four `AspisRRPfMass` files) is repaired: the limit is removed
and the files compile at Lean's default. Finding F4 asked for one theorem that joins the headline
and the numeric bound: that theorem is `redirect_resistance_wallet7_contract` in
`AspisRRPageOut3Contract.lean`, and it keeps "at least one honest call" as a stated condition.

This folder holds 85 Lean modules and one record file, carried unchanged from the
redirect-resistance lane (branch `aspis/rr-rehome-20261207`, final tip `0c1c485b23f`; the first
carry was at `9c618a9fc03`). The modules are the 82 of the lane's clean pass (`clean1-001` to
`clean1-082`, in `RR3-PAGEOUT-RECORD.md`), the object-level audit module
`AspisRRPageOut3ReleaseAudit`, and two leaf modules that were added to the lane's branch after
the clean pass and were not part of it: `AspisRRPageOut3ContractShape` and
`AspisRRPageOut3Contract`. Between the two tips, five modules changed: `AspisRRPfMassCoin`,
`AspisRRPfMassTop`, `AspisRRPfMassCall` and `AspisRRPfMassBound` each lost one line (a file-wide
`set_option maxHeartbeats 800000`), and the comment above `walletTotalError7_zero_ws_le` in
`AspisRRPageOut3Final7Num` was corrected; `AspisRRPageOut3Contract` is new. The file bytes equal the source commit; the sha256 of every
file is in `build/proofs/selection/SELECTION-QUICK-REDIRECT-PAGE.tsv`. Nothing in this folder
was edited on the way in. `RR3-PAGEOUT-RECORD.md` is the lane's own record of the work; it is
the lane's account, and the receipts of the carry into this tree are in
`docs/privacy/RRCARRY-RESULT.md`.

## What the three headline theorems state

The theorems are in `AspisRRPageOut3Final7.lean`, namespace `AspisRRPageOut3Final7`:
`redirect_resistance_wallet7_table`, `redirect_resistance_wallet7_compiled` and
`redirect_resistance_wallet7_averaged_public_aux`.

`redirect_resistance_wallet7_table` is about a campaign against the real wallet function
(`Fwallet`, with the store, the random-number supply and the compiled payment rows as
arguments) that runs a bounded number of calls on an upload law. Let `b` be the attacker's
budget (`work`, `submissions`, `calls`). The theorem says that the probability of the redirect
event (`IdxRedirectContract`) is at most the sum of three terms:

1. `walletExplicitError7 b m initLen seenCard`, an explicit rational function of the budget,
   the number of compiled rows `m`, the number of stored nonces `initLen` and the size of the
   seen set `seenCard`;
2. a programming-failure term, `35 * b.calls * capMax * pfMass (pageOutBudget b)`;
3. a separate witness term: the permutation mean of the advantage of an adversary that is
   built explicitly from the attack and that tries to find a valid spend witness
   (`witnessAdvantageAnyX`, with `witnessAdversaryFirst`).

The range conditions are explicit hypotheses: `b.work + 1526 * b.calls <= 2^100`
(`hw`), `b.submissions <= 2^100` (`hs`) and `b.calls <= 2^20` (`hc`), together with
`(seen s0).card <= 2^80` (`hseen0`). The other hypotheses are listed below.
`redirect_resistance_wallet7_compiled` and `redirect_resistance_wallet7_averaged_public_aux`
are the same statement for the compiled payment and for the averaged public-auxiliary
setting; their binder lists are in the Lean source.

The theorem takes 93 binders in all. 37 are data and carriers (types `S`, `UA`, `W`, the
schedule, store, budget, campaign and so on). The 56 others are hypotheses:

`distinct wc hseen0 harrayMap contents_exact reserve72 hco htz hrange hpair sortTotal sortAdopted dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr hclone hopt64 hunwrap guard2 hRevSpec row32 row64 hasref32 hAlloc57 halloc havail8 hA_avail haw hae returned htg hg4 havBelow havFail hinitEmpty hok ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone hrowsTag hearly hsuff hw hs hc hA hdom`

(`tools/pinrep/rrcarry_binders.py <file> <theorem>` prints this list from the Lean source.) Many of these are
rows about the translated Rust library and the allocator; the three axiom audits of the
headline theorems list 62 translated-Rust library and host functions beyond the three standard
axioms, and these are assumptions about the Rust standard library and the Solana crates, not
proved here. Whether each hypothesis holds for the frozen release artifacts is not shown by
this folder.

## What is proved numerically

`AspisRRPageOut3Final7Num.lean` bounds the first two terms (the witness term is not in it):

- `pfMass_pageOutBudget_le_two_pow_neg52`: under `hw`, `hs`, `hc`, the programming-failure
  mass `pfMass (pageOutBudget b)` is at most 2^-52.
- `walletTotalError7_zero_ws_le`: at `work = 0`, `submissions = 0` and `1 <= calls <= 2^20`,
  with `m <= 2^20`, `initLen <= 2^32` and `seenCard <= 2^80`, the sum of the first two terms
  (`walletTotalError7`) is at most 96/100 * calls / 2^100, that is, at most 96/100 of 2^-100
  per call. (The comment above that theorem said 95/100 at the first carry; the statement
  said 96/100, and the lane corrected the comment.)
- `walletTotalError7_001_le_two_pow_neg100`: at one call, `walletTotalError7` is at most 2^-100.
- `walletTotalError7_002p20_le`: at 2^20 calls, `walletTotalError7` is at most (96/100) / 2^80.

These four are numbers at zero attacker work and zero submissions only.

## The bound over the whole range

`AspisRRPageOut3ContractShape.lean` (imports only `AspisRRPageOut3Final7Num`) proves, for every
budget `b` with `b.work + 1526 * b.calls <= 2^100`, `b.submissions <= 2^100` and
`1 <= b.calls <= 2^20`, and for `m <= 2^20`, `initLen <= 2^32`, `seenCard <= 2^80`:

- `walletTotalError7_linear_bound`: `walletTotalError7 b m initLen seenCard <=
  (28555/10^6 * work + 301858/10^6 * submissions + 950113/10^6 * calls) / 2^100`.
- `walletTotalError7_contract_shape`: `walletTotalError7 b m initLen seenCard <=
  (work + submissions + calls) / 2^100`.

`walletTotalError7` (defined in `AspisRRPageOut3Final7Num.lean`, line 42) is
`walletExplicitError7 b m initLen seenCard + 35 * calls * capMax * pfMass (pageOutBudget b)`:
the headline's first two terms. It does not contain the witness term.

## The composed statement

`AspisRRPageOut3Contract.lean` (namespace `AspisRRPageOut3Contract`, imports
`AspisRRPageOut3Final7` and `AspisRRPageOut3ContractShape`) states the headline and the bound
over the whole range as one theorem. The three theorems are
`redirect_resistance_wallet7_contract` (line 79), `redirect_resistance_wallet7_contract_compiled`
(line 216) and `redirect_resistance_wallet7_contract_averaged_public_aux` (line 348), the
counterparts of the three headlines. Each has the hypotheses of its headline and three more,
all in `Nat`:

- `hm_len : schedule.length <= 2 ^ 20` (in the averaged theorem: `(sched i).length <= 2 ^ 20`
  for every `i` in the support of `Phi`);
- `hinit_sim : simInitial.nonces.length <= 2 ^ 32`;
- `hc1 : 1 <= b.calls`.

So "at least one honest call" is a stated condition. The headline's `hseen0 :
(seen s0).card <= 2 ^ 80` and `hinitEmpty : initial.nonces = []` were already hypotheses, and the
proof passes `initial.nonces.length + simInitial.nonces.length` (which is
`simInitial.nonces.length` by `hinitEmpty`) to `walletTotalError7_contract_shape`. The bound is
over `initial.nonces.length + simInitial.nonces.length`, not a separate hypothesis on each.

The conclusion replaces the first two terms of the headline by the contract-shape bound. In
the first theorem it reads:

```
lawPage.mass (fun d => IdxRedirectContract realSourceParser ...) ≤
  ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
  permMean (fun s : Equiv.Perm State => ... witnessAdvantageAnyX ...)
```

that is, the redirect probability is at most (work + submissions + calls) / 2^100 plus the same
witness term as in the headline (the permutation mean of `witnessAdvantageAnyX`, unchanged). The
proof applies the headline and then `walletTotalError7_contract_shape`; in the averaged case it
also uses `tableLawExp_add_const`, `tableLawExp_mono` and `expectation_const`. The hypotheses of
the headline, listed above, remain; the 62 translated-Rust library and host functions in the
axiom audit are the same set as for the headlines.

What `simInitial` is: `RR3-PAGEOUT-RECORD.md` (section "compose1") says it is the simulator's
starting store, the `simInitial` argument of `MultiRpl.provider` and `MultiTable.provider`, as
opposed to `initial`, the real store. It says the theorem's instantiator chooses it as a
universally quantified argument and the adversary neither sees nor chooses it, so the bound
`hinit_sim` restricts only the proof's own choice; the record adds that it did not re-check the
privacy lane's use of the simulator store.

## What is not proved

(a) The witness term is the chance that an adversary built explicitly from the attack finds a
valid spend witness. It is small if the spend relation is hard to satisfy without a witness,
and it is not bounded numerically in Lean. The redirect probability is therefore bounded by
(work + submissions + calls) / 2^100 plus this term, and the sum is not a number yet. This
folder does not state a number of bits for the page function.

(b) Whether the hypotheses of the three theorems hold for the frozen release artifacts is not
shown by this folder.

The axiom audit, the environment check and the compile receipts for this carry are in
`docs/privacy/RRCARRY-RESULT.md`. The tables are `SELECTION-QUICK-REDIRECT-PAGE.tsv` and
`HEADLINES-REDIRECT-PAGE.tsv` in `build/proofs/selection/`. These modules are built in the
quick environment.

Superseded wording: an earlier draft of this README listed the bound over the whole range as
not proved, and a later one listed the composition of the headline with that bound as not
proved; `AspisRRPageOut3ContractShape` proves the bound for `walletTotalError7` and
`AspisRRPageOut3Contract` composes it with the headline, as stated above. The second carry
(final tip `0c1c485b23f`) is recorded in `docs/privacy/RRCARRY-RESULT.md`.
