# Salt uniqueness and privacy when a wallet spends its change

In one fresh pool, a repeated salt anywhere in a valid extracted ledger gives a collision in the family of salt functions. I proved the reduction for [V2-PIN-3](V2-PIN-3.md) and for the [D1 candidate](SALT-OPTIONS.md). The probability bound for two distinct notes with the same owner and salt requires only the salt collision assumption. The nullifier collision assumption enters when two notes have the same nullifier.

For D1 I also bounded the probability that a recipient recovers the salt of a change note chosen after observing a chain of transfers. I modelled Poseidon2 by a single uniform permutation of 24 words over the field of order p = 2³¹ − 1. The observer may query the permutation in both directions and receive every transfer in the chain. Even after disclosing the first four words of each change salt, the bound for guessing the remaining six words is

    Pr[recovery] ≤ min(1, (2mq + 2m² + 1) / p⁶).

Here m = 6n counts private permutation calls for n transfers. The public log has at most q entries, including queries that the wallet or pool makes on public data. The bound includes guesses of earlier change salts after the wallet has spent the corresponding notes.

## Salt uniqueness in an accepted ledger

I use the [campaign ledger](model/NoDuplicateNotes.lean) with the public payment and an extracted witness for each accepted spend. The pool must enforce distinct accepted nullifiers and distinct authenticated deposit positions. The wallet can choose the owners. An output of a withdrawal is change, and a transfer creates both a recipient note and change.

For each created note I recover a tagged input from the ledger. For a deposit the input is the lane and leaf index. For a spend the input is the role, the spending key and the spent salt. If two spending events supplied the same key and salt, the public nullifiers would coincide by determinism. The role distinguishes the two outputs of a transfer even when their salts happen to agree.

For AS2D v2 the pool checks the expected index against the next index in the chosen lane. The model starts with the authenticated position. The lane is below 8 and the index is below 2²⁰, so both integers embed injectively into the field. The pool absorbs the lane and index into words 0 and 1, sets words 14 and 15 to 0x41530006 and 2, and returns words 0 through 9 after one permutation. The deposit domain differs from the owner, nullifier, commitment, Merkle and D1 tags. I include deposit pairs and deposit versus spend pairs in the collision game because distinct inputs can agree after projection.

The [generic profile](fgred/Ledger.lean) takes a function of the role, key and spent salt. With the additive offset I proved equality to the existing PIN-3 profile. For D1 the wallet adds 0x41530007 or 0x41530008 to word zero of the final nullifier state, permutes each resulting state and reads words 10 to 13 followed by 0 to 5. Different tags distinguish the full inputs. D1 can have a collision between the two projections within a transfer, so I included this case in SaltFamilyCR_24. The earlier unconditional separation field in the PIN-3 specification would exclude precisely this case.

The [reduction](fgred/Reduction.lean) searches all ordered pairs of stored notes for equal salts and distinct origins. It reads the two source records and returns their tagged inputs. Searching stored fields needs no further primitive calls once the ledger has been materialised. For a claim of equal nullifiers the claimant supplies two notes and their openings. Equal nullifier inputs imply a repeated salt. Unequal inputs with equal nullifiers give a witness for NullifierHashCR_24.

## Work and probability

I followed [WORK.md](WORK.md). Each width-24 permutation and raw SHA-256 compression costs one unit. A SHA-256 request of b bytes costs 1 + floor((b + 8)/64). Q includes preprocessing, repeats, retries, rejected prefixes and verifier and pool calls during verification and settlement in one transaction. The additional allowance u covers all other calls by each reduction, including setup, simulation, history, extraction and ledger construction. The receipt must account for every path. I give no credit for grinding.

Let S(t) and N(t) bound success in the two collision games after t units, with S specific to the salt function. Each reduction checks its final pair. Two deposit evaluations cost two permutations in total. Each spend evaluation costs two for PIN-3 or three for D1, so I reserve c = 4 or 6 respectively. Two nullifier evaluations cost four. I proved the following bounds for any campaign law with the required execution records.

    Pr[valid ledger and any repeated (owner, salt)] ≤ S(Q + u + c)
    Pr[valid ledger and (any such repeat or a successful nullifier claim)]
        ≤ min(1, S(Q + u + c) + N(Q + u + 4)).

The first event ranges over the entire ledger. The second includes a supplied nullifier claim. Neither bound needs independence or a multiplier for the number of pairs. An application to raw acceptance must also charge failure to recover a valid ledger. The collision curves and the correspondence between execution records and actual primitive calls remain hypotheses. For example, the linear hypothesis in WORK.md sets each curve to min(1, t/2¹²⁸). I have assigned no numerical curve to the fixed permutation for D1.

## Spending change

The [chain game](fgred/Chain.lean) starts at a public AS2D position. Each transfer spends the previous change under a fresh key. I sample the first six words of every key independently and uniformly. The last four may be fixed and public. I fix the last change owner in advance. The observer knows the owner digests, nullifiers, change commitments, recipient salts and four leading words of every change salt. I disclose eighteen words from each private permutation reply, which includes additional internal words beyond the public digests. The observer may know the amounts. In particular, a recipient may compute the recipient commitment and use the result in later queries.

The client can choose amounts using earlier replies. The observer can choose successive forward and inverse requests from the replies so far, stop on any branch and select the target and the guess last. All other public data must be computable from the disclosed words, independent coins and recorded queries. In particular this covers public history derived from commitments. The [explicit query tree](fgred/Dialog.lean) checks that replaying its log gives the same decisions. The more general client requires the same property and chronological choices of amounts. The [lane identities](fgred/Slots.lean) connect both squeezes to the packed digest and the next nullifier input.

For each transfer the six private calls are the owner hash, two nullifier blocks, the two squeezes and the second block of the change commitment. The first block of that commitment depends only on the owner and the four disclosed salt words. In the general game a budget Q + u therefore permits q = Q + u − 6n public calls. In the explicit query tree I account separately for the deposit salt, the n first blocks and the 6n private calls. With Q + u left for the dialogue and its other receipts, q = Q + u + 1 + n and total work is at most Q + u + 1 + 7n. SHA work and other calls in the receipts reduce the available query count. The bounds allow the full reservation.

### Counting possible histories

I first fix the visible words and a transcript of public queries and replies. For each private reply I reserve six hidden words, either words 0 to 5 for the change squeeze or capacity words 14 to 19 otherwise. Together with the secret key prefixes these form a vector of independent coordinates in the counting argument.

Fix all coordinates except one. Equality between a private endpoint and a public endpoint fixes at most one value of a suitable coordinate. The same reasoning applies between private rows, except that the owner and first nullifier block share a key and the two squeezes share a capacity. In both cases distinct tags exclude equality. The [coordinate count](fgred/Counting.lean) therefore charges at most 2mq comparisons with public rows, 2m² comparisons within private rows and one final guess. In [the D1 instance](fgred/Privacy.lean) I proved these properties for the actual positions of the six-word groups.

For each remaining assignment all prescribed private input and output words are distinct on their respective sides and avoid the public table. I proved by [renaming permutation replies](fgred/Capacity.lean) that at least a fraction 1/p<sup>24m</sup> of the public table's completions realise the prescribed pairs. This count permits repeated public queries. I then summed over [adaptive transcripts](fgred/Game.lean). Chronology implies that a permutation and the wallet keys determine at most one consistent history, so successful completions of distinct assignments never count twice. I counted any sample without a consistent history as a privacy failure. The final inequality is over uniform permutations and keys, without conditioning on collision avoidance or successful settlement.

**Proved example.** A wallet deposits three units, transfers one unit twice and pays zero fees. The recipient computes the deposit and both recipient commitments and makes an inverse query before selecting a target. There are 12 private calls and 10 public calls, giving 529/p⁶. This example counts the note operations in the game. For a larger illustrative budget of n = 2²⁰ and Q + u = 2⁹⁶ in the explicit query tree, the calculated bound is about 2<sup>−66.415</sup>. Both figures concern salt recovery.

## Remaining obligations

Target not yet established. The [documented PIN-3 recipient disclosure](SALT-OPTIONS.md) precludes the D1 recipient guarantee for the offset design. The D1 result concerns exact salt recovery in the ideal permutation model. Hiding change values, unlinkability, key compromise, proof transcripts, encrypted delivery, aborts and retries require separate arguments or a simulation of their observations. The chain result is independent of the existing static redirect theorem. We still need to connect the adaptive client to the complete wallet and pool execution, prove the extraction and work premises on the pinned code, justify the fixed Poseidon2 assumptions and address SHA-256 birthday saturation. The objective remains more than 128 bits of classical security without grinding within 1,300,000 CU after staging, including settlement in the same transaction.

## Where this comes from

On branch `v2-128-fgred` the Lean sources through `221435e667c` refer to the [PIN-3 model selection](replay/SELECTION-MODEL4.tsv). The principal results are `V2Model.FG.joint` and `V2Model.FG.Chain.d1Privacy`. D1 follows the [design specification](SALT-OPTIONS.md) and has no new implementation pin here.

**Measured.** I compiled the nine files individually with Lean 4.36.0-rc2 against cached dependencies. The [receipts](fgred/checks.tsv) total 24.62 seconds with peak RSS 4,740,260 KiB and zero reported swaps. All [41 axiom reports](fgred/axioms.tsv) contain only standard axioms. Two earlier attempts to compile the cardinality calculation in Privacy.lean reached the internal Lean memory limit at 7,168,648 and 7,168,544 KiB. I replaced concrete field and function-space reductions with symbolic cardinality identities and explicit equality instances. The final compile used 4,726,220 KiB under the original cap.

From `docs/v2-128` check the manifests and the recorded results with

```sh
python3 -B replay/build_manifest.py --check
shasum -a 256 -c fgred/manifest.sha256
python3 -B fgred/audit.py
```

For a focused replay on BUILD_HOST, stage the directory as `src/fgred` in a fresh Lake workspace with the pinned dependency cache on LEAN_PATH. Run the following command there. Each target receives its own 6 GiB high, 8 GiB maximum and zero swap scope.

```sh
bash src/fgred/check.sh Ledger Reduction Capacity Counting Game Chain Privacy Dialog Slots
```

Compare the resulting logs with the reports by passing the log directory to `python3 -B fgred/audit.py --logs` in the source checkout.
