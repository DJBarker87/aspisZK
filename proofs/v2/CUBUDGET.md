# Compute cost of a PIN-6 payment

A signed SPL withdrawal with a fee of 37 used 1,309,537 CU for verification
and settlement in one transaction. I initialised the pool in LiteSVM, made
nine deposits and created a checkpoint before the payments. I used the
ordinary prover and the proof succeeded on the first attempt. With the
same proof and pre-payment state, LiteSVM rejected the transaction at both
1,299,999 and 1,300,000 CU for lack of compute. The master, checkpoint,
lane, page, marker, vault and both destinations retained their previous
state. At a diagnostic limit of 1,400,000 CU the transaction succeeded,
including both token transfers. The [lifecycle results](cubudget/evidence/lifecycle.json)
therefore rule out a uniform bound of 1,300,000 CU for [PIN-6](V2-PIN-6.md).

## Why the mint matters

Solana derives a program address from a list of seeds and a byte called
the bump. For the canonical address the runtime tries bytes in decreasing
order from 255 until the address lies off the curve. The pool master
depends on the mint, and the master is a seed for the vault authority.
The Pool derives the canonical authority before comparing the client's
bump with the result. A correct hint still costs the full search.

For a nonzero SPL withdrawal with a fee, the Pool plans the withdrawal
and the fee separately. Each plan calls the same authority routine.
In Agave 4.2.1 the first attempt costs 1,500 CU and each unsuccessful
attempt costs another 1,500 CU before the next trial. For a successful
search ending at byte b, the two calls together cost 3,000(256 − b) CU.
The runtime tries at most 255 bytes per call, giving an upper bound of
765,000 CU for this component alone.

I enumerated 65,536 simulated mint addresses by writing a little-endian
integer from 0 to 65,535 into the first four bytes of the original mint,
whose bytes all equal 0x42. The smallest authority bump was 241 at 64,114.
I selected the mint before generating any proof. The original mint has
bump 254. The difference in the cost of the two searches is exactly
3,000(254 − 241) = 39,000 CU.

| Signed transaction after staging | Bump 254 | Bump 241 |
|---|---:|---:|
| Lifecycle SPL withdrawal with fee, CU | 1,268,670 | 1,309,537 |
| Highest measured rollover withdrawal with fee and prefunded marker, CU | 1,280,107 | 1,318,917 |

For the lifecycle withdrawal the verifier executed 451 more instructions
and hashed 12 more parents. At 118 CU per parent hash the total increase
was 39,000 + 451 + 12 × 118 = 40,867 CU. For the two rollover maxima
the verifier executed 190 fewer instructions at bump 241 and the hash
counts agreed. The increase was 38,810 CU.

The relevant Pool source in the reconstructed tree is
`programs/aspis-pool/src/pair_forest_w24.rs` lines 1218–1330 and
`vault.rs` lines 60–62, 552 and 619–648. In the Pool ELF the call at
instruction 21944 leads to `sol_try_find_program_address` at 32915.
The runtime loop is in `solana-syscalls-4.2.1/src/lib.rs` lines 884–932.

## Maximum Merkle shape and measured cost

For d distinct leaves at depth h, the number of parents at depth j is at
most min(d, 2ʲ). Summing from j = 0 to h − 1 gives 367 for 21 leaves
at depth 21. For the folded tree the indices are divided by four, so the
depth is effectively 19 with two more parents above the occupied subtree.
The maximum is 327. Exactly d − 1 parents combine two known children,
because each combination reduces the number of live nodes by one.
Every other parent needs a supplied sibling. Increasing d cannot decrease the sibling bound because the
lowest parent level already contributes d. The three maxima are
therefore 347, 347 and 307 siblings, with 1,061 parent hashes. These
maxima can occur together when the 21 five-bit prefixes are distinct and
cover all 16 four-bit prefixes.

The [earlier harness](v2-pin6-evidence/N_worst_cu.log) ran three searches
of 1,500,000 trials and measured eleven cases, several with the same proof.
For each mint I measured every proof passing the rank checks at maximum
capacity in the rollover search. There were [15 for bump 254](cubudget/evidence/rollover.json)
and [14 for bump 241](cubudget/evidence/mint.json). All used a fee of 37,
a page transition from leaf count 127 to 128 and a prefunded marker.
For bump 241 the highest cost occurred at counter 663304 with 522 odd
siblings. At counter 1378040 there were 540 odd siblings and the
transaction cost 77 CU less. The ordinary proof for the same rollover
cost 1,306,445 CU with only 970 parents. The records include the ordered
queries and proof digests. The maximum over these samples is a lower
bound on the worst cost across accepted payments.

## Instruction and syscall accounting

I used LiteSVM 0.16.0 with signature verification enabled, Agave 4.2.1,
`solana-sbpf` 0.21.1 and a 256 KiB heap. I counted one CU per executed
instruction, including calls and exits. The second slot of a 64-bit
immediate adds no instruction. From the recorded jump destinations and
the two pinned text sections I reconstructed the count at each instruction
and checked flow conservation at every branch. I then added the syscall
charges separately. The following breakdown is for counter 663304.

| Component | CU |
|---|---:|
| Verifier instructions | 1,024,273 |
| Verifier SHA-256 | 168,403 |
| Verifier memory operations, seven fixed address derivations, clock, return and heap | 15,550 |
| Pool instructions | 39,490 |
| Pool fixed address derivations, 11 × 1,500 | 16,500 |
| Pool authority searches, 2 × 15 × 1,500 | 45,000 |
| Pool memory, hashing, sysvars, stack height and return data | 2,548 |
| Six calls to other programs, 6 × 946 plus 287 for translation | 5,963 |
| Three System calls, two Token executions and the delivery carrier | 966 |
| Pool, carrier and two Token heaps, 4 × 56 | 224 |
| Total | 1,318,917 |

For SHA-256 I charged 85 per call plus max(10, ⌊n/2⌋) for each slice
of n bytes. Each parent has slices of 34 and 32 bytes. For memory
operations I charged max(10, ⌊n/250⌋). For cross-program calls I
divided instruction bytes, account metadata, account information and
each account's data separately by 250, rounding down. For example the
66,220-byte staged account contributes 264 CU. Each additional 32 KiB
of heap above the first 32 KiB costs 8 CU per sBPF invocation.

The constants are in `solana-program-runtime-4.2.1/src/execution_budget.rs`
lines 20–30 and 200–225. The translation charges are in `src/cpi.rs`
lines 551–575, 930–938 and 1010–1057 of that crate. The return and
hash charges are in `solana-syscalls-4.2.1/src/lib.rs` lines 1926–2000
and 2554–2596. The System charge is in
`solana-system-program-4.2.1/src/system_processor.rs` line 317.

## Where the execution varies

* The verifier reads ten semantic rounds, two folds, six final rounds
  and 21 openings. The sparse selector tables and the inactive rows are
  fixed by the build. Field reduction, carry, equality and zero tests can
  change instruction counts even at fixed dimensions. For example, at
  counter 663304 the verifier executed 9,908 unsigned comparisons with
  2,147,483,646 that skip a single instruction. It took the longer path
  2,178 times. The prover rank checks run off chain.
* For each of three out-of-domain points the verifier tries at most 16
  samples. A rejected base-field parameter costs 149 instructions at
  6081–6230, another 12 in the short return from 15329 and 102 for hashing
  35 bytes. At most 45 extra attempts cost 11,835 CU.
* The query loop at 8664–8734 uses at most eight blocks of eight draws.
  The 21 new indices require 210 comparisons. Each of at most 43
  duplicates can match as late as the twentieth entry, giving at most
  1,070 comparisons. A duplicate costs at most 142 instructions including
  the scan. Relative to 21 fresh draws, five extra blocks each cost 31
  instructions and two hashes of 33 bytes. Six additional completions
  of a full block cost three instructions each and the last full block
  omits one termination test. The extra cost is at most 7,288 CU.
  Across the verifier, including the return binding, at most 1,370
  SHA calls cost at most 174,003 CU.
* Shell sort at 2119–2185 makes 12, 17 and 20 insertions at gaps 9,
  4 and 1. The sum of ⌊i/gap⌋ over the positions i bounds swaps by
  15, 45 and 210 respectively. The harness's `sort_swaps` counts ordinary
  insertion-sort inversions. I recalculated the actual three passes.
  The two original trees share the traversal. At each parent the code
  joins two children or reads a left or right sibling. Only a left
  sibling needs the extra copy. Repeated folded indices require equal
  leaf hashes, with at most 20 repeats. All 63 leaves are hashed.
  The verifier checks unused sibling slots in 8-byte words, at most
  four words per slot in each tree.
* The Pool checks expiry, the payment kind, fee and custody layout,
  account identities, registry format, delivery digest and current page.
  It compares at most 190 pairs of keys among 20 accounts. Genesis and
  rollover require a zeroed page, while an existing page requires a valid
  header and a zero tail. Rollover also authenticates the next address.
  The carrier can contain up to 2,700 bytes. The measured fixtures use
  400 bytes, so the digest of the suffix starting at 208 can cost up to
  1,150 CU more. A program-owned zero marker needs no creation.
  An empty system account needs one call, while a prefunded account
  needs allocation and assignment and may need a rent transfer.
* A transfer without a fee needs no payout. A withdrawal and a nonzero
  fee each add one payout. SOL moves directly between accounts. Each
  legacy SPL payout adds one authority search, one Token call and
  balance checks. The verifier receives seven accounts and returns
  888 bytes. The two registry layouts differ in address checks and
  account lengths. The measured transactions use the immutable deployment
  branch and the LiteSVM Token implementation identified in the script.

The [cost calculation](cubudget/model.py) reproduces all 57
[recorded counts](cubudget/evidence/counts.tsv) exactly, including the
eight published matrix payments, eleven historical search cases and the
eight new lifecycle payments. The two sampler bounds are independent
of the measurements. A static maximum for all arithmetic branches,
both registry layouts and every accepted settlement state remains open.
Any replacement for the repeated authority search would also need to
preserve the canonical signing authority check.

## Reproduction

Run `python3 -B docs/v2-128/cubudget/model.py` for the arithmetic and
receipt comparisons. On BUILD_HOST run
`bash docs/v2-128/cubudget/replay.sh "$PIN6_WORKSPACE"` with the prepared
PIN-6 harness, build cache and [pinned ELFs](pin18/pin18-elf.tsv).
The host overlays enable register tracing and deterministic simulator
signers. All payments use a single signed transaction after staging.
The lifecycle fixture uses expiry slot 300 at slot 150, and the rollover
fixture uses the maximum unsigned slot. Client R13 changes the wallet
default without changing either program.

The [trace audit](cubudget/audit.py) emits `branches.tsv` with both
successors of each conditional jump, including unvisited arms, and
the observed indirect destinations. Instruction numbers start at zero
in each ELF text section. A zero visit count gives no evidence of
unreachability. [Run details](cubudget/evidence/run.txt) include the
hashes and resource measurements.
