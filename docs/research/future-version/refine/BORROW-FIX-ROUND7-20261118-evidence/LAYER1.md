# E — one-execution obligations; none proved in round 7

Pin 25693841f3e; X21. This is an obligation list, not six new refinement proofs.
The join of record is [JOIN-STATEMENT-20261118.md](../../JOIN-STATEMENT-20261118.md),
particularly §§2,5,6,7,8. One execution means one invocation, including a nested
Pool invocation. A transaction can require several independent applications.
The Pool's verifier CPI also requires the verifier's separate application and
the RuntimeCpi/RuntimeReturnData identification of their outcome/return bytes.

## Notation and domains, with no hidden success assumption

For ONE invocation e, let program, accounts, data, depth, entry state b, exit
state a, returned outcome q and its complete ordered physical call/write
occurrences be its inputs/observations. AccountInfo slices are supplied, not
constructed. Let I_e denote precisely the actual interpretation in join §4,
not a selectable interpretation. A proposed Lean Layer 1 theorem is interpreted
under I_e once; I_e is notation for that application, not a proposed Lean
argument quantifying over two versions of the emission.

All key/mint/PDA/initial-image parameters below are arbitrary. The selected
key is the active canonical non-native legacy vault on the existing-vault
branch: token owner, 165 bytes, initialized, is_native None, mint equals the
pool's mint, authority equals the canonical PDA, no delegate or close authority,
and ordinary/non-multisig authority. These are **P domain/precondition facts**,
not conclusions secretly inserted in a trust structure. Token/System/Pool
programs are distinct. Fresh selected-vault initialization is a separate base
case below; it does not assume an initialized input. A closed/deleted selected
account is not a 165-byte account with zero amount.

For the requested full one-execution statements, use the following explicit
outputs (their names here are abbreviations in this document, not new axioms):

* **Local endpoints:** a direct write's b/a are that write's actual endpoints;
  an ordered seq has first.post=second.pre; an expanded successful non-Token
  scope has body.pre=scope.before and body.post=scope.tentative. A failed call's
  effective post is its before. These are exactly Endpoints4's clauses, with
  each called Aspis execution supplied by its OWN join application.
* **Local write frame:** for every direct write made by this Pool execution,
  on the existing selected-vault domain, post(key).copied_data =
  pre(key).copied_data. This is the atom clause of Frames4. Non-Pool programs
  get the same selected frame from runtime custody, not Pool source success.
* **Local Token effect:** for every actual successful Token occurrence c made
  by this execution, with its actual instruction ix and full ancestor list A,
  NonNative3 token (c.before key), post(key).data.length=165, and
  there exists op such that instructionOp3 (ix,A)=some op and
  RawEffect3 op key (c.before key) (c.after key). The FULL RawEffect3 alternatives
  and bounds are those in AspisVaultAmountEffect3.lean; no new numeric effect
  is a premise of the Layer 1 source theorem. It is obtained by specializing
  adopted SPL-LEGACY-EXEC21.amountEffectAt at that reached occurrence, with
  copyOneStateAt/copyTwoDataAt/ownerCopyStateAt used only at their own occurrence.
* **Local Pool classification:** each of those Token op values is a transfer
  src dst n or unchanged. This is Scope4's Pool-ancestry clause. No equality
  of aggregate endpoint balances or recorded D/W/U is assumed.
* **Exact attribution:** the complete actual call/write log, with success flags,
  programs, ordered endpoints, AccountInfo provenance and full ancestry, is
  the source-produced log. The effective Token receipts are scopedReceipts16
  on that tree, once per occurrence. It is not enough to identify just a
  receipt count or a total amount.
* **Accepted height:** if this Pool invocation succeeds, it observed the
  transaction-level stack height. More explicitly: there exist the observed
  height h and constant top such that the one-execution source observations
  runtime_stack_height_v1=.ok h and TRANSACTION_LEVEL_STACK_HEIGHT=.ok top
  satisfy h=top; the RuntimeStackHeight SBF-depth clause identifies h with
  e's actual depth and top with 1. This is the ACCEPTED direction only.

The local statements quantify over EVERY direct occurrence of this one
execution; they do not interpret the emission of another Aspis execution under
I_e. The runtime assembler expands these local facts into Endpoints4, Frames4,
TokenEffects4 and Scope4. For arbitrary foreign trees it also needs the adopted
custody/owner/signature-origin rows: a positive selected debit requires the
vault authority signer, and that canonical signer originates under a Pool
ancestor. Thus when Pool is absent from A, (movement3 key op).2=0. This is the
foreign half of Scope4, not something a successful Pool handler alone proves.

## Hypotheses taken once for each invocation

Every source statement below has exactly these classes of antecedents,
specialized to its reached sites; no old global/all-before borrow/copy contract
is permitted as a substitute:

| Class | Full content/scope of input |
|---|---|
| P parameters | program, ordered supplied accounts, data, slot/rent values where the handler takes them, runtime input/output, q, entry/exit physical states and ordered occurrence records; no successful opaque call follows from supplying them |
| P domain | the existing-vault domain above, or the fresh-base domain below; actual entry-account membership/index/key provenance; selected copy indices in bounds; no-wrap inequalities at each reached wrapping_* site from the wrapping-site worklist |
| P source outcome | the ONE selected emitted handler/dispatcher equation below, with its actual returned result and computed log; never an assumption of CPI arithmetic |
| L argument-determined | SDK equality/bytes/address derivation, ids and transaction-height constant, AccountMeta and successful System-builder bytes/metas, Core/TrustedStd operations, SHA256 where reached; their exact contracts, common across invocations, from join §3 and its census |
| L environment-dependent, one execution | PoolBorrowCarried against carried cells; EntryOwner, EntryData, EntryLamports at THIS entry; AccountInfo clone/read/length/lamport/deref observations at reached sites; RuntimeCpi and each reached copy boundary against THIS ordered call record; AccountWriteBoundary against THIS write record; RuntimeClockSlotBinding, RuntimeRent, RuntimeStackHeight and RuntimeLog at THIS invocation; RuntimeReturnData for THIS verifier call and its matched verifier execution |
| L allocation outcomes, one execution | each reached allocating Std/ABI operation and System-builder success/failure under join §3's third kind. Successful values may be shared as argument-determined terms; allocation SUCCESS itself may not be shared between invocations |
| L foreign primitives | SPL-LEGACY-EXEC21 through amountEffectAt, runtime custody and signer origin, RuntimeOwnerChange8, System funding-owner; each at its actual occurrence, not at arbitrary substituted before states |
| L source/endpoint connection | the one-execution compiler/translation/runtime call-log and physical endpoint identification of join §4(a)-(d); source success alone is not physical provenance |

A bare word “rows” is not an additional unlisted assumption. The row content
and carrier changes are expanded in round-6 PREMISES.md and the exact contract
sources in its SOURCE-INPUTS.md; this list replaces their old global read/copy
uses by the named corrected carried/occurrence files. No equation saying the
selected solvency conclusion holds is among these antecedents.

All five successful-handler targets additionally take the actual **entry**
success equation `processor.process_instruction program accounts data =
.ok (.Ok ())` under this same I_e, together with the source dispatcher
identification of the reached handler equation displayed below. Handler success
in isolation would not imply that the entrypoint observed the accepted height.
This is a P source-outcome premise for ONE execution, discharged by join §4(c),
not success of an opaque CPI or an assumption on a sequence.

Every once-only list below also includes the Pool entrypoint's
`solana_program.program.set_return_data` clear (Funs:29776), under
RuntimeReturnData. The error prefix may clear again at Funs:29799; check its
ordered effects, and any intervening verifier return-data event, without
identifying their physical environments merely because the empty-byte arguments
are equal. The lists are reached-site inventories, not assertions that every
listed operation is reached on every branch.

## Deposit — full one-execution target

For all the one-execution parameters above, if the existing-vault domain and
all reached-site row hypotheses hold, the section-6 check below holds, the
actual dispatch selects deposit, and

    pair_forest.process_pair_forest_deposit_with_runtime_v1
      inst program accounts data rent runtime = .ok (.Ok (),runtimeOut)

under I_e, then this execution returns success; its exact computed source log
and physical ordered call/write occurrences agree; local endpoints, local write
frame, local Token effect and local Pool classification hold; and it observed
the transaction-level stack height. Its settlement TransferChecked uses exactly
five supplied infos and the actual copy-two result at indices 0 and 2; the
returned source/vault images, rather than a second borrow through the old
handles, supply post-CPI bytes. Include all preparation/System/page calls and
later writes in the log/endpoint conclusion, not just settlement.

Existing source helpers: deposit_shape16, deposit_settlement_shape16,
deposit_writes_shape16, the deposit SourceLog constructor, and the emitted-log
simulation/call decomposition. physical_borrow/physical_clone_borrow (round 1)
and occurrence copy tools supply corrected read/copy steps. The old
pool_root_accounting16/committed_transaction16 do **not** discharge this target:
they require PoolArithmetic16 and old source contracts, and conclude a different
bundle. No existing theorem presently discharges this whole corrected statement;
new one-execution composition is OPEN. Reuse the named helpers by application
where their own premises remain physical/source-local.

Once-only externals: account entry reads/clone/deref/lamports/length; reached
unsigned/signed System preparation calls and copy-one/owner-and-account
boundaries; the one settlement invoke_copy_two_v1; direct writes; dispatcher
clock/rent/stack/log and allocation outcomes. No verifier return-data boundary
is needed on the ordinary deposit path.

Section-6 check: settlement Funs:19422-19456 reads post amounts exclusively from
the two returned copies, not a handle reread; deposit writes Funs:18782-18830
are after planning/length checks; root-page AppendOne writes separate ranges
(Funs:18656-18681). The full one-execution proof must check account aliases,
preparation CPIs, equal instruction/accounts/seeds tuples and allocating call
outcomes, including aborting paths. **OPEN check obligation**, with the retained
source-reading evidence above; no proof or blanket six-hazard pass is claimed.

## Shielded transfer — full one-execution target

For all one-execution parameters, if the existing-vault domain, the reached-site
rows and section-6 check hold, the dispatcher selects terminal payment and its
loaded request's public case is Transfer, and

    pair_forest.process_pair_forest_terminal_v1
      inst program accounts data slot rent runtime = .ok (.Ok (),runtimeOut),

under I_e, then the execution returns success, its full computed source log is
its physical ordered log, local endpoints/write frame/Token effect/Pool
classification hold, and it observed the transaction-level stack height.
Include marker preparation, the verifier CPI, any source-defined outward
Token fee transfer, and final account writes. “Shielded transfer” does not
license assuming the selected vault amount unchanged; B includes an outward
unit, and D/W comes from its actual encoded Token occurrence.

The Pool's verifier result and return bytes must be exactly the outcome/bytes
of the independently instantiated verifier execution at that CPI. The theorem
does not assume verifier acceptance of the cryptographic relation or derive
STATE-RAW/P1-ACC from the solvency theorem.

Existing helpers: terminal_handler_calls, terminal_process_call,
terminal_shape16, the SourceLog.terminal constructor, terminal settlement/call
simulation and write-exclusion helpers. The old terminal_handler_physical_settlement
and terminal_process_physical_settlement cover a withdrawal-guarded settlement
point and use obsolete global borrow/copy hypotheses; they are NOT a proof of
this corrected transfer whole-execution target. Whole corrected discharge OPEN.

Once-only externals: marker System preparation/copy-one; entry reads/clone/
deref/lamports/length; invoke_for_return_data_v1 and RuntimeReturnData for the
matched verifier; whichever signed/unsigned transfer/copy boundary the selected
public-transfer path reaches; final data writes; dispatcher clock/rent/stack/
log; allocation outcomes. The verifier's own writes and return-data setter are
in the verifier's own I, not in the Pool's I_e.

Section-6 check: follow terminal input load → marker preparation → verifier →
settlement → final writes, using the retained round-2 excerpts. Check that the
verifier-call arguments are used once, that no return-data result is reused
across CPIs, that later amount reads use returned copies, and that no equal
preparation-call tuple produces two different copy snapshots. Alias, allocation
and complete error-prefix enumeration remain OPEN Layer 1 check obligations.

## Withdrawal — full one-execution target

For all one-execution parameters, if the existing-vault domain, reached-site
rows and section-6 check hold, the dispatcher selects terminal payment and the
loaded public request is Withdrawal pub, and the same terminal emitted success
equation above holds under I_e, then success, full physical/source attribution,
local endpoints/write frame/Token effect/Pool classification, and accepted
transaction-height observation hold. In particular the reached signed
TransferChecked has the source-defined amount/destination, exactly five supplied
infos, actual signer seeds, and selected post-vault/destination images at copy
indices 0 and 2. Include preparation, verifier and final writes in a, not just
the settlement point. The amount relation is the real RawEffect3 at that Token
occurrence; a copied image must be linked by copyTwoDataAt to that same call.

Existing helpers: terminal_handler_calls, terminal_plan_calls,
withdrawal_plan_present, identity_settlement_physical_paid and the two public
physical-settlement wrappers named above, plus corrected carried-read tools.
The wrappers' old global read/copy premises must be replaced, not retained;
they do not discharge the corrected full-output statement. OPEN composition.

Once-only externals: the transfer list above, specifically the one signed
copy-two settlement boundary at Funs:25730, plus the independently interpreted
verifier CPI/return-data link. No pure invoke equation is assumed at arbitrary
physical before states.

Section-6 check: Funs:25700 settlement consumes returned v/d copies, and the
round-2 terminal write excerpts have writes last. Check the plan's entry reads
against the selected copy provenance; check marker preparation call tuples and
seed/account aliases, verifier result history, and all reached allocating
operations, on both success and every early-exit prefix. Full check OPEN.

## Initialise — full one-execution target, two domains

For all one-execution parameters, if reached-site rows and section-6 check hold,
the dispatcher selects initialize, and

    pair_forest.process_pair_forest_initialize_with_runtime_v1
      inst program accounts data rent runtime = .ok (.Ok (),runtimeOut),

under I_e, then success, exact ordered physical/source attribution, local
endpoints and accepted transaction-height observation hold. If key is an
EXISTING selected live vault (the domain above), every surviving Token operation
on it is unchanged or a transfer and has local Token effect and every direct
Pool write frames it, as above. If key is the FRESH vault initialized by this
invocation, the input is instead the source's fresh/uninitialized target
conditions and correct mint/authority/program identity; the post image is
Token-owned, initialized, non-native, has the selected mint/authority, no
delegate/close authority, amount zero, and length 165. That image is the initial
parameter/before endpoint of the subsequent Layer 2 sequence. Do not apply the
existing-initialized NonNative input clause to the creation instruction itself.

Existing helpers: initialize_shape16, initialize_writes_shape16,
nt_processor_initialize_vault_account, SourceLog.initialize, initialized-empty
vault parsing/length helpers and per-occurrence owner/account copy tools.
No existing theorem discharges both corrected physical branches with complete
provenance; OPEN, with the branch split mandatory.

Once-only externals: entry data/owner/lamport/length/clone/deref; rent; reached
System create/transfer/allocate/assign and signed copy-owner/account boundaries;
Token initialize/copy-one boundary; final writes; dispatcher clock/stack/log;
allocation outcomes. Successful System instruction bytes/metas remain shared
argument-determined values, their success outcomes remain local.

Section-6 check: Funs:28114 initialize_vault_account and 28234/28267/28300 System
copy-owner/account branches use returned images; Funs:29094 processor plans,
creates, checks and then writes. The old original-handle require_initialized_empty_vault
must not be substituted for a post-copy check. Prove that repeated lane
preparations have unequal tuples (or snapshot them), inspect unique-account
conditions and allocation aborts. Complete check OPEN.

## Checkpoint — full one-execution target

For all one-execution parameters, if the existing-vault domain, reached-site
rows and section-6 check hold, dispatch selects checkpoint, and

    pair_forest.process_pair_forest_checkpoint_with_runtime_v1
      inst program accounts data rent runtime = .ok (.Ok (),runtimeOut),

under I_e, then success, exact physical/source attribution, local endpoints,
write frame, local Token effect/Pool classification at any reached Token call,
and accepted transaction-height observation hold. The checkpoint/lane/master
writes and creation effects do not mutate the selected existing vault; the
statement is a data frame for it, not a balance premise. Any Token receipt
classification must follow source, not an assumption of zero net change.

Existing helpers: checkpoint_shape16, checkpoint_writes_shape16,
nt_pair_forest_create_checkpoint_account_if_needed_v1 and SourceLog.checkpoint;
corrected entry/copy tools handle the selected create boundary. Whole corrected
physical-output discharge OPEN.

Once-only externals: entry reads/clone/deref/lamports/length, reached System
preparation/copy-one or owner/account boundaries, rent, final writes,
dispatcher clock/stack/log, allocation outcomes. No verifier CPI or settlement
Token transfer is inferred merely from the checkpoint handler's name.

Section-6 check: Funs:29404-29518 plans/creates the checkpoint, uses the returned
created image/length, and then calls write_checkpoint_accounts_v1; the retained
round-2 excerpts show no post-write handle read on that path. Check aliases,
equal System/copy-call tuples and all allocation/error prefixes. Full check OPEN.

## Pool execution ending in error — full one-execution/runtime target

For every one invocation e with its actual entry inputs, outcome q, containing
transaction t, its actual full ancestors and depth, under I_e and the rows above:
if the emitted entry returns the error that e returned (ordinary ProgramError
or program abort), then e's physical outcome is error. If an invoked program
ends in error, t.committed=false and control does not return to its caller
(RuntimeErrorAborts, owner item 9). By owner item 10, t.after differs from
before only by its fee-payer lamport decrease and optional durable-nonce data
advance; every other account and every owner is unchanged. The payer/nonce are
System-owned. Thus for the selected Token-owned vault,

    (t.rolledBack key).copied_data = (t.before key).copied_data,

and its EFFECTIVE receipts are [], regardless of attempted log, depth, data
writes, or descendants. No “nested is rejected” implication is taken from the
emission. For an otherwise successful Pool occurrence use ONLY the accepted
height direction above; combined with error propagation this excludes committed
nested successes without using an emitted rejection branch.

There is no applicable existing corrected failed-transaction theorem:
failed_transaction_amount17 and AspisStateRuntime6's failure lemmas use the
SUPERSEDED RuntimeAtomic6 and may not be applied. Encoding the corrected
four-clause relation as a contract and proving its projection are later work.
This round only lists the obligation and uses the corrected physical data
premise in Layer 2. Error-outcome agreement itself is join §4(c), not a new
security theorem.

Once-only externals: precisely the reached prefix of the selected handler's
list. Stack height is one observation of this Pool invocation, never a value
shared with a nested invocation. Fee/nonce processing is the containing
transaction's runtime relation, not a second emitted Pool external call.

Section-6 check: every error/abort prefix must satisfy the six-hazard check,
including allocation failure on a later equal-argument call. Successful-path
post-copy evidence alone does not certify this. If such a pair is found, this
Layer 1 target needs call-point snapshots and cannot use the plain emitted
external there (join §6). That is an OPEN source-coverage obligation, not a new
Layer 2 premise or an assumed rejection fact.

## Transaction assembly after those one-execution results

From each execution's own physical facts, and the runtime's actual occurrence
thread/root enumeration, assemble exactly PhysicalTransaction of corrected
round 6. EntryData/custody projects preprocessing to the selected data frame;
complete ordered roots give instructions=map fst, Thread21 and exact receipts;
local endpoint/write/Token/classification facts give the four recursive
predicates. Successful Pool depth=1 gives Nested4 at every physical Pool node.
Item 9 gives AllCallsSucceeded in committed trees. Item 10 gives the selected
failed data frame and empty effective receipts. Consecutive transaction before/
after endpoints give Transactions13. No I_e or emitted opaque function appears
in the resulting Layer 2 hypotheses.

Out of scope: all Layer 1 proofs (including their satisfiers and full section-6
checks); STATE-RAW, VAULT-CONFIG and P1-ACC consumers; installing the corrected
failed-transaction relation as a contract; deployment observations. The join is
used as the adopted written boundary, not re-proved or changed here. No
AspisStateRuntime6 edit is made. Status: target not yet established.
