# Round 4 A — statement and premise census, before proof

The Layer 1 / Layer 2 / join arrangement is the lead's proposal to the owner,
not an adopted architecture. `AspisVaultPhysicalStatement4.lean` defines the
proposed Layer 2 statement; it does not prove it. The exact source and line
numbers are in STATEMENTS.md. This file precedes B and any proof of D.

## Before and after (security rule 3)

Before: `committed_sequence_solvency17 pool system token mint pda key initial
initialization canonical distinct ts observations source evidence before after
thread postInitialization`. The complete old binder and conclusion are in the
source appendix. `source` is universal CommittedTrace13 at every transaction;
`evidence` is positional TransactionEvidence16. Both carry emitted links.

After: `Layer2Statement4` quantifies pool/token/key, initial, ts, observations,
before/after, then requires initial data width 165, before(key)=initial,
Transactions13 threading, and positional PhysicalTransaction4. The latter
contains preprocessing's selected-data frame, exact ordered roots and receipt
lists, root success, physical endpoint linkage, direct-write frames, direct
nested rejection, occurrence-local decoded RawEffect3, and source scope. It
contains no emitted external function, no final balance, no root balance and
no transaction balance. Scope4's zero foreign raw debit is a local physical
custody exclusion obligation, NOT discharged by calling it a premise.

The carrier is UNCHANGED: emitted Pubkey/Instruction/AccountCopyV1 and the old
Execution21, Transaction21, ObservedTransaction13 and Observations1. Exact
physical observer vaultAmount1, contribution4, sequenceSum17, deposits16 and
debits16 are unchanged. The conclusion is literally the old existential
Some/Some endpoint inequality, factored as SolvencyConclusion4. The new domain
also permits failed transactions with empty effective flow (old solvency17
covered committed transactions only; failed_transaction_amount17 was separate).
Initial11/Canonical11 and System identities move to the one-execution source
obligations; their numerical consequence needed here is the physical initial
width. This is a DIFFERENT antecedent, not a premise-removal refinement of the
old emitted-code theorem. No implication between antecedents is claimed.

## Complete old top-level and bundle field census

P = PHYSICAL, L = EMITTED LINK, N = NOT NEEDED at Layer 2. A parameter is
identified separately from its Prop fields; no existence or success follows
from a parameter. Every L is removed from Layer2Statement4. No STOP at A needs
an emitted function to perform the sequence arithmetic.

| Old location / every binder or field | Class | Disposition / expanded content |
|---|---|---|
| solvency17 pool, system, token, mint, pda, key; initial; ts, observations; before, after | P (parameters) | pool/token/key and all physical carriers retained; system/mint/pda no longer needed by Layer 2 arithmetic |
| initialization : Initial11 | L | copied_owner=token is P; LEGACY_SPL_TOKEN_PROGRAM_ID success and parse success are L; parsed.mint=mint, parsed.authority=pda, Clean parsed are one-execution domain facts. Retain only derived physical width=165 at this layer |
| canonical : Canonical11 | L | exists pool,bump with emitted vault_authority_address program pool = ok(pda,bump); discharge in Layer 1 for signer-origin exclusion, no address function in Layer 2 |
| distinct : token != system | N | needed only to derive preprocessing/foreign frames from owners; selected physical frame supplied here |
| source : forall t in ts, CommittedTrace13 | split below | universal over actual transactions retained by positional physical evidence |
| evidence : Forall₂ TransactionEvidence16 ts observations | P wrapper; contents split below | keep positional matching; remove embedded source bundles |
| thread : Transactions13 ts before after | P | [] means before=after; cons means t.before=before and remaining thread from t.after |
| postInitialization : before key=initial | P | retained exactly |
| CommittedTrace13 committed=true | P | retained in committed branch; failed branch is separately explicit |
| CommittedTrace13 instructions=map fst roots | P | retained exactly |
| CommittedTrace13 Thread21 entry tentative | P | retained exactly; sequential physical state endpoints |
| CommittedTrace13 forall observed root, Root13 and RootSuccess | split | RootSuccess P retained; Root13 expanded below and removed |
| CommittedTrace13 preprocess13 | split | SDK System-id equation L; forall key entry.owner=before.owner and (entry.data=before.data or before.owner=system) P. Retain selected-data equality, derived in Layer 1 on Token-owned target |
| TransactionEvidence16 | P wrapper | Forall₂ (fun root rs => AmountEvidence16 ... root rs) exact roots rss; no additional hidden fields |
| AmountEvidence16.pool u,s,v,w | P parameters | supplied pre-dependent effects, NOT proof of physical provenance; removed at this layer |
| AmountEvidence16.pool arithmetic : PoolArithmetic16 | L | forall infos amountEffect3(unsignedExec16 u infos); forall infos,seeds amountEffect3(signedExec16 s infos seeds); Exec16 tests pure emitted invoke success independently of before. Replace by TokenEffects4's actual occurrence RawEffect3; this is amountEffectAt's physical consequent |
| AmountEvidence16.pool init : ExistingInit16 | L | universal InitAccount3 frame under Initial11/live/custody guards. Specialize actual call; its amount frame is covered by unchanged physical Token effect; source tag classification L |
| AmountEvidence16.pool spl : poolAmount12 | L | universally transferBytes4 for u/s under token/tag/live/custody guards, including error. Needed for Layer 1 custody/domain propagation; no custody-preservation goal in Layer 2 |
| AmountEvidence16.pool foreign : poolForeign12 | P | foreign u/s preserve owner/data under Token ownership; selected actual occurrence becomes Frames4 |
| AmountEvidence16.pool writeFrame : poolFrame12 | P | writePost changes no other key; actual writes excluding vault become Frames4 |
| AmountEvidence16.pool readonly : Readonly16 | P | not-writable key implies v(...,before,key)=before(key); actual verifier occurrence becomes frame |
| AmountEvidence16.pool builders : SystemBuilders12 | L | conjunction poolCreateAccount, poolTransfer, poolAllocate, poolAssign, poolCreateAccountWithSeed, poolAllocateWithSeed, poolAssignWithSeed, poolSystemTokenDistinct. All SDK builder/value contracts used once for source classification, no SDK call in Layer 2 |
| AmountEvidence16.pool eqRow, metas | L | poolPubkeyEq (opaque eq equals propositional equality); poolAccountMeta (opaque meta constructors' fields). Source/argument provenance, removed |
| AmountEvidence16.pool signedCopy, unsignedCopy | L | successful emitted signed/unsigned two-copy wrapper implies emitted invoke[_signed] success; removed, actual successful constructor supplies occurrence success |
| AmountEvidence16.pool accounts,data,out | P parameters | one-execution inputs/log; no physical assertion; not needed once physical tree and exact receipts supplied |
| AmountEvidence16.pool systemId | L | system_program.id=ok system; removed |
| AmountEvidence16.pool poolDistinct, systemDistinct | N | source classifier facts, not needed by physical arithmetic |
| AmountEvidence16.pool entryOwner | P | passed AccountInfo at selected index carries root.pre owner at its key. EntryData and EntryLamports are likewise one-entry physical facts, needed only in Layer 1 read/copy derivations; Layer 2 reads no AccountInfos or copies |
| AmountEvidence16.pool computed : ComputedRoot16 | L | terminal: RuntimeFaithful31 and run success. handler: kind != terminal, RuntimeFaithfulPool6, processTrace5 success and SourceLog. Full details below |
| AmountEvidence16.pool domain : PoolDomain16 | P | recursive actual fold predecessor NonNative3 when pool call targets token; specializations retained as TokenEffects4's per-call input domain |
| AmountEvidence16.pool resulting computedReceipts16 pool out | L | source .pool CallRecord instructions paired with [pool], others filtered out. Replace by exact physical scopedReceipts16 including full ancestry; one-execution source attribution still open |
| AmountEvidence16.nonPool writes,exec,validator | P parameters | generic relational writes and state-dependent exec, no emitted success test inherently; no function needed after per-occurrence physical projection |
| AmountEvidence16.nonPool complete : traceComplete6 | P | validator=observed and Raw6 writes exec validator; Raw6 atom writes; seq children valid + a.post=b.pre; true call exec ix b=some a + body valid + body.pre=b + body.post=a; false call effective post=b. Retain physical endpoints/frames/selected token effects, discard generic exec |
| AmountEvidence16.nonPool spl : amountEffect3 exec token | P | forall receipt,before,after,key, Token program + NonNative + exec success gives decoded RawEffect3; specialize own reached call, never pure SDK success/all-before |
| AmountEvidence16.nonPool domain : AmountDomain6 | P | recursive true Token calls' input NonNative3, false scopes suppressed; retained selected occurrence domain |
| AmountEvidence16.nonPool current, foreign | P | current!=token is physical executing-program classifier used to derive direct-write frame; Layer 1 duty |
| AmountEvidence16.nonPool rules : RawRules16 | split below | expanded instead of treating bundle name as discharge |
| AmountEvidence16.nonPool scopedReceipts16 token [] root | P | actual effective Token scopes once; foreign successful scopes expand bodies, failed scopes empty; retained exactly for both new root cases |

### Root13 (all constructor alternatives, not simultaneous assumptions)

| Constructor / every field | Class | Disposition |
|---|---|---|
| terminal eqRow, clone, metas | L | opaque equality, AccountInfo clone, AccountMeta construction semantics; one-execution source facts |
| terminal createExecute,unsigned,signed,invoke,verifier,execute,writePost | P parameters | mathematical interpretations, not assertions of correct runtime implementation; no supplied effect functions at Layer 2 |
| terminal createBoundary | L | emitted invoke_signed_copy_v1 equals supplied createExecute; remove |
| terminal createVisible | L | old universal copyOneState at every before; replace one-execution copyOneStateAt ONLY where source proof uses returned image; no copy used at Layer 2 |
| terminal createMeta,allocateMeta,assignMeta,transferMeta | L | writable meta projections of actual SDK seeded/System builders; remove |
| terminal unsignedFrame,signedFrame | L | opaque invoke/invoke_signed success guards a non-writable-key frame; remove source guard and retain only actual physical frame |
| terminal createFrame | P | supplied createExecute success guards a non-writable-key frame (no emitted function in this definition); specialize actual occurrence, retain physical frame |
| terminal verifierBoundary | L | emitted invoke_for_return_data equals supplied invoke, return-data history contract; remove |
| terminal verifierFrame | P | post-state frame on accounts not writable; specialize physical frame |
| terminal boundary | L | emitted signed two-copy wrapper equals execute; remove |
| terminal frame | P | unrelated/unwritable pool signed invocation frame, specialize actual physical frame |
| terminal systemRow,tokenRow | L | poolSystem contains SDK System-id, emitted System-builder equations and invoke success guards; poolTokenTransferChecked contains Token-id/parser/clean-domain and invoke-success guards. Physical systemFields5/transferBytes4 consequences are specialized once and retained only as frames/domain |
| terminal copySuccess | L | emitted signed two-copy success -> emitted invoke_signed success; remove |
| terminal writeBoundary | L | emitted successful write at bounds gives raw byte splice + unrelated frame. Layer 2 retains physical selected frame, needs no opaque write call |
| terminal borrow | L | old global key-indexed poolTryBorrowDataBytes(root.pre). Replace in ONE execution by PoolBorrowCarried + EntryData + actual successful reads/provenance, never repeated across sequence |
| terminal accounts,data,slot,rent,runtime,after,out,system | P parameters | source environment carriers; not retained as sequence hypotheses |
| terminal systemId,tokenId | L | emitted constants' successful identities; remove |
| terminal entryOwner | P | selected entry owner, as above; EntryData/EntryLamports are source-only physical entry links |
| terminal poolDistinct,systemDistinct | N | Layer 1 source discriminator facts |
| terminal runtimeFaithful31,h | L | root success + run success imply final fold endpoint; source equation h is exact successful run. Derive physical reached nodes/endpoint/threading for ONE execution |
| handler u,s,v,w | P parameters | remove supplied interpretations from Layer 2 |
| handler spl | L | poolAmount12 guards contain Initial11 source identity/parser facts; only actual byte/domain consequence retained |
| handler foreign,writeFrame | P | poolForeign12 and poolFrame12 physical projections, as above |
| handler builders,eqRow,systemId | L | eight builder conjuncts, equality and System-id source rows, as above |
| handler system,accounts,data,kind,out | P parameters | one-execution carriers/classifier; no success follows from names |
| handler poolDistinct,systemDistinct,otherHandlers | N | one-execution routing (kind!=terminal) |
| handler entryOwner | P | selected entry owner, source-only at this layer |
| handler runtimeFaithfulPool6,computed,source | L | processTrace5 source success plus endpoint runtime row; SourceLog alternatives initialize/checkpoint/deposit carry their exact computed run equations (terminal alternative excluded by otherHandlers). Physical output must be derived once |
| nonPool program,different | P | physical current-program input and program!=Pool domain; root may contain nested Pool attempts |
| nonPool spl : custodySplit11 | L | Initial11 guarded per-event Token packing/live/freeze-or-owner-signer alternative; use locally to derive physical scope/domain |
| nonPool runtime : custodySplit11 | L | canonical guarded foreign owner/data frame and pda signer -> Pool ancestor; local provenance duty |
| nonPool origins : nonPoolOrigins11 | L | canonical + nonPool root + actual PDA signer -> exists origin with global nested height equations, processTrace5 answer/log equation and nonempty log; remove global heights; direct Nested4 physical rejection instead |
| nonPool ordinary | P | forall event ordinaryVaultAuthority=true (non-multisig branch), local custody scope |
| nonPool thread : Thread11 | P | [] before=after; cons physical before=event.before and rest threads event.after to final; physical events/root endpoint linkage retained by actual tree |

### RawRules16 and its contained contracts

| Branch / every conjunct | Class | Expanded content / replacement |
|---|---|---|
| atom rawForeignWrite16 current token b a | P | forall key, before.owner=token and current!=token -> after.data=before.data; Frames4 |
| atom owner-change clause | P | changed owner -> exists writable, RuntimeOwnerChange8 current oldOwner writable oldData; requires owning program/writable/empty-data condition, used for Layer 1 custody only |
| seq | P | both children's rules; explicit Endpoints4 additionally retains Raw6 threading |
| call ordinary | P | successful Token call -> OrdinaryAuthority16 token pda b, i.e. PDA account not Token-owned or length!=355 |
| call TokenCustody16 / rawCustody16 | L | canonical + Initial11 + success + live/custody/ordinary -> PackedEffect11 and live OR PDA signer. PackedEffect11 keeps owner and symbolic 64-byte head, 8-byte old/new amounts, 36-byte delegate, state byte, 56-byte tail. Local custody/width projection |
| call TokenAuthority16 / rawAuthority16 | L | canonical + Initial11 + successful Token + custody/ordinary/NonNative + decoded positive raw debit -> PDA signer. Combined with origin/nested rejection, creates Scope4's zero foreign raw debit |
| call rawOrigin16 | P | PDA signer -> Pool in ALL ancestors, including forwarded privilege; no global external function |
| call nested witness | L | ix.program_id=pool -> exists height,top, runtime_stack_height_v1=ok height AND TRANSACTION_LEVEL_STACK_HEIGHT=ok top AND height!=top AND RuntimePoolNestedOutcome15. Last contract says matching non-top source log cannot be successful, uses processTrace5 and process_instruction equality. Replace whole link by direct physical nested call flag=false (Nested4), no global height at all |
| call bodyRules | P | surviving non-Token/non-Pool scopes recurse with actual ancestry appended; retained physical recursion |

## New hypotheses, individually

All plain carrier binders are mathematical parameters, not trusted facts.

| Premise | Class | Named source / why needed |
|---|---|---|
| initial width=165 | P | old post-initialization legacy domain; gives genuine Some base, never deletion-as-zero |
| postInitialization | P | old exact physical initial image |
| Transactions13 | P | old consecutive physical transaction threading |
| positional Forall₂ | P | same number/order of physical transactions and effective receipt lists |
| preprocessing selected-data equality | P | selected Token account frame from old preprocess13; fees/nonce handled once in Layer 1 |
| committed branch roots equality, Thread21, RootSuccess | P | old actual-root/ordered endpoint package |
| committed receipt equality | P | complete physical Token scopes once, exact ancestry and positional observations |
| Endpoints4 | P | every sequence adjacency and expanded successful call body endpoint; no emitted function |
| Frames4 | P | direct selected data frame at actual surviving atoms, independent of claimed balances |
| Nested4 | P | actual nested Pool attempts rejected; failed scope effective rollback remains Execution21's definition |
| TokenEffects4 | P | actual call's NonNative input, surviving post width, decoder result and RawEffect3; not any aggregate accounting equation |
| Scope4 | P | source-allowed Pool op classification; zero foreign raw debit from local custody/signer-origin exclusion. Proving this from emitted code is explicitly OPEN |
| failed branch rss=[] | P | effective transaction flow empty; Transaction21.after selects before for failure; physical runtime realization still Layer 1/join duty |

No EntryData/EntryLamports or ...At copy is needed in the sequence statement:
there are no carried reads or copied-value consumers in its arithmetic. Their
one-entry derivation belongs to Layer 1; importing a type does not discharge it.

## Planned Layer 1 obligations (not proofs, not adopted joins)

For ONE execution only, with its own SDK/borrow/copy/height interpretation:

1. Emitted handler success, exact instrumentation success, source/root identity,
   carried borrow + EntryData/EntryLamports and selected-copy ...At contracts,
   actual inputs/metas/seeds and runtime endpoint contract imply that execution's
   Endpoints4, Frames4, complete physical receipt list and source Scope4 Pool
   classification. `computed_source16`, terminal_shape16/deposit_shape16 and
   source write-exclusion lemmas provide pieces; old pool_root_accounting16 is
   suspended and is NOT a discharge. RuntimeFaithful31/Pool6 are endpoint
   hypotheses, not proofs of them. The ...At migration remains open.
2. For this one reached successful Token call with ix.program_id=token,
   NonNative3 token (b key), SPL-LEGACY-EXEC21 at this call and exact physical
   pre/post linkage imply exists op, instructionOp3(ix,ancestors)=some op and
   RawEffect3 op key (b key) (a key), with surviving post width165. The physical
   consequent is amountEffectAt; no emitted SPL implementation proof is
   present. `effect_ledger3`, `pool_ledger16`, `unsigned_ledger16` consume it;
   they do not discharge the SDK contract.
3. For this single foreign Token occurrence, Initial11/canonical/clean custody,
   ordinary authority, rawAuthority16, rawOrigin16 and actual nested rejection
   imply (movement3 key op).2=0. The pointwise authority/origin logic inside
   nonPool_accounting16 is reusable; that whole theorem is suspended because
   RawRules16 stores a global-height link. No existing theorem discharges the
   new physical statement outright.
4. For this ONE nested Pool attempt at observed depth!=top, its local height
   interpretation and pinned process_instruction gate imply success=false and
   effective post=pre. nested_not_success15/nested_no_success_log15 and
   nested_effective_identity15 give conditional one-snapshot pieces; the
   source/environment and runtime outcome link remains open. Do not link a
   second occurrence to that same pure emitted height function.
5. For this ONE transaction, actual preprocessing on a Token-owned selected
   account implies entry.data=before.data; its successful ordered root list is
   complete and threaded, or failure selects before and yields empty effective
   receipts. preprocessing_amount16/preprocessing_split13 provide conditional
   projections; failed_transaction_amount17 gives the separate conditional
   rollback amount fact. None proves the per-execution runtime join.

These obligations are intentionally not described as existing whole-refinement
proofs. A final complete E obligation list is withheld if B stops this round.
