# Round 6 premise specification, before proofs

The adopted architecture is OWNER-DECISIONS-20261118 item 8. The following two-column census expands every old bundle, including constructor alternatives. It is carried forward from the round-4 source census with the failed-branch error corrected against Transaction21.after. L entries removed from Layer 2 are duties of Layer 1, not discharged facts. P parameters removed are unnecessary to the physical arithmetic. No implication from the old antecedent to the new one is claimed.

| Old premise, binder, or expanded bundle field | Replacement or reason for dropping |
|---|---|
| solvency17 pool, system, token, mint, pda, key; initial; ts, observations; before, after | pool/token/key and all physical carriers retained; system/mint/pda no longer needed by Layer 2 arithmetic |
| initialization : Initial11 | copied_owner=token is P; LEGACY_SPL_TOKEN_PROGRAM_ID success and parse success are L; parsed.mint=mint, parsed.authority=pda, Clean parsed are one-execution domain facts. Retain only derived physical width=165 at this layer |
| canonical : Canonical11 | exists pool,bump with emitted vault_authority_address program pool = ok(pda,bump); discharge in Layer 1 for signer-origin exclusion, no address function in Layer 2 |
| distinct : token != system | needed only to derive preprocessing/foreign frames from owners; selected physical frame supplied here |
| source : forall t in ts, CommittedTrace13 | universal over actual transactions retained by positional physical evidence |
| evidence : Forall₂ TransactionEvidence16 ts observations | keep positional matching; remove embedded source bundles |
| thread : Transactions13 ts before after | [] means before=after; cons means t.before=before and remaining thread from t.after |
| postInitialization : before key=initial | retained exactly |
| CommittedTrace13 committed=true | retained in committed branch; failed branch is separately explicit |
| CommittedTrace13 instructions=map fst roots | retained exactly |
| CommittedTrace13 Thread21 entry tentative | retained exactly; sequential physical state endpoints |
| CommittedTrace13 forall observed root, Root13 and RootSuccess | RootSuccess P retained; Root13 expanded below and removed |
| CommittedTrace13 preprocess13 | SDK System-id equation L; forall key entry.owner=before.owner and (entry.data=before.data or before.owner=system) P. Retain selected-data equality, derived in Layer 1 on Token-owned target |
| TransactionEvidence16 | Forall₂ (fun root rs => AmountEvidence16 ... root rs) exact roots rss; no additional hidden fields |
| AmountEvidence16.pool u,s,v,w | supplied pre-dependent effects, NOT proof of physical provenance; removed at this layer |
| AmountEvidence16.pool arithmetic : PoolArithmetic16 | forall infos amountEffect3(unsignedExec16 u infos); forall infos,seeds amountEffect3(signedExec16 s infos seeds); Exec16 tests pure emitted invoke success independently of before. Replace by TokenEffects4's actual occurrence RawEffect3; this is amountEffectAt's physical consequent |
| AmountEvidence16.pool init : ExistingInit16 | universal InitAccount3 frame under Initial11/live/custody guards. Specialize actual call; its amount frame is covered by unchanged physical Token effect; source tag classification L |
| AmountEvidence16.pool spl : poolAmount12 | universally transferBytes4 for u/s under token/tag/live/custody guards, including error. Needed for Layer 1 custody/domain propagation; no custody-preservation goal in Layer 2 |
| AmountEvidence16.pool foreign : poolForeign12 | foreign u/s preserve owner/data under Token ownership; selected actual occurrence becomes Frames4 |
| AmountEvidence16.pool writeFrame : poolFrame12 | writePost changes no other key; actual writes excluding vault become Frames4 |
| AmountEvidence16.pool readonly : Readonly16 | not-writable key implies v(...,before,key)=before(key); actual verifier occurrence becomes frame |
| AmountEvidence16.pool builders : SystemBuilders12 | conjunction poolCreateAccount, poolTransfer, poolAllocate, poolAssign, poolCreateAccountWithSeed, poolAllocateWithSeed, poolAssignWithSeed, poolSystemTokenDistinct. All SDK builder/value contracts used once for source classification, no SDK call in Layer 2 |
| AmountEvidence16.pool eqRow, metas | poolPubkeyEq (opaque eq equals propositional equality); poolAccountMeta (opaque meta constructors' fields). Source/argument provenance, removed |
| AmountEvidence16.pool signedCopy, unsignedCopy | successful emitted signed/unsigned two-copy wrapper implies emitted invoke[_signed] success; removed, actual successful constructor supplies occurrence success |
| AmountEvidence16.pool accounts,data,out | one-execution inputs/log; no physical assertion; not needed once physical tree and exact receipts supplied |
| AmountEvidence16.pool systemId | system_program.id=ok system; removed |
| AmountEvidence16.pool poolDistinct, systemDistinct | source classifier facts, not needed by physical arithmetic |
| AmountEvidence16.pool entryOwner | passed AccountInfo at selected index carries root.pre owner at its key. EntryData and EntryLamports are likewise one-entry physical facts, needed only in Layer 1 read/copy derivations; Layer 2 reads no AccountInfos or copies |
| AmountEvidence16.pool computed : ComputedRoot16 | terminal: RuntimeFaithful31 and run success. handler: kind != terminal, RuntimeFaithfulPool6, processTrace5 success and SourceLog. Full details below |
| AmountEvidence16.pool domain : PoolDomain16 | recursive actual fold predecessor NonNative3 when pool call targets token; specializations retained as TokenEffects4's per-call input domain |
| AmountEvidence16.pool resulting computedReceipts16 pool out | source .pool CallRecord instructions paired with [pool], others filtered out. Replace by exact physical scopedReceipts16 including full ancestry; one-execution source attribution still open |
| AmountEvidence16.nonPool writes,exec,validator | generic relational writes and state-dependent exec, no emitted success test inherently; no function needed after per-occurrence physical projection |
| AmountEvidence16.nonPool complete : traceComplete6 | validator=observed and Raw6 writes exec validator; Raw6 atom writes; seq children valid + a.post=b.pre; true call exec ix b=some a + body valid + body.pre=b + body.post=a; false call effective post=b. Retain physical endpoints/frames/selected token effects, discard generic exec |
| AmountEvidence16.nonPool spl : amountEffect3 exec token | forall receipt,before,after,key, Token program + NonNative + exec success gives decoded RawEffect3; specialize own reached call, never pure SDK success/all-before |
| AmountEvidence16.nonPool domain : AmountDomain6 | recursive true Token calls' input NonNative3, false scopes suppressed; retained selected occurrence domain |
| AmountEvidence16.nonPool current, foreign | current!=token is physical executing-program classifier used to derive direct-write frame; Layer 1 duty |
| AmountEvidence16.nonPool rules : RawRules16 | expanded instead of treating bundle name as discharge |
| AmountEvidence16.nonPool scopedReceipts16 token [] root | actual effective Token scopes once; foreign successful scopes expand bodies, failed scopes empty; retained exactly for both new root cases |
| terminal eqRow, clone, metas | opaque equality, AccountInfo clone, AccountMeta construction semantics; one-execution source facts |
| terminal createExecute,unsigned,signed,invoke,verifier,execute,writePost | mathematical interpretations, not assertions of correct runtime implementation; no supplied effect functions at Layer 2 |
| terminal createBoundary | emitted invoke_signed_copy_v1 equals supplied createExecute; remove |
| terminal createVisible | old universal copyOneState at every before; replace one-execution copyOneStateAt ONLY where source proof uses returned image; no copy used at Layer 2 |
| terminal createMeta,allocateMeta,assignMeta,transferMeta | writable meta projections of actual SDK seeded/System builders; remove |
| terminal unsignedFrame,signedFrame | opaque invoke/invoke_signed success guards a non-writable-key frame; remove source guard and retain only actual physical frame |
| terminal createFrame | supplied createExecute success guards a non-writable-key frame (no emitted function in this definition); specialize actual occurrence, retain physical frame |
| terminal verifierBoundary | emitted invoke_for_return_data equals supplied invoke, return-data history contract; remove |
| terminal verifierFrame | post-state frame on accounts not writable; specialize physical frame |
| terminal boundary | emitted signed two-copy wrapper equals execute; remove |
| terminal frame | unrelated/unwritable pool signed invocation frame, specialize actual physical frame |
| terminal systemRow,tokenRow | poolSystem contains SDK System-id, emitted System-builder equations and invoke success guards; poolTokenTransferChecked contains Token-id/parser/clean-domain and invoke-success guards. Physical systemFields5/transferBytes4 consequences are specialized once and retained only as frames/domain |
| terminal copySuccess | emitted signed two-copy success -> emitted invoke_signed success; remove |
| terminal writeBoundary | emitted successful write at bounds gives raw byte splice + unrelated frame. Layer 2 retains physical selected frame, needs no opaque write call |
| terminal borrow | old global key-indexed poolTryBorrowDataBytes(root.pre). Replace in ONE execution by PoolBorrowCarried + EntryData + actual successful reads/provenance, never repeated across sequence |
| terminal accounts,data,slot,rent,runtime,after,out,system | source environment carriers; not retained as sequence hypotheses |
| terminal systemId,tokenId | emitted constants' successful identities; remove |
| terminal entryOwner | selected entry owner, as above; EntryData/EntryLamports are source-only physical entry links |
| terminal poolDistinct,systemDistinct | Layer 1 source discriminator facts |
| terminal runtimeFaithful31,h | root success + run success imply final fold endpoint; source equation h is exact successful run. Derive physical reached nodes/endpoint/threading for ONE execution |
| handler u,s,v,w | remove supplied interpretations from Layer 2 |
| handler spl | poolAmount12 guards contain Initial11 source identity/parser facts; only actual byte/domain consequence retained |
| handler foreign,writeFrame | poolForeign12 and poolFrame12 physical projections, as above |
| handler builders,eqRow,systemId | eight builder conjuncts, equality and System-id source rows, as above |
| handler system,accounts,data,kind,out | one-execution carriers/classifier; no success follows from names |
| handler poolDistinct,systemDistinct,otherHandlers | one-execution routing (kind!=terminal) |
| handler entryOwner | selected entry owner, source-only at this layer |
| handler runtimeFaithfulPool6,computed,source | processTrace5 source success plus endpoint runtime row; SourceLog alternatives initialize/checkpoint/deposit carry their exact computed run equations (terminal alternative excluded by otherHandlers). Physical output must be derived once |
| nonPool program,different | physical current-program input and program!=Pool domain; root may contain nested Pool attempts |
| nonPool spl : custodySplit11 | Initial11 guarded per-event Token packing/live/freeze-or-owner-signer alternative; use locally to derive physical scope/domain |
| nonPool runtime : custodySplit11 | canonical guarded foreign owner/data frame and pda signer -> Pool ancestor; local provenance duty |
| nonPool origins : nonPoolOrigins11 | canonical + nonPool root + actual PDA signer -> exists origin with global nested height equations, processTrace5 answer/log equation and nonempty log; remove global heights; direct Nested4 physical rejection instead |
| nonPool ordinary | forall event ordinaryVaultAuthority=true (non-multisig branch), local custody scope |
| nonPool thread : Thread11 | [] before=after; cons physical before=event.before and rest threads event.after to final; physical events/root endpoint linkage retained by actual tree |
| atom rawForeignWrite16 current token b a | forall key, before.owner=token and current!=token -> after.data=before.data; Frames4 |
| atom owner-change clause | changed owner -> exists writable, RuntimeOwnerChange8 current oldOwner writable oldData; requires owning program/writable/empty-data condition, used for Layer 1 custody only |
| seq | both children's rules; explicit Endpoints4 additionally retains Raw6 threading |
| call ordinary | successful Token call -> OrdinaryAuthority16 token pda b, i.e. PDA account not Token-owned or length!=355 |
| call TokenCustody16 / rawCustody16 | canonical + Initial11 + success + live/custody/ordinary -> PackedEffect11 and live OR PDA signer. PackedEffect11 keeps owner and symbolic 64-byte head, 8-byte old/new amounts, 36-byte delegate, state byte, 56-byte tail. Local custody/width projection |
| call TokenAuthority16 / rawAuthority16 | canonical + Initial11 + successful Token + custody/ordinary/NonNative + decoded positive raw debit -> PDA signer. Combined with origin/nested rejection, creates Scope4's zero foreign raw debit |
| call rawOrigin16 | PDA signer -> Pool in ALL ancestors, including forwarded privilege; no global external function |
| call nested witness | ix.program_id=pool -> exists height,top, runtime_stack_height_v1=ok height AND TRANSACTION_LEVEL_STACK_HEIGHT=ok top AND height!=top AND RuntimePoolNestedOutcome15. Last contract says matching non-top source log cannot be successful, uses processTrace5 and process_instruction equality. Replace whole link by direct physical nested call flag=false (Nested4), no global height at all |
| call bodyRules | surviving non-Token/non-Pool scopes recurse with actual ancestry appended; retained physical recursion |
| initial width=165 | old post-initialization legacy domain; gives genuine Some base, never deletion-as-zero |
| postInitialization | old exact physical initial image |
| Transactions13 | old consecutive physical transaction threading |
| positional Forall₂ | same number/order of physical transactions and effective receipt lists |
| preprocessing selected-data equality | selected Token account frame from old preprocess13; fees/nonce handled once in Layer 1 |
| committed branch roots equality, Thread21, RootSuccess | old actual-root/ordered endpoint package |
| committed receipt equality | complete physical Token scopes once, exact ancestry and positional observations |
| Endpoints4 | every sequence adjacency and expanded successful call body endpoint; no emitted function |
| Frames4 | direct selected data frame at actual surviving atoms, independent of claimed balances |
| Nested4 | actual nested Pool attempts rejected; failed scope effective rollback remains Execution21's definition |
| TokenEffects4 | actual call's NonNative input, surviving post width, decoder result and RawEffect3; not any aggregate accounting equation |
| Scope4 | source-allowed Pool op classification; zero foreign raw debit from local custody/signer-origin exclusion. Proving this from emitted code is explicitly OPEN |
| failed branch rss=[] | Retained empty effective flow; corrected: after selects rolledBack, not before. Add the selected-data rollback frame. |

## Added or corrected premises

| Before | After, justification and class |
|---|---|
| Failed branch: rss=[] only; then stopped 9327060cddb: rolledBack=before | P: failed ⇒ (rolledBack key).copied_data=(before key).copied_data. The rollback relation of the old theorems (TransactionRealisation21's rollback component) projected on the selected account; consequence of the corrected atomicity row the lead is putting to the owner (now ADOPTED as owner item 10, merged at 6f5b09eaf90) (a failed transaction changes no account except the fee payer's lamports and a durable nonce account, both System-owned). RuntimeAtomic6 as written is NOT used. |
| No global failure propagation | P: committed ⇒ AllCallsSucceeded6 for every instruction. RuntimeErrorAborts item 9: “if an invoked program ends in an error, the transaction fails; control does not return to the calling program.” |

## Definition audit

Transaction21.after selects tentative on success and rolledBack on failure. Transactions13 threads that actual after. Entry data is linked to before in both branches. In the failed branch only selected rollback data and effective receipts matter to the conclusion; attempted instructions, entry/tentative states, roots, success flags and their metadata are intentionally unconstrained there. Fee-payer lamports and nonce effects are intentionally not equated.

In the committed branch instructions=map fst roots; Thread21 covers entry through every root to tentative; RootSuccess excludes atom/seq roots and failed roots. Endpoints4 covers seq adjacency and successful expanded call bodies. Execution21.post selects before for a failed call, tentative for a successful call, and the second post for seq. Nested4 cuts a nested Pool occurrence; AllCallsSucceeded excludes it in committed trees. Token scopes summarize their own b/a and do not expand their implementation body in the arithmetic or receipt projection. Their body endpoints and internal physical writes are intentionally unconstrained by Endpoints4/Frames4; AllCallsSucceeded still checks their flags. TokenEffects4 fixes the selected input domain, output width and decoded raw effect. Scope4 fixes per-call classification/debit exclusion. Frames4 fixes surviving direct selected writes. scopedReceipts16 fixes exact effective Token occurrences/ancestry once; deposits16/debits16 use those instructions rather than a supplied accounting result. All selected conclusion-dependent data endpoints are covered. Owners, lamports, unrelated keys, AccountInfo slices, signer lists, observed-root secondary logs and instruction data not used by instructionOp3 are intentionally unconstrained at Layer 2. They remain Layer 1/join realization duties, not implicit conclusions.

Superseded: AspisVaultPhysicalStatement6.lean at 9327060cddb and its whole-state rollback premise; left unchanged. AspisVaultPhysicalFixtures6.lean is retained historical work and not evidence for the corrected statement.
