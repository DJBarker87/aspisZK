# VAULT-CONFIG round 1 — 17 November 2026

Status: target not yet established.

Scope: POOL-VAULT-CONFIG21 for the pinned AspisX2 Pool. Conservation belongs to STATE and is out of scope. Adopting any row is out of scope. No Rust, emitted Lean, Aeneas/library, or model definition was changed.

## Exact source results

`AspisVaultInitialization.as8i_configuration_checked` (namespace `AspisRefine.Pool.VaultConfig`, file `AspisVaultInitialization.lean:69`) connects a successful emitted AS8I to one of its two actual vault validators. `checked_existing` and `checked_copy` establish the canonical vault address, legacy Token program ownership, requested mint, authority equal to the computed canonical vault-authority PDA, amount zero, `has_delegate=false`, `delegated_amount=0`, `has_close_authority=false`, and `is_native=false` on the parsed observation.

**The literal statement “every AS8I creates a vault” is false.** The pinned Rust `processor.rs:948-967` accepts an already initialized canonical empty token account; `initialize_vault_account` returns immediately for `InitializedEmpty` (`974-989`). This case is compiled: `existing_plan_checked`, `existing_initialization_no_calls`, and `as8i_configuration_checked`. The other branch creates/allocates the canonical account, builds InitializeAccount3 with the canonical PDA as token authority, and validates the returned copy (`990-1021`); `new_initialization_checked` connects that branch to `checked_copy`. Initialization effects are not inferred from a function name or from unproved Token initialization behavior.

The source coverage is precisely the four handlers named in the brief; no complete-dispatch or previous-version theorem is inferred. The four original-runtime theorems `as8i_no_administrative_cpi`, `as8c_no_administrative_cpi`, `as8d_no_administrative_cpi`, and `asq8_no_administrative_cpi` are in `AspisVaultConfig21.lean`. Given a returned evaluation under **any** `PoolCpiRuntimeV1`, they produce its logged evaluation and prove that every record excludes legacy Token Approve (4), SetAuthority (6), CloseAccount (9), and ApproveChecked (13). The result covers both successful and returned Solana-error results. It is stronger than a vault-only restriction: no such direct Token CPI appears anywhere in those logs.

The call list is not a hypothesis. `AspisVaultLogSimulation` and unchanged `AspisPoolLoggedSimulation28` prove exact erasure back to the original handlers. `AspisVaultSourceCalls`, `AspisVaultSystemCalls`, `AspisVaultHandlerCalls`, and `AspisVaultTerminalCalls` follow the emitted binds, matches, runtime methods, builder equations, and returned state endpoints. Each of the seven runtime methods uses unchanged `AspisPoolLoggedRuntime28.appendCall`; the proof retains runtime error records. System calls carry their actual builder equations. Token data are proved to begin with 12 (TransferChecked) or 18 (InitializeAccount3) using the actual Vec operations. The deposit and withdrawal plans are derived from their source planners, not supplied as safe arbitrary plans.

The evaluator has no returned state/log for an outer Aeneas abort or divergence. The erasure equations preserve those results exactly, but the no-administration theorems do **not** claim a retained log of an unreturned prefix. An unconditional theorem about every issued CPI prefix, including such prefixes, is not established here. For the configuration invariant at committed initialized prefixes, aborted effects must be accounted for as unchanged/rollback effects by the named runtime interpretation below. This scope distinction is explicit; a returned-log theorem must not be advertised as a complete validator event-trace theorem.

## Persistence and the two adopted rows

`AspisVaultInvariant.pool_vault_configuration_invariant` composes **all** covered source handler logs in an interval using `SourceCall`, not a selected Pool call or a presumed singleton transaction. `SourceCall` stores actual emitted evaluation equations only. `source_call_safe` discharges its whitelist; `source_history_no_admin` discharges administration exclusion for the flattened history. No final invariant premise assumes delegate absence after execution or assumes the requested call list.

`AspisVaultPersistence.Image` contains configuration data only, including program ownership and live/closed status; amounts and lamports are absent. `CanAuthorize` deliberately overapproximates the legacy Token authority rule: if a delegate or close authority is present it allows any signer. Clean initialization removes both alternatives, leaving only the PDA. `Step` permits an unchanged image, an actual logged administrative instruction, or an externally authorized administrative change by a signer other than the PDA. The source whitelist excludes the second case; clean configuration plus SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21 excludes the third. `step_preserves` and `trace_preserves` prove the induction rather than storing it in a structure.

**`RuntimeFaithful31` remains an unadopted interpretation hypothesis**, as permitted by the brief. Its full definition and the `Step` constructors are printed/stated in `AspisVaultPersistence.lean:45-63`. It maps complete physical intervals to this configuration-effect relation. Instantiation requires the adopted SPL instruction/authorization semantics and runtime write, rollback, PDA-signature-origin and forwarded-signature rules. It must cover all effects, all Pool roots/ancestors and relevant prior deployed versions; it cannot silently omit a Pool invocation, treat an inherited signer as an unrelated signature, or equate failed physical transaction endpoints with the pre-state. Token-instruction decoding and deployed Token/runtime image identification remain release obligations of the adopted rows. No concrete validator interpretation, previous-version invariant, upgrade restriction, deployment account, or chain interval is proved here.

## Deployment/base check required

Because the source accepts an existing token account, a deployment must either supply faithful finalized AS8I read-back evidence for the creation route or inspect the actual canonical vault at the retained base slot. Check canonical pool/master and vault addresses and bumps for the deployed Pool id; program owner = the pinned legacy Token program; initialized account of the expected mint; token authority = the canonical vault-authority PDA; delegate=None; delegated_amount=0; close_authority=None; is_native=None. For an AS8I observation also check amount=0. A later retained base may have a nonzero amount: conservation is not this invariant. Record the slot, public addresses, decoded account bytes, program/runtime identifiers, and initialization signature if used. The copy/borrow observation must correspond to that physical state. Then instantiate `Configured` for that base and `RuntimeFaithful31` for the complete subsequent history. No such deployment check was run: the brief provides no deployed vault address or chain history.

## Hypotheses and trust boundaries

* Source execution equations and successful validators/planners: ordinary input/precondition evidence for the emitted functions; they are proved/extracted at the appropriate call sites. The log-calculus helper premises (`GoodLog`, `SafeIx`, `SafePlan`) are compositional intermediates and are discharged at final source callers, not release assumptions.
* `AspisContracts.SdkTypeModels.poolPubkeyEq`: existing HM-A external comparison contract, used to turn successful source comparisons into equality of canonical keys. Its unchanged X20 source/object receipt is in REUSE.
* Seven `AspisContracts.SdkInstructionBuilders.pool*` item contracts: create/transfer/allocate/assign and seeded variants address the System program. One new Prop definition per external item, no axiom. The external trust map assigns these items to SdkInstructionBuilders. These are weaker projections of their existing builder semantics, not a new vault-invariant trust row.
* `AspisContracts.SdkConstant.poolSystemTokenDistinct`: existing SdkConstant value contract separating System and legacy Token ids. The raw Pool constant is `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`; System is `11111111111111111111111111111111`.
* `RuntimeFaithful31`, source-covered history, physical interval/run, and a checked configured base: the named persistence/target preconditions permitted by the brief. They do not assert the inductive conclusion. The adopted SPL-LEGACY-EXEC21/RUNTIME-CUSTODY21 semantics justify the primitive effect interpretation; their concrete instantiation is not silently discharged.
* No PlatformWord64 or other word-width hypothesis was added. No width axiom appears in the final audit. The literal preparation discriminant inequality is width-generic. Source wrapping operations remain exactly the emitted operations: these log/effect refinements do not replace them with unbounded arithmetic or assert an arithmetic no-wrap theorem. Successful checked range/no-wrap equations remain those of the unchanged source-helper receipts where applicable.

The SDK contracts were checked against the **pinned dependency sources**, not GitHub main: `Cargo.lock` at `3df10bfced17` selects solana-system-interface 1.0.0 (crate checksum `94d7c18cb1a91c6be5f5a8ac9276a1d7c737e39a21beba9ea710ab4b9c63bc90`) and solana-sdk-ids 2.2.1 (checksum `5c5d8b9cc68d5c88b062a33e23a6466722467dde0035152d8fb1afbcdf350a5f`). The local registry sources show each listed builder passing System `ID` to `Instruction::new_with_bincode`: instruction.rs:406,431,621,631,815,1013,1019; sdk-ids lib.rs:66-67 declares the System id. Source paths are under `/Users/dominic/.cargo/registry/src/index.crates.io-6f17d22bba15001f/`. These checks support contract wording; they do not constitute adoption or a deployed-image measurement.

## Statements, axioms, and validation

The [theorem ledger](VAULT-CONFIG-20261117-THEOREMS.md) gives every public theorem's file:line, claim and limit. [STATEMENTS](VAULT-CONFIG-20261117-STATEMENTS.txt) contains the full final `#check @...` and `#print axioms` output for all 76 public theorems. [AXIOMS](VAULT-CONFIG-20261117-AXIOMS.json) lists every external axiom with its exact verified X20 trust row/declaration provenance. The final closure uses only propext, Classical.choice, Quot.sound and 61 pinned external declarations; no new axiom, sorryAx, ofReduceBool, or width axiom is present. No model was reshaped.

[COMPILES](VAULT-CONFIG-20261117-COMPILES.json) records all focused attempts, including failed proof drafts: exact target/command, committed source revision and hash, LEAN_PATH, exit, wall time, peak RSS, cgroup peak, swap, cap/admission evidence and printed axiom result. Full raw stdout/stderr remain in each named `W/receipts/<attempt>/` directory; the committed record retains log hashes and diagnostic summaries rather than duplicating long elaborator backtraces. The final-source map records one clean exit-0 receipt for each of 23 new Lean files. Every compile used FV_CAP_G=8, lean -j1 -M7000 -DElab.async=false, an 8 GiB cgroup with swap disabled, and a HOLD check before launch. Focused jobs were serialized; no package-wide/cold dependency build or unchanged full regression was run. The X20 final audit is the coherent import/axiom check for this lane, not the global frozen-manifest release replay.

The lane is `W/p0/vault`, overlay `W/p0/vault/objs-x20`. LEAN_PATH is that overlay followed verbatim by `W/p0/rebuild-x20/final/lean_path_verifier_bind.txt`, SHA256 `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`. No retired overlay is on the path. Adding the `contracts` namespace required references to 32 existing X20 contract artifacts so Lean namespace resolution could see them; these are symlinks to the read-only environment, not copied object trees. [REUSE](VAULT-CONFIG-20261117-REUSE.json) cites the unchanged dependency receipts, exact source hashes and object references, including the two unchanged round-28 logging files rebuilt in the fresh overlay. The lane footprint measured 43 MiB before the final record. No host file was deleted, and source replacement used staged `.new` files and rename.

Pinned source check before use: verifier Funs `7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3`, Types `83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40`; Pool Funs `af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13`, Types `dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35`. All four matched. The raw emissions remained read-only. The source revision pinned by the brief is `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`; the worktree base was `f3f1c2dab16`.

Final audit receipt: `VAULT-AspisVaultConfigAudit-1794933382797955000`, exit 0, wall 0:02.99, peak RSS 2743180 KiB, swaps 0. Maximum successful focused RSS across this run: 2984252 KiB. `review_landing.py` output is recorded in [LANDING](VAULT-CONFIG-20261117-LANDING.json): 23/23 clean X20 compile entries, no missing hashes, no unsound constructs or changes outside the permitted directories. Its older bind-overlay diagnostic is retired by X20 and is not a failure.

## Handoff

Established: source-checked initialization of the canonical vault configuration on both actual AS8I routes; exact original/logged returned executions and no administrative Token CPI for all four specified emitted handlers; induction of configuration preservation over a complete source-covered interval under named RuntimeFaithful31. Reused: unchanged pinned emissions, X20 environment and cached source-helper proofs with cited receipts. Validation: all 23 added Lean files clean in X20 and one final 76-theorem statement/axiom audit. Remaining: deployed base/history/runtime interpretation and an unconditional event-prefix theorem for outer Aeneas abort/divergence if the literal all-issued-CPI claim is required beyond committed configuration persistence. Next deliverable: instantiate the retained deployment base and RuntimeFaithful31 for STATE, and provide prefix/event semantics before advertising an all-event trace theorem. Conservation and row adoption remain out of scope.

Status: target not yet established.

## Lead review of round 1 (zk-11, 17 November 2026)

Accepted. 23/23 clean in X20; 76 statement and axiom audits. The call lists are COMPUTED, through the logging erasure (AspisVaultLogSimulation and AspisPoolLoggedSimulation28), and are not assumed. Proved:
- source-checked initialisation of the canonical vault configuration on BOTH actual AS8I routes;
- no administrative Token CPI (Approve, SetAuthority or CloseAccount on the vault) in any returned execution of AS8I, AS8C, AS8D or ASQ8;
- the configuration invariant composed over all covered source handler logs in an interval (pool_vault_configuration_invariant), with persistence conditional on the runtime row.
Update since the brief: RuntimeFaithful31 has been ADOPTED by the owner (17 November, item 7). Its general all-instruction form, RuntimeFaithfulPool6, is owned by the STATE lane, and "a failed transaction changes nothing" (RuntimeAtomic6) is with the owner. Persistence results conditional on RuntimeFaithful31 therefore rest on adopted trust for the terminal handler. For the other handlers, cite RuntimeFaithfulPool6.
The DEPLOYMENT CHECK (the source accepts an existing token account) is recorded exactly: canonical addresses and bumps; owner is the pinned legacy Token program; expected mint; authority is the vault-authority PDA; delegate None; delegated_amount 0; close_authority None; is_native None; and amount 0 at AS8I. That is a release/devnet observation item for the other lead.
Open: OUTER-ABORT prefixes. An aborted transaction leaves no returned log, so the no-administration theorem does not speak about unreturned prefixes. That is closed by RuntimeAtomic6 (a failed transaction changes nothing), pending the owner.
Next, round 2, ONE deliverable: restate the invariant citing RuntimeFaithfulPool6 for every handler, and RuntimeAtomic6 as a named hypothesis (pending the owner) for aborted transactions, so that the invariant covers every committed transaction.
Status: target not yet established.

## Round 2 — 17 November 2026

Status: target not yet established. **The requested full-transaction restatement is not established in this pass.** The accepted round-1 theorem is retained unchanged; its separate configuration-effect interpretation has not been replaced by the adopted endpoint row. Reporting deployment evidence as the only remaining obligation would be unsupported by the statements now on future-version.

Merged `origin/future-version` first (merge `36a41292ee377be1db92098e81c64757a597ed71`); read the lead review above and OWNER-DECISIONS item 7. The adopted terminal row is [contracts/RuntimeFaithful31.lean:68](../lean/refine/contracts/RuntimeFaithful31.lean#L68), `AspisContracts.RuntimeFaithful31`. The STATE all-processor row and failed-transaction row are actually defined in [AspisStateRuntime6.lean:28](../lean/refine/AspisStateRuntime6.lean#L28) and [:41](../lean/refine/AspisStateRuntime6.lean#L41), not in `contracts/` in this merged revision. They are imported unchanged, not redefined. RuntimeFaithfulPool6 is the STATE general instance of the adopted runtime class. RuntimeAtomic6 is a **named hypothesis pending the owner**, per this round's direction; no adoption is claimed here. Stale adoption/proposal wording in imported source comments does not override the owner record or this direction.

### Exact statement audit

The adopted terminal row says, for a selected successful root and an actual successful combined log, `root.post = Faithful31.fold unsigned signed verifier writePost root.pre log`. RuntimeFaithfulPool6 uses that same endpoint formula for a successful `process_instruction` log computed by STATE round 5. These cover the final account endpoint of their selected roots. Their supplied primitive post-state functions are explicitly not constrained by the endpoint definitions themselves. The existing [process_endpoint](../lean/refine/AspisStateRuntime6.lean#L65) computes the processor log and transports its fold under RuntimeFaithfulPool6; it does not prove configuration preservation.

The old `VaultConfig.RuntimeFaithful31` in [AspisVaultPersistence.lean:60](../lean/refine/AspisVaultPersistence.lean#L60) instead says that a complete physical interval projects to a `ReflTransGen (Step pda log)` configuration trace. Its `Step` includes authorization/configuration semantics. This is a different proposition from `AspisContracts.RuntimeFaithful31`. Adoption of the latter is not a proof of an implication to the former. Merely adding the new row as an unused hypothesis, renaming the old hypothesis, or assuming the desired fold invariant would not discharge this bridge.

There is also a transaction boundary beyond every selected root: `Transaction21.before` and `.entry` are deliberately distinct (fees/preprocessing). Root endpoint rows constrain neither this transition nor arbitrary non-Pool roots. Threading the root list does not connect BEFORE to ENTRY. This is a statement-level gap, not a claim that the validator changes vault configuration.

### Validated result and diagnostic

New file [AspisVaultTransaction2.lean](../lean/refine/AspisVaultTransaction2.lean), source commit `11fb9e98900`, SHA256 `6aabe0a2d5543778ee02b0192becf0d44d624673575aec83f224f0ea3e61b461`:

```lean
-- line 14; conditional transaction/configuration transport
failed_transaction_configuration
  (transaction : Transaction21)
  (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
  (failed : transaction.committed = false)
  (read : PhysicalAccountState → Image) (tokenProgram pda : solana_pubkey.Pubkey)
  (base : Configured tokenProgram pda (read transaction.before)) :
  Configured tokenProgram pda (read transaction.after)

-- line 31; carrier/interface diagnostic, not an emitted-source refinement
committed_before_unconstrained
  (transaction : Transaction21) (committed : transaction.committed = true)
  (before : PhysicalAccountState) :
  ∃ altered : Transaction21,
    altered.before = before ∧
    altered.instructions = transaction.instructions ∧
    altered.entry = transaction.entry ∧
    altered.tentative = transaction.tentative ∧
    altered.after = transaction.after ∧
    altered.committed = true ∧
    AspisContracts.RuntimeAtomic6 altered ∧
    (Thread21 altered.instructions altered.entry altered.tentative ↔
      Thread21 transaction.instructions transaction.entry transaction.tentative)
```

The first theorem closes the failed/aborted endpoint case **without a returned-execution or source-log restriction**. RuntimeAtomic6 supplies whole-state equality; `read` is an arbitrary projection, so this specializes to the actual vault observation without new decoding assumptions. Its hypotheses are exactly the named pending row, failure classification, and checked base; its other parameters are carriers/projections. It does not claim failed-prefix CPI logs exist.

The second theorem constructs `{ transaction with before := before }`. It retains the same possibly nonempty instruction list and all root endpoint/source facts, committed endpoint, and entry/tentative threading. RuntimeAtomic6 is vacuous for committed success. It has no assertion hypotheses beyond committed status. This demonstrates the missing preprocessing connection in this carrier; it is **not** a counterexample to on-chain vault safety or to either runtime row. No false emitted/model obligation is asserted, and no security target is weakened.

### Validation and unchanged receipts

[ROUND2-COMPILES](VAULT-CONFIG-ROUND2-COMPILES.json) contains both complete focused receipts, expanded X20 LEAN_PATH, source revision/hash, exact commands, exit status, wall time, peak RSS, swaps, scope admission, and cgroup limits. Attempt `VAULT-r2-transaction-01` exited 1 in 0:00.52, peak 956796 KiB: missing cached `AspisCombinedLog30` import, before proof elaboration. Added references to unchanged STATE/P1 X20 objects in the lane overlay; no object tree was copied. Attempt `VAULT-r2-transaction-02` exited 0 in 0:04.87, peak 4668796 KiB, swaps 0. Both used the smallest new module first, `lean -j1 -M7000 -DElab.async=false`, FV_CAP_G=8, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0, and a fresh prelaunch `p0/HOLD` check. Jobs were serialized; no package replay ran.

[ROUND2-REUSE](VAULT-CONFIG-ROUND2-REUSE.json) freshly hashes all 1,151 unchanged repository imports and cites matching receipt chains, with no missing hashes. In particular: the unchanged round-1 invariant/persistence/source proofs cite VAULT-CONFIG-20261117-COMPILES; STATE processor logging cites STATE round 5; RuntimeFaithfulPool6/RuntimeAtomic6 cite `STATE1-r6-runtime-01`; the adopted terminal contract cites `P1-ACC-r31-contract-2`. These are reused validations, not new compilations or an emission re-audit. The round-1 audit receipt remains `VAULT-AspisVaultConfigAudit-1794933382797955000`.

[ROUND2-AXIOMS](VAULT-CONFIG-ROUND2-AXIOMS.json) retains the complete statements and both `#print axioms` outputs. Both use `propext` plus pinned external types `solana_pubkey.Pubkey`, `AspisX2.alloc.rc.Rc`, `AspisX2.core.cell.RefCell`; the record links their exact verified trust rows/declarations and maps shortened printed names. No new axiom or forbidden proof mechanism is used. The full landing review is recorded in ROUND2-LANDING; only one new Lean source needs a new compile receipt.

### Remaining obligations and scope

1. Formalize the primitive configuration semantics of the already-adopted SPL-LEGACY-EXEC21 / RUNTIME-CUSTODY21 rows and derive the configuration-effect bridge for the actual combined CPI/WRITE log. The no-administrative-CPI theorem alone does not constrain arbitrary post-state interpretations, verifier descendants, or direct writes.
2. Compose the full transaction: connect preprocessing to the checked base; thread all successful roots with actual source/root identity; use adopted RuntimeFaithful31 for the terminal occurrence and STATE RuntimeFaithfulPool6 for every other Pool processor occurrence; account for non-Pool roots using the adopted authorization/custody semantics. This must discharge the old physical-interval interpretation, not retain it under a new name.
3. RuntimeAtomic6 remains named and pending the owner. Its conditional failed/aborted configuration consequence is now proved.
4. Deployment base evidence remains the exact recorded check above: canonical addresses/bumps, pinned legacy Token owner, expected mint, canonical vault-authority PDA, delegate=None, delegated_amount=0, close_authority=None, is_native=None, and amount=0 at AS8I; retained slot/account bytes/program-runtime identities/signature and faithful observation. The source may accept an existing account. No deployment observation was performed.

**Out of scope: conservation; the deployment observation itself.** The recorded check is a release input. The next concrete deliverable is the adopted primitive-effect/preprocessing bridge followed by the full-transaction invariant; only after those proofs can deployment base evidence be reported as the sole remaining release observation. Status: target not yet established.

## Lead review of round 2 (zk-11, 17 November 2026)

Accepted as partial. 1/1 clean in X20. Proved: the configuration is preserved by failed and aborted transactions under RuntimeAtomic6 (named, pending the owner), with no returned-log restriction.
Open for SUCCESSFUL transactions, two bridges:
(a) primitive configuration preservation: each fold step (Token transfer CPI, System CPIs, WRITEs, the verifier CPI) leaves the vault's authority, delegate, delegated_amount and close_authority unchanged;
(b) the link from transaction preprocessing to the checked base. This is the same input-serialization question as P1-ACC round 34's entry-owner clause, which is now with the owner.
Next, round 3, ONE deliverable: (a). Use the Token and System callee semantics already in the adopted RuntimeCpi class (corrected trust row, ASPIS-TRUST-ROWS-20261112.md:103) and SPL-LEGACY-EXEC21. Show that a TransferChecked from the vault changes only the amount fields; that System creates touch only newly created accounts; and that WRITEs touch only the Pool's own data accounts, never the vault's token data. Then the successful-transaction invariant, with (b) as the named entry-owner hypothesis (pending the owner, worded as P1-ACC round 34's clause).
Status: target not yet established.

## Round 3 — 17 November 2026

Status: target not yet established. **The requested primitive-to-fold deliverable is incomplete.** This round supplies a byte-operation lemma and a conditional physical WRITE lemma, not a proof that every entry of each computed successful Pool log preserves configuration. In particular, neither the old `VaultConfig.RuntimeFaithful31` effect-trace assumption nor a new preservation callback is used to advertise closure.

Merged `origin/future-version` first, fast-forward from `3559cf6ffe5` to `09eedc90322`; read the round-2 lead review and P1-ACC-ROUND34-ENTRY-OWNER.md. The adopted terminal endpoint row is `AspisContracts.RuntimeFaithful31`, and the other processors use `AspisContracts.RuntimeFaithfulPool6`. These endpoint equations still need their actual supplied primitive interpretations; endpoint fidelity alone does not impose callee behavior. The corrected RuntimeCpi row explicitly includes Token and System callee semantics. No claim that these semantics require new owner adoption is made.

### Exact new statements and their limits

New source: [AspisVaultPrimitive3.lean](../lean/refine/AspisVaultPrimitive3.lean), namespace `AspisRefine.Pool.VaultConfig.Primitive3`. Full elaborated statements and axiom sets are in [ROUND3-STATEMENTS](VAULT-CONFIG-ROUND3-STATEMENTS.txt).

* `replaceAmount_configuration`, line 33, is a **local list-operation theorem**. For every byte list of length at least 72 and every replacement list of length 8, replacing `[64,72)` leaves `take 64 ++ drop 72` unchanged. It does not assume the requested configuration equality. This operation retains the mint `[0,32)`, token authority `[32,64)`, delegate tag/key `[72,108)`, state byte 108, native tag/reserve `[109,121)`, delegated amount `[121,129)`, and close-authority tag/key `[129,165)`. `configurationBytes`, line 23, pairs this projection with the physical program owner. Unlike the old `Image`, this projection includes mint and the actual optional-key bytes. **The theorem does not prove that a particular CPI post-state equals this replacement operation.** That callee-to-post-state connection is still required.
* `input_key_ne_vault`, line 47, is a **conditional physical/source interface lemma**. Given the exact named entry-owner clause, a successful source slice-index equation, physical Token ownership of the vault at root entry, and an input account owner different from Token, that input's key differs from the vault key. It does not prove the source account's owner from a handler name.
* `input_write_vault_unchanged`, line 63, is a **conditional primitive WRITE theorem**, stronger than configuration preservation: the entire vault `AccountCopyV1` is unchanged. It uses the existing `AccountWriteBoundary.poolWriteData` contract; the entry-owner clause; the preceding input-index/owner facts; a writer-to-input key equality, covering refreshed copies; successful emitted WRITE; and its exact ordering, length and physical bounds. The frame conclusion is derived from the write contract after proving key inequality. **Those per-WRITE source facts and physical bounds have not been extracted for all computed handler logs here.** They are intermediate obligations, not new release assumptions that may be left on the requested final theorem.

The named entry hypothesis is `entryOwner : Primitive3.EntryOwner accounts root`, pending the owner. Its definition at lines 13–17 is exactly the displayed clause in P1-ACC round 34:

```lean
∀ (i : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo),
  Aeneas.Std.Slice.index_usize accounts i = .ok a →
    (root.pre a.key).copied_owner = a.owner
```

It covers every input position, including duplicates, for the same selected root's physical pre-state after preprocessing. It makes no preservation assertion, and does not identify `transaction.before` with `root.pre`. No new axiom, adopted row, structure carrying preservation, word-width assumption, or model change is introduced.

### Primitive audit and what is still unproved

The domain for preservation is an already initialized, clean, non-native vault, physically owned by legacy Token. The creation route of AS8I establishes configuration; its System assignment and InitializeAccount3 cannot be called configuration-preserving steps from an uninitialized account. The accepted round-1 AS8I proof already distinguishes that route from the initialized-existing route.

For TransferChecked, the adopted full Token semantics must be instantiated with the actual source and destination and the same invocation post-state functions that occur in `Faithful31.fold`. An owner-authorized debit with `delegate=None` leaves delegate and delegated amount unchanged; a credit does not update destination authority, delegate, allowance, native reserve, mint or close authority; self-transfer returns without a mutation. In contrast, **a delegated source debit can decrease `delegated_amount` and clear `delegate`**. Thus a theorem that TransferChecked preserves arbitrary source configuration would be false. The clean-base condition is essential; it must be propagated through the fold, rather than dropped or replaced with a callee-name assertion. The actual source/destination checked arithmetic is not proved by the new list lemma.

Reference inspection: [Token processor](https://github.com/solana-program/token/blob/main/program/src/processor.rs), `process_transfer`, and [Token state packing](https://github.com/solana-program/token/blob/main/interface/src/state.rs), `Account::pack_into_slice` and the COption packers. These describe the effect shape, not a measurement of the deployed image. The authority, mint, native and close fields are not assigned by transfer. Only the delegate-authorized branch assigns allowance/delegate; native transfers can also move lamports. For absent options, packing does not overwrite their unused payload bytes. The clean non-native owner-debit and destination packing therefore have the amount replacement shape proved above. This inspection is **not a new formal Token callee instantiation** and GitHub main is not represented as the deployment pin.

For System create/allocate/assign, callee semantics restrict data/owner mutation to the addressed creation/allocation/assignment target; System transfers and create payers can also change lamports. Therefore “only newly created accounts” must not be read as whole-account equality for the payer. A complete primitive proof must handle the assign-to-current-owner no-op as well as the System-owned target case, rule out a clean Token-owned vault as a mutated target, and retain the payer lamport effect. No System callee post-state instantiation was added this round.

For WRITE, the new helper derives preservation once the writer is tied to a non-Token-owned original input by key and the checked write bounds are supplied. Claiming that **all** emitted WRITEs satisfy these premises remains open. For the verifier, the stronger source-derived result already exists unchanged: `AspisRefine.State.Fold7.verifyTrace_fold7`, AspisStateVerifierFold7.lean:186, proves the actual computed verifier suffix leaves the **entire** physical account state unchanged under its SDK-meta, form-6 boundary, and runtime-frame contracts. Its unchanged source hash and `STATE1-r7-verifier-01` receipt are cited in ROUND3-REUSE, with its statement/axioms in STATE-ROUND7-CHECKS/AXIOMS. It was inspected and reused, not recompiled or newly proved here.

No requested field was found to be unspecified by the adopted **full** Token/System semantics on the clean initialized domain. Consequently this record does not assert a field-level semantic STOP or ask for a replacement trust row. The remaining work is to formalize and compose the existing callee semantics and source facts. The amount-list theorem by itself is not that work's completion.

### Successful fold invariant — statement of the remaining target, NOT a theorem in this landing

For the actual computed successful combined log `log`, let
`s₀ = root.pre` and `sⱼ₊₁ = Faithful31.effect unsigned signed verifier writePost sⱼ log[j]`.
Starting with the checked clean initialized physical vault at `s₀`, the required prefix conclusion is, for every `j ≤ log.length`,

```lean
configurationBytes ((Faithful31.fold unsigned signed verifier writePost
  root.pre (log.take j)) vaultKey) = configurationBytes (root.pre vaultKey)
```

The endpoint consequence is
`configurationBytes (root.post vaultKey) = configurationBytes (root.pre vaultKey)`.
Use adopted `AspisContracts.RuntimeFaithful31` for the terminal occurrence and adopted `AspisContracts.RuntimeFaithfulPool6` for the other actual processor occurrences, together with the exact named pending `entryOwner` hypothesis above. The primitive contracts must be the adopted RuntimeCpi Token/System callee semantics and SPL-LEGACY-EXEC21, plus existing write/read-back/frame/SDK contracts on the **same** interpretation functions. Source invocation/WRITE provenance, bounds and clean-prefix induction must be proved, not hypotheses storing the preservation conclusion. This landing does not supply that induction or those concrete callee instances and does not label this displayed target as established. Whole-transaction BEFORE/preprocessing and arbitrary non-Pool roots are not consequences of the owner-only clause.

### Validation and receipts

[ROUND3-COMPILES](VAULT-CONFIG-ROUND3-COMPILES.json) retains every focused attempt's exact source revision/hash, command, expanded X20 LEAN_PATH, exit, wall time, peak RSS, swap, admission, cgroup limits and complete output. `VAULT-r3-primitive-01` exited 1 (0:02.82, 4,666,136 KiB, swaps 0): two small list-calculation goals were unsolved. `-02` exited 0 (0:05.68, 4,678,536 KiB, swaps 0). After removing an unrelated preprocessing diagnostic and reducing imports, final `VAULT-r3-primitive-03` exited 0 (0:04.29, 4,649,112 KiB, swaps 0), without warnings. Final source revision `72d87ece89f`, SHA256 `4803dd1694992c122ece2c734c2a5a3d28ad064cc66add1be42cfa2b6523beed`. There was no unchanged regression rerun.

Each compile checked HOLD before launch and ran serially in FV_CAP_G=8 `fv_slot.sh`, with `lean -j1 -M7000 -DElab.async=false`, MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. The lane overlay remains `W/p0/vault/objs-x20`, followed by the exact X20 final path (path-file SHA256 `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`); no retired overlay was used. Footprint remains 43 MiB. Host source replacement used `.new` plus rename; no key, wallet, account, Rust, emitted source, library or model was modified or deleted.

[ROUND3-AXIOMS](VAULT-CONFIG-ROUND3-AXIOMS.json) audits all three final theorems. Accepted logical axioms are propext, Classical.choice and Quot.sound. The four pinned external declarations are Pubkey (SdkTypeModels/HM-A), Rc and RefCell (S2TrustedSdkBorrow), and write_account_data_v1 (AccountWriteBoundary); each retains its verified trust-map entry. No forbidden final axiom appears. [ROUND3-REUSE](VAULT-CONFIG-ROUND3-REUSE.json) freshly hashes 1,151 unchanged round-2 sources and cites their receipt chains, plus the unchanged STATE verifier proof. In particular, the original no-admin/init/persistence results retain VAULT-CONFIG-20261117-COMPILES receipts, the endpoint row retains `P1-ACC-r31-contract-2`, STATE runtime rows retain `STATE1-r6-runtime-01`, and failed-transaction configuration retains `VAULT-r2-transaction-02`. These are reused results, not a new full replay.

The four pinned emission source hashes and the X20 path hash were rechecked and matched the brief exactly; this recheck is not a new emission rebuild. The final statement/axiom checks ran as part of the smallest changed module compile; no package or manifest replay was launched. `review_landing.py HEAD origin/future-version` is recorded in ROUND3-LANDING.

**Out of scope: conservation; the deployment observation.** The next deliverable remains the requested actual primitive-callee/source-to-fold proof, including all WRITE witnesses and prefix induction, followed by endpoint transport under the two adopted fidelity rows with the exact named pending entry-owner clause. Status: target not yet established.

## Lead review of round 3 (zk-11, 17 November 2026)

Accepted as partial. 1/1 clean in X20. Proved:
- replaceAmount_configuration: replacing the amount bytes [64,72) leaves every other byte unchanged;
- input_key_ne_vault and input_write_vault_unchanged: a checked Pool WRITE leaves the whole vault account unchanged, conditional on the named pending entry-owner clause, worded exactly as P1-ACC round 34.
The record finds NO field left unspecified by the adopted full Token/System semantics on the clean initialised domain, so no field-level stop is needed. That is good news.
Open:
- instantiating the Token TransferChecked and System callee semantics with the actual fold post-functions;
- the source facts for EVERY emitted WRITE;
- the successful-fold induction.
Next, round 4, ONE deliverable: the Token TransferChecked instance. State the adopted Token transfer semantics as a Prop contract in contracts/, quoting the adopted RuntimeCpi Token row (ASPIS-TRUST-ROWS-20261112.md:103) exactly, with the same post-function that Faithful31.fold uses. Then prove that a TransferChecked from or to the vault preserves configurationBytes, using replaceAmount_configuration. System instances and the fold induction come later.
Status: target not yet established.

## Lead review of round 4 (zk-11, 17 November 2026)

Accepted. 1/1 clean in X20. contracts/RuntimeCpi_poolTokenTransferChecked.lean quotes the ADOPTED RuntimeCpi row and SPL-LEGACY-EXEC21 verbatim and is explicitly their byte-effect PROJECTION for clean, non-native TransferChecked, not a new adoption. I read it:
- the new amount is deliberately left unspecified;
- authority, mint and decimals checks are not claimed;
- delegated sources are excluded by Clean;
- the unsigned and signed post-functions are literally the fold parameters.
It has a satisfier and a concrete violator. Unsigned and signed configuration preservation are proved for transfers from or to the vault.
Release item: the record repeats SPL-LEGACY-EXEC21's own condition that the decoder and the deployed Tokenkeg image are linked to these semantics at release. That goes on the release deployment list.
Next, round 5, ONE deliverable: the System callee instances (create/allocate/assign with seed, and transfer). Project the adopted RuntimeCpi System semantics the same way; prove that they touch only their addressed targets, never the vault's token data or owner; and note where lamports change (payer and transfer), since the vault's lamports are not configuration fields.
Status: target not yet established.

## Lead review of round 5 (zk-11, 17 November 2026)

Accepted. 1/1 clean in X20; five axiom audits clean. contracts/RuntimeCpi_poolSystem.lean projects the ADOPTED RuntimeCpi System semantics, quoted verbatim, the same way as round 4. Proved for all seven invocation forms: each touches only its addressed fields, and preserves the vault's data and owner. It has a satisfier and a violator.
Retained: the adopted callee contract; successful-occurrence facts; physical non-System ownership of the vault (from the deployment check and the init routes).
Next, round 6, ONE deliverable: the source facts for EVERY emitted Pool WRITE. Each write_account_data_v1 call in each handler's computed log targets a Pool-owned data account (the master, lanes, markers or pages), never the vault, so that round 3's input_write_vault_unchanged applies to every WRITE.
Status: target not yet established.

## Lead review of round 6, and PAUSE for the X21 re-key (zk-11, 17 November 2026)

Accepted as partial. 12/12 clean in X20. Proved, for EVERY WRITE in successful computed logs of all four handlers:
- the source role of the target account;
- the checked source bounds;
- conditional vault exclusion.
The pending entry-owner clause is kept exactly as worded.
Open:
- the physical correspondence of predecessor ownership and length;
- coverage of rejected logs;
- the fold induction.
PAUSED. The pin moved on chain to 25693841f3e (POOL-R3A). The checkpoint and terminal handler paths these WRITE facts unfold are in the changed caller set, so further Pool-side rounds against the pre-R3A emission would be partly wasted. This lane resumes after the X21 cutover and the Stream A re-key pass, which will recompile rounds 1-6 against the R3A emission and list any failures.
Status: target not yet established.

## Lead review of round 7 (zk-11, 17 November 2026)

Accepted as partial. 1/1 clean in X21, the current pin. Proved: the actual terminal WRITE-suffix induction and its connection to the endpoint.
Open:
- configuration preservation over the CPI PREFIX: the Token, System and verifier CPIs before the writes, composing rounds 4-5 over the terminal log;
- the physical predecessor correspondence for the other handlers;
- the full RuntimeFaithfulPool6 composition.
EntryOwner and RuntimeAtomic6 remain named and pending.
Next, round 8, ONE deliverable: the terminal handler's CPI-prefix preservation, composed with round 7, giving the COMPLETE terminal-handler configuration invariant under RuntimeFaithful31. Other handlers come after.
Status: target not yet established.

## Lead review of round 8 (zk-11, 17 November 2026)

Accepted. 6/6 clean in X21, the current pin. The COMPLETE TERMINAL-HANDLER configuration invariant is proved:
  configurationBytes (root.post vaultKey) = configurationBytes (root.pre vaultKey)
for a committed successful terminal root, under the ADOPTED RuntimeFaithful31 and the recorded boundary contracts. EntryOwner is pending; RuntimeAtomic6 is pending in the separate rollback theorem.
I checked the new contract file. contracts/RuntimeCpi_S2TrustedSdkBorrow_signedCopySuccess (defined in AspisVaultSignedCopySuccess8) is the invoke-success PROJECTION of the existing Pool trust-map form 4 (RuntimeCpi + S2TrustedSdkBorrow, the account_write.rs signed-copy wrappers): a successful copy implies a successful invoke_signed. That is within the adopted account-write boundary class (owner decision of 12 November), not new trust.
Next, round 9, ONE deliverable: the same invariant for the OTHER handlers (AS8I, AS8C, AS8D) under the other lead's RuntimeFaithfulPool6, then the composition over any committed transaction.
Status: target not yet established.

## Lead review of round 9 (zk-11, 17 November 2026)

Accepted as partial. 1/1 clean in X21.
- Proved: successful processor-log classification.
- Interface countermodel: the Pool endpoint rows alone do not constrain ARBITRARY NON-POOL roots. A transaction may contain instructions of other programs, for example a direct Token instruction on the vault.
The AS8I, AS8C and AS8D equalities and the transaction invariant are not yet proved.
Direction: non-Pool roots are exactly what the ADOPTED custody rows cover.
- SPL-LEGACY-EXEC21: a Token instruction that changes the vault's authority, delegate or close configuration needs the vault OWNER's (or delegate's) signature, and round 1 proves the owner is the vault-authority PDA with no delegate.
- RUNTIME-CUSTODY21: a PDA signature comes only from its own program via invoke_signed, so a non-Pool root cannot supply it. Other programs cannot write the vault's token data either (RUNTIME-CUSTODY21, "token data cannot be changed directly by a different program").
Next, round 10, ONE deliverable: prove, from these two ADOPTED rows plus round 1's initial configuration, that NO non-Pool root changes the vault's configuration. That closes the countermodel's gap. The other Pool handlers come after.
Status: target not yet established.

## Lead review of round 10: a real FINDING (zk-11, 17 November 2026)

Accepted. The requested claim is FALSE as stated, and the counterexample is compiled on X21 (AspisVaultFreezeGap10). A direct Token FreezeAccount instruction, signed by the MINT's freeze authority (not the vault owner), changes byte 108 (the account state, Initialized to Frozen). configurationBytes includes that byte. Round 1's configuration allows the mint to have a freeze authority, and both adopted rows allow the transition.
What it means, and what it does not:
- This is NOT theft and NOT a soundness break. Freezing moves no funds and changes neither the vault's authority nor its delegate.
- It IS an AVAILABILITY finding. For any pool whose mint has a freeze authority, that authority (for example the issuer of a regulated stablecoin) can freeze the canonical vault. Every withdrawal and transfer from that vault then fails until it is thawed, so all deposits of that mint are locked. The Pool cannot prevent this; it is a property of the token.
- It belongs in the security contract under AVAILABILITY, kept distinct from soundness and custody (AGENTS.md section 1), and in the deployment check: record each pool mint's freeze authority, and treat a non-None authority as a named availability trust in that party.
Revision (lead ruling, recorded under AGENTS.md section 2 as an explicit split, not a quiet narrowing):
(i) the CONFIGURATION invariant covers the owner program, mint, authority, delegate, delegated_amount, close_authority and is_native, i.e. the custody-relevant fields, and EXCLUDES the state byte;
(ii) a separate FREEZE statement: the vault's state byte changes only by a Token FreezeAccount/ThawAccount signed by the mint's freeze authority, or never, if the mint's freeze authority is None.
Both are stated; nothing is dropped.
Next, round 11, ONE deliverable: (i) and (ii) for non-Pool roots, from the adopted rows, plus the deployment-check line for the mint's freeze authority.
Status: target not yet established.

## Lead review of round 11 (zk-11, 17 November 2026)

Accepted. 12/12 clean in X21. The split from the round-10 ruling is proved for NON-POOL roots. Round 10's counterexample is retained.
What is proved, for any non-Pool top-level root, with no Pool-ancestor exclusion premise:
- the custody configuration is unchanged (nonPool_root_split11, NonPool11:47);
- the vault's state byte is unchanged, OR the root contains a Token FreezeAccount/ThawAccount authorised by the matching mint's freeze authority (legacy Token's exact rule, multisig included);
- with an INITIAL mint freeze authority of None, both are equal (nonPool_root_initial_none11, FreezeAuthority11:51). Persistence of None is derived from the actual mint history, not assumed for every prefix.
The deployment availability check is recorded.
Every hypothesis is a projection of a row already in force. I checked the cited rows:
- RUNTIME-CUSTODY21 (origins of PDA signatures);
- RuntimeStackHeight (Pool row 66) and SdkConstant (Pool row 30), already in the Pool externals trust map;
- SPL-LEGACY-EXEC21 (persistence of a None mint authority).
Plus named domain preconditions (Canonical11, the canonical vault-authority address). No new trust.
Next, round 12, ONE deliverable: the custody-configuration and freeze statements for the Pool's own handlers AS8I (after initialisation), AS8C and AS8D, under RuntimeFaithfulPool6, reusing round 8's terminal pattern.
Status: target not yet established.

## Lead review of round 12 (zk-11, 17 November 2026)

Accepted. 8/8 clean in X21. Proved: the Pool's own handlers AS8I (after initialisation), AS8C and AS8D preserve the custody configuration bytes and the state byte, with Initialized and Frozen entries both covered, under the unchanged RuntimeFaithfulPool6 and recorded contracts. EntryOwner and RuntimeAtomic6 are pending as before.
I read the two new contract definitions in AspisVaultPoolEffects12.
- RUNTIME_CUSTODY21.poolForeign12: an invocation whose program is not the account's owner leaves its system configuration unchanged. This is the adopted row's "data cannot be changed directly by a different program".
- AccountWriteBoundary.poolFrame12: a write to key a leaves every other key unchanged. It is the frame part of the adopted write boundary, including rejected writes, and asserts nothing about the written key.
Both are projections, with no new trust.
Every root kind is now covered: the terminal handler (round 8), the other Pool handlers (round 12), and non-Pool roots (round 11).
Next, round 13, ONE deliverable: composition over any sequence of committed transactions. Given round 1's initial configuration, the custody configuration is constant, and the state byte changes only through mint-authorised Freeze/Thaw (never, when the initial freeze authority is None). EntryOwner and RuntimeAtomic6 stay named; failed transactions are covered only through RuntimeAtomic6.
Status: target not yet established.

## Lead review of round 13: VAULT-CONFIG composed (zk-11, 17 November 2026)

Accepted. 5/5 clean in X21.
committed_sequence13 (AspisVaultTransactionSequence13.lean:122). Starting from round 1's post-initialisation image, for ANY finite ordered sequence of committed transactions, each with any finite ordered mix of terminal-Pool, other-Pool and non-Pool roots:
- the custody configuration bytes equal the initial bytes at every root boundary;
- the state byte changes only at a mint-authorised Freeze/Thaw.
committed_sequence_initial_none13 (:142): with an initial mint freeze authority of None, the state byte is also constant. This uses ONE mint history across the whole sequence.
failed_transaction13 (:181): failed transactions, only under the pending RuntimeAtomic6.
New contract RUNTIME_CUSTODY21.preprocess13: transaction preprocessing changes no account's owner, and changes data only for System-owned accounts (the fee debit). I read it. It projects the RUNTIME-CUSTODY21 complete-trace paragraph already quoted in AspisVaultFreezeGap10. No new trust.
Retained, named: EntryOwner (pending owner); RuntimeAtomic6 (pending owner; failed case only); the round-1 post-check to physical link, and the physical deployment observation. Both of those last two are deployment items.
The lane is COMPLETE as a conditional source/runtime composition (rounds 1-13). It is not conservation, and not a deployment instance. Paused.
Status: target not yet established.

## Owner decision, 18 November 2026: pending rows ADOPTED (zk-11)

The owner said "agree with you on all" (OWNER-DECISIONS-20261118.md, recorded by the other lead). As a result, RuntimeAtomic6, EntryOwner, the System funding-owner row and RuntimeOwnerChange8 (corrected: Agave set_owner's three checks) are ADOPTED runtime rows, no longer pending. The mint freeze authority is ADOPTED as a named AVAILABILITY trust, recorded per pool.
This lane's results therefore hold under adopted rows only. They still depend on the deployment observations: the round-1 physical link, and the per-pool vault and mint-freeze checks, which the other lead is running with the in-place devnet Pool upgrade. This is a records relabel; no .lean file changes.
Status: target not yet established.

## Deployment observation, 18 November 2026 (cited with its scope; zk-11)

The other lead's read-only check, at future-version fdd926c5b76 (lead-pin-checks/devnet-vault-check-20261118/), slot 523544868, records the raw bytes and their decoding. All three devnet pool vaults of the FROZEN Pool 4hxEyoU8 match the custody configuration this lane proves invariant:
- owned by Tokenkeg;
- the expected mint;
- authority = the canonical vault-authority PDA;
- no delegate, delegated_amount 0;
- no close authority;
- not native.
NO mint has a freeze authority, so the availability trust is not exercised on devnet.
Scope limits:
(i) these are CURRENT states, not the post-AS8I initialisation image, so round 1's physical link at initialisation is still owed;
(ii) the devnet pools run the frozen-tree Pool, not pin 25693841f3e, so this observes the deployed configuration and does not instantiate the pinned theorems.
Status: target not yet established.

## Compiler-class evidence: R3A measurement LANDED (zk-11, 18 November 2026)

This replaces "owed" above. The Pool-ELF fidelity measurement on the R3A Pool (pin 25693841f3e, ELF 9bfa408a…) is lane F2-R3A, landed on future-version after 9299129f036: 354/354 agreement between emission and ELF, with no disagreement. The inputs were:
- the 327 head80 inputs;
- 9 checkpoints at 0-8 lanes;
- 18 withdrawals with canonical, wrong or zero caller hints.
That is the measured evidence for RuntimePoolOutcome3 and RuntimePoolNestedOutcome15, as instances of the adopted compiler/translation class.
Note from the measurement: the Pool REJECTS a wrong caller hint (InvalidVaultAuthority) and signs only with the canonical bump. Our theorems are about the emitted R3A source, which takes exactly that reject path, so no statement here assumes a wrong hint is ignored.
Status: target not yet established.
