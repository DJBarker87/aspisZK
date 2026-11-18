# Round 8 — incomplete deposit Layer 1 work

18 November 2026. Status: target not yet established.

**The requested one deliverable is not established.** No Layer 1 theorem,
whole-premise joint satisfier, or compiled section-6 check is supplied by this
record. No clause of PhysicalTransaction is newly discharged. This is an
incomplete-work handoff, not an assertion that the obligation is false, a
new trust-row finding, or a STOP justified by the standing ruling.

This is a new-file addendum to BORROW-FIX-20261118.md. The round's instruction
that no old file be edited is respected; the existing record is unchanged.

## Selection and inspection

Deposit was selected because it has no verifier CPI and existing source-local
call/log/write decomposition tools. The inspected candidate satisfier branch
is ExistingSamePage: the emitted constant
FOREST_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT is 8 (Funs:14707), with token_start=3
(Funs:18524). Its settlement supplies five infos, reordered by
exact_transfer_account_infos_v1 (Funs:19389-19417) from token-slice order
mint, source, authority, vault, Token program into source, mint, vault,
authority, Token program. The copy indices are 0 and 2.
This branch choice has NOT been proved jointly satisfiable with every Layer 1
premise, and is not a restriction silently applied to a claimed whole-deposit
theorem.

Read: repository AGENTS.md in full; round-7 record and lead review;
BORROW-FIX-ROUND7-20261118-evidence/LAYER1.md; the complete join statement;
PoolBorrowCarried, EntryData, EntryLamports, EntryOwner, occurrence copy
contracts, amountEffectAt, stackHeightAt; and the complete round-2
EMITTED-SITES.md. Inspected the source-local deposit helpers and their
hypotheses. The old physical-settlement wrappers retain superseded global
borrow/copy premises and were not applied. The round-7 physical-sequence
satisfier and round-1 interface satisfier were not treated as an emitted
handler satisfier.

The installed read-only X21 files were checked directly on the build host:

| File relative to W | SHA256 |
|---|---|
| x21env/joint/src/AspisX2/Funs.lean | 610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc |
| x21env/joint/src/AspisX2/Types.lean | 1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8 |

Pin: 25693841f3e. All Funs line references below refer to that file hash.
The existing runner and reference overlays were inspected; no compiler was
launched. No unchanged compile is credited or repeated.

## Section-6 source readings only

These readings do not constitute the requested compiled handler check.

1. Final deposit writes: lane and page lengths are obtained before the lane
   write (18794-18812). After that write succeeds, the handler calls
   write_root_page_v1 (18814-18815). AppendOne writes its root range and,
   on success, its filled range (18666-18675). The deposit handler then
   returns the write result (20451-20454). These displayed suffixes contain
   no data/lamports handle reread. A full alias-aware handler theorem remains
   unproved.
2. Settlement validates bytes from the returned source/vault copies
   (19443-19449). validate_exact_deposit_delta_v1 parses these supplied
   slices (19245 onward); it does not obtain post amounts by borrowing the
   original account handles. Full preparation/entry/copy/frame composition
   remains unproved.
3. The displayed settlement definition has one invoke_copy_two_v1 site
   (19438-19440). ExistingSamePage preparation returns immediately without
   a CPI (18260-18262). This is a source reading; the exact single-call
   compiled statement has not been added. Fresh preparation branches and
   equality of their complete call tuples have not been discharged.
4. process_instruction clears return data before the stack check
   (29775-29778). Its second clear is conditional on an error result
   (29794-29800). A successful deposit has no verifier return-data boundary
   in the displayed handler (20412-20460). No compiled accepted-path
   return-data enumeration is claimed.
5. Clock/rent call counts through the dispatcher have not been discharged.
6. A full transitive allocation-outcome inventory, including abort prefixes,
   has not been discharged. Successful System-builder bytes and their
   allocation-dependent success must remain distinct as join section 3
   requires. No allocation success was added as a fixed cross-execution row.

## Unfinished first obligation and scope

The next required work is the **whole-premise one-execution satisfier** on a
supplied real-width slice. It must establish the emitted deposit success and
its actual post-settlement lane/page writes together with carried entry reads,
entry lamports, the one reached copy/amount contracts, write boundaries,
accepted height, and every reached fixed SDK/std contract. Neither a source
handler success assumption nor a physical sequence fixture establishes this
existential. No list of SDK successes for such a complete witness has yet
been proved sufficient here.

Because that first obligation remains unproved, there is no new theorem
statement, hypothesis classification table, axioms output, or compile receipt
to report. There is no proved inconsistency among the adopted hypotheses,
and no request to strengthen a row. The obstruction reported here is
unfinished proof work, not an unavailable adopted hypothesis.

Out of scope: the other execution kinds; the verifier's own Layer 1 theorem
and Pool-verifier identification; STATE-RAW, VAULT-CONFIG and P1-ACC consumers;
installing the corrected failed-transaction relation; deployment observations.
No suspension is lifted. No Rust, emitted Lean, model, Aeneas, key or wallet
was changed.

## Validation

The lead branch was fetched and merge attempted first; Git reported already
up to date. Starting source revision:
1392b889b27ab75f3c87ef79900ef30043962cca. Lead base:
eecb4ce168f5c02aa2e3ec16c19a338a5f5b1ce2.
No Lean compile ran; existing receipts were inspected only for context.
The landing review result is recorded in the new round-8 evidence directory.
A landing exit 0 checks repository admission, not completion of this round's
mathematical deliverable.

Status: target not yet established.
