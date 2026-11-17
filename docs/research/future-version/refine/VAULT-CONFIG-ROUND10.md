# Round 10 — non-Pool configurationBytes obligation stopped

**The requested universal equality is false on the stated initial domain.** A direct legacy Token `FreezeAccount` can change the vault's account-state byte using the mint's freeze authority. It needs no signature from the token owner, delegate or Pool PDA. `configurationBytes` retains this byte. The two adopted custody rows permit this transition. No false signer contract or new trust is introduced.

This is the **Round 10 append by continuation** to [VAULT-CONFIG-20261117.md](VAULT-CONFIG-20261117.md), following rounds 4–9's new-files-only convention. The original record remains unchanged. Read the lead's round 9 review at lines 277–288. Merged `origin/future-version` first, fast-forward from `cdb351e0bfd` to `48bc8ba4e0a`. This record corrects the proposed inference from owner/delegate/close authorization to the broader byte projection; it does not silently narrow the requested statement.

## Why the initial domain permits the transition

At Pool pin `25693841f3e`, `programs/aspis-pool/src/vault.rs:159–176` parses a mint's freeze-authority COption and discards the result. A well-formed `Some` is accepted; `None` is not required. `LegacyMintV1` contains only supply and decimals. The round 1 `checked_copy` / `checked_existing` results establish canonical token ownership, vault authority PDA, zero amount, and `Clean`: no delegate, zero delegated amount, no close authority and non-native. They impose no absence of mint freeze authority. The token parser checks state=Initialized at `vault.rs:187–217`; the account-state offset is 108, with Initialized=1 (`vault.rs:34,44`). `processor.rs:919–945` checks the initialized empty vault copy without a mint freeze-authority exclusion.

Take such an initialized, non-native vault of a mint having an ordinary signing freeze authority. A direct Token root supplies the writable vault, matching mint and that signer. The Token processor validates the **mint** freeze authority, changes account state from Initialized=1 to Frozen=2, and packs the account. Program ownership, token authority, delegate, native reserve, delegated amount and close authority remain unchanged. With absent optional fields initially zeroed, the other serialized bytes remain identical. Amount may remain zero. This is permitted ordinary Token behavior, independent of a Pool invocation.

Primary reference: [legacy Token processor at reference revision 3d53b934b90d5b5d5716553fbcbf63aa20a07c70, lines 713–753](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L713). Its `process_toggle_freeze_account` checks the source's non-native status and mint identity, then validates `mint.freeze_authority` at lines 734–743 and writes the account state at 745–751. [State packing, lines 151–179 and enum 183–196](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/interface/src/state.rs#L151) places this byte after 32+32+8+36 bytes. [ROUND10-SOURCES](VAULT-CONFIG-ROUND10-SOURCES.json) records reference/source hashes. This upstream revision documents the already-adopted SPL semantics; it is **not** asserted to be the measured deployed Tokenkeg image. No deployment query, validator fixture or transaction was run.

The entire operative SPL-LEGACY-EXEC21 paragraph and both RUNTIME-CUSTODY21 paragraphs are quoted **verbatim** in [AspisVaultFreezeGap10.lean](../lean/refine/AspisVaultFreezeGap10.lean:11). Freeze is consistent with full SPL state-transition semantics; it changes none of the authority/delegate/close fields covered by the brief's narrower authorization statement. The writer is Token itself, and no PDA signature is originated, inherited or forwarded. Thus the runtime ownership and signature-origin clauses also hold.

A contract saying that **every** `configurationBytes` change requires the vault owner's/delegate's signature is not a projection of those adopted rows. The permitted freeze transition is its violator. Identity is a structural satisfier of such an exclusion but does not implement the full Token semantics. Installing that exclusion to prove the target would add false trust. Per the binding false-obligation STOP rule, this round does not create the requested contracts/satisfier/violator package or claim a non-Pool invariant. Authority/delegate/close preservation is a different, narrower target; it is not substituted here.

## Exact Lean claims and hypotheses

[ROUND10-STATEMENTS](VAULT-CONFIG-ROUND10-STATEMENTS.md) contains every full statement, numbered source and final `#check` / `#print axioms` output. These are local symbolic byte lemmas, not a source-to-validator refinement or a deployed-execution theorem.

- `state_visible10`, file line 66: for any account copy whose bytes are `front ++ [state] ++ tail`, with `front.length = 108`, byte 100 of the existing `configurationBytes` data projection equals `state`. Hypotheses: the prefix length and the representation equation. The eight excluded amount bytes account for the offset shift. No custody behavior is assumed.
- `freeze_changes_configuration10`, line 77: for any before/after copies with the same 108-byte front and 56-byte tail and state bytes respectively 1 and 2, their `configurationBytes` differ. Hypotheses: the two lengths and two representation equations. Tail length fixes the standard 165-byte shape but is unnecessary for the inequality itself. No signature or configuration-difference hypothesis is present.
- `freeze_copy_exists10`, line 96: from **any** supplied initialized 165-byte pre-copy in that shape, construct an after-copy with identical program owner and lamports, identical front and tail, state=2, and different `configurationBytes`. Hypotheses: the two lengths and pre-copy representation equation only. Vector boundedness follows from the pre-copy's existing bound; no platform-width assumption is added. No post-copy difference is assumed.

All data arguments are universally quantified. These counterexample-shape preconditions are representation facts, not claimed release assumptions or a successful opaque Token call. For an actual initialized canonical vault they leave the mint, PDA authority and all clean fields arbitrary and unchanged. The source/row analysis above identifies the permitted Token transition with that byte shape. The Lean file alone does not prove an opaque parser/SDK contract instance or validator execution.

## Validation and evidence

[ROUND10-COMPILES](VAULT-CONFIG-ROUND10-COMPILES.json) retains all four attempts, exact source revision/hash, commands, expanded LEAN_PATH, complete receipt files, limits, admission, wall time, peak RSS, swaps and axiom outputs. The smallest changed module alone was compiled; no package replay or unchanged regression ran.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| VAULT-CONFIG-r10-freeze-01 | 1 | 0:01.66 | 4655476 | 0 |
| VAULT-CONFIG-r10-freeze-02 | 1 | 0:01.80 | 4667828 | 0 |
| VAULT-CONFIG-r10-freeze-03 | 1 | 0:01.74 | 4667472 | 0 |
| VAULT-CONFIG-r10-freeze-04 | 0 | 0:01.73 | 4677260 | 0 |

Failures were a reserved binder and explicit vector/slice dereference elaboration; each retry changed source. Final source revision `a27e1ab4697`, SHA256 `10ff46fd6e87ad1f9187065c1c411aaa530844b5ddfb7738b857692e35ed133b`. Receipt `W/receipts/VAULT-CONFIG-r10-freeze-04/`. Every launch checked HOLD immediately beforehand and used `FV_CAP_G=8 bash W/fv_slot.sh <attempt> 300 bash W/p0/vault/round10-run.sh`, then `lean -j1 -M7000 -DElab.async=false`. MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0; no OOM event. Lane footprint 118,224,138 bytes.

The X21 path is `W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)`. The fresh X21 lane overlay is ahead of `x21env/joint/out`; the two re-key roots were read-only. No retired lane or X20 program objects were used. [ROUND10-REUSE](VAULT-CONFIG-ROUND10-REUSE.json) records raw Pool 4d5140e0925 hashes, unchanged direct dependency `AspisVaultPrimitive3` source/object hashes and accepted round 9 transitive evidence, plus comparison of all sealed program objects with `REKEY-X21-20261117-round6/FINAL-GUARD.json`. No object tree was copied.

[ROUND10-AXIOMS](VAULT-CONFIG-ROUND10-AXIOMS.json): every new theorem uses only `propext`, `Classical.choice`, `Quot.sound`, and emitted `solana_pubkey.Pubkey` (SdkTypeModels / HM-A, exact external declaration and trust-map row retained in the audit). Failed attempts' elaboration placeholders are retained as failures; none occurs in the final exit-0 audit or committed proof. No new behavioral trust hypothesis or axiom is used.

Landing review evidence: [ROUND10-LANDING](VAULT-CONFIG-ROUND10-LANDING.json). This is a branch/evidence check, not acceptance of the unproved target.

## Handoff

Established: symbolic state-byte visibility, configuration inequality for Initialized→Frozen, and construction of a same-owner/same-lamports post-copy retaining every other byte. Adopted full Token semantics permits that transition using a mint freeze authority; initial configuration does not exclude it. The requested universal non-Pool configurationBytes theorem is stopped as false, with no silent weakening and no new trust. Round 9's countermodel gap is not closed by the proposed inference.

Validation run: one focused X21 module, final exit 0 under the prescribed cap, three final axiom audits; earlier failed changed-source attempts retained. Reused: accepted re-keyed direct/transitive dependencies and sealed X21 program objects. No deployment or runtime validation run.

Next deliverable requires an explicit lead decision: retain byte equality and establish a mint-freeze exclusion from the release domain/history, or authorize a narrower custody-field projection while separately tracking frozen state. Neither change is made here. AS8I/AS8C/AS8D equalities (next), conservation, and the deployment observation are out of scope.

Status: target not yet established.
