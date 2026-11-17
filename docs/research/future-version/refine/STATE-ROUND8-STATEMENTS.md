# STATE round 8 — incomplete successful-root deliverable

Status: target not yet established.

To zk-73: **the requested successful-root marker-preservation theorem is not delivered**. No successful-root marker mutation witness has been compiled. The local results below must not be represented as either the all-handler invariant or the brief's source-finding stop condition.

The first mutation merged future-version, fast-forwarding cdb7a820a04 to 911ff799a6f. The lane remains aspis/state-20261117. P1-ACC round 34 was absent from that landing and from the later checked future-version tree. RuntimeFaithfulPool6 remains adopted. **RuntimeAtomic6 is named unadopted, with the owner, and unused.**

## Compiled local results

Full elaborated `#check` output, definitions and final axiom inventories are in [STATE-ROUND8-CHECKS.md](STATE-ROUND8-CHECKS.md). There is no `#check` for the requested root theorem.

- `fresh_target_excludes_marker8` instantiates round 6's fresh-planner exclusion at an actual indexed AccountInfo and the single named entry-owner observation. It excludes a nonzero decoded 208-byte marker from that planner's target. It does not exclude the System payer.
- `payer_marker_owner8` inverts the actual emitted payer check. If that indexed payer is an existing Pool-owned marker, then `solana_sdk_ids.system_program.id = .ok program`. It neither proves such a successful Pool root exists nor proves this equality impossible at every handler.
- `borrowed_token_excludes_marker8` connects an actual successful borrow, dereference and token parse to the physical bytes. A parsed token is 165 bytes, excluding a 208-byte marker. It is not yet connected to every computed handler transfer instruction.
- `checked_write_marker_frame8` proves full physical equality at every existing marker for an actual successful range-checked WRITE whose physical predecessor length is reconstructed by the reused borrow row and is not 208. `forest_image_sizes_exclude_marker8` discharges the arithmetic for 384 and 768. The general non-208 observation and the predecessor borrow instantiation remain explicit local obligations, not discharged handler facts.

## Single entry-owner hypothesis

`EntryOwner8` is **pending the soundness lead's round 34**. Its full statement is exactly the indexed round-7 equation:

```lean
∀ i account, Slice.index_usize accounts i = .ok account →
  account.owner = (state account.key).copied_owner
```

It is one named Prop-valued hypothesis, not an axiom or a new adopted runtime row. It means input serialization owner equals physical owner. No other new trust premise was adopted.

## Every premise and status

The complete typed statements in CHECKS retain all binders. Their assertions are:

| Premise | Status and full assertion |
| --- | --- |
| `eqRow` | Reused adopted SDK contract: `∀ p q, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq p q = .ok (decide (p = q))`. |
| `borrow` | Reused adopted byte boundary: `∀ a guard release bytes, AccountInfo.try_borrow_data a = .ok (.Ok guard,release) → Ref.deref guard = .ok bytes → bytes = (state a.key).copied_data.deref`. For the WRITE lemma, `state` is its physical predecessor, not automatically root entry. |
| `boundary` | Reused adopted checked-WRITE contract `AspisContracts.AccountWriteBoundary.poolWriteData post`; unchanged full definition at `../lean/refine/contracts/AccountWriteBoundary_poolWriteData.lean`. Its checked bounds and successful boundary constrain owner, lamports, replaced data, and every other key. |
| `entryOwner` | Single pending hypothesis above, pending the soundness lead's round 34. |
| `passed` | Local source observation: `Slice.index_usize accounts index = .ok account` (payer in the payer lemma). |
| fresh `accepted` | Local source observation: `processor.plan_fresh_program_pda account program expected bytes = .ok (.Ok preparation)`. |
| payer `accepted` | Local source observation: `processor.require_payer_and_system_program payer system = .ok (.Ok ())`. |
| `marker` | Local selected-account condition `ExistingMarker8 program state key`: Pool ownership and `page_bytes_are_zero = .ok false`, physical byte length 208, and existence of a successful emitted marker decode. This is not the broad Occupied predicate alone. No address-authentication conclusion is claimed for this new local definition. |
| token `read`, `deref`, `parsed` | Local source observations: successful borrow of the supplied account, successful dereference to `bytes`, and `vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token)`. Full types are printed in CHECKS. |
| WRITE `lengthRead` | Local source observation: `pair_forest.account_data_len_v1 account = .ok (.Ok len)`. |
| WRITE `nonMarkerSize` | Local arithmetic obligation `len.val ≠ 208`. Not a newly adopted premise; must be discharged from every actual handler target before a root theorem can use this helper. |
| WRITE `fit` | Local source guard: `pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true`. |
| WRITE `success` | Local source boundary observation: `account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())`. |
| `forestSize` | Local arithmetic condition `len = 384#usize ∨ len = 768#usize`, used only to prove non-208. |
| Remaining binders | Arbitrary typed states, source values, metadata, byte arrays, primitive interpretations and selected keys; no log-wide preservation or writable-disjointness premise. |

## Unclosed obligations

The System case still needs payer exclusion in its actual root context, in addition to fresh-target exclusion. The emitted payer check alone establishes System ownership. The source deliberately declares no static program ID (`programs/aspis-pool/src/lib.rs`, lines 3–6); the selected deployment/occurrence connection must not silently be replaced by `program ≠ System` as a new premise. A question asks for an already-adopted occurrence constraint. This is a remaining proof/connection obligation, **not a proved impossibility of the requested theorem and not a validator exploit**.

Independently, the computed token-account indices and address checks must connect every actual writable token key to its accepted entry parse. Every direct WRITE target must be excluded and its bounds justified at its actual fold predecessor, including created copies and root-page writes. None of those whole-handler obligations is discharged by supplying the local helper premises. Then the actual computed logs of AS8I, AS8C, AS8D and ASQ8 must be composed with round 7's verifier lemma and RuntimeFaithfulPool6. Sequence induction and NULLIFIER composition remain out of scope and open. MARKER-SIZE for the new marker remains P1-ACC's work.

## Validation and receipts

Only changed source snapshots were compiled through the unchanged round-7 compile script, fv_slot, X20, Lean 4.36.0-rc2, 60-second budget, default 8 GiB and zero swap. No unchanged Lean rerun, package replay, Rust build, emission, wallet action or key cleanup ran.

| Module | Final attempt | SHA256 | Wall | Peak RSS KiB |
| --- | --- | --- | --- | --- |
| AspisStatePayerBoundary8 | STATE1-r8-boundary-04 | `23dbbea772fc9d6a7bb9392947369a156723788301bdcc813d0afa26857c101f` | 0:07.16 | 4683536 |
| AspisStateWriteExclusion8 | STATE1-r8-write-01 | `a9f991a84610a62308c09e521631f0b2ff7d316cfd0662d8ec3f5ddedaae2ed5` | 0:04.16 | 4674084 |

All five attempts are preserved in COMPILES, including three failed, distinct source snapshots of the payer proof. Final files have clean exit-0 inventories without sorryAx. The receipt validator rejects planted wrong hashes, sorryAx inventories and nonliteral LEAN_PATH. Every compile record has the literal expanded path in LEAN_PATH, lean_path and command. REUSE freshly hashes 1,133 unchanged repository import sources against their existing receipts; it is not a coherent full-cache replay. No new external axiom names occur.
