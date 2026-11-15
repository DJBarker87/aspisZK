Gate (viii') account-sensitive (`../../host/fv_emit_rac_reasons.py`), run on the Mac (Python only, not a compile) on
three Pool LLBC files copied from the host, all four handlers, `--keep 64`:

- `viii-r-head-4dceeaab48e.*`: the head's emission (X7 4dceeaab48e, the head's sources): FAIL, 213 post-call reads,
  71 without a reason (F2's stale reads, the round 2d lengths, the payer's owner in initialize, the marker re-check
  and the token deltas in every page mode); no moved read; every account and every call's account list resolved
  (no analysis note).
- `viii-r-17ac974ab2e.*`: round 2f as reviewed by Stream C: no read after a call; 115 uses of values moved before
  the first call, 114 with a reason. The one without is the master's owner in the settlement's dispatch plan: on
  17ac974ab2e's settlement the analysis loses the identity of the accounts passed to the marker creation (they flow
  through that commit's value structures; see the analysis notes in the file) and then counts every passed account as
  possibly refreshed. The master is passed to the creation read-only, so this row is the analysis's imprecision, not
  a defect; the table is for information (the commit is superseded).
- `viii-r-093bd37aef4.*`: the fix before its emission-shape commit: pass, 190 post-call reads all with a reason, no
  moved read, no analysis note; 470 s, 1.3 GB peak RSS. This run used the script before it listed the owner-only
  element of `invoke_signed_copy_owner_and_account_v1` among the copies (that listing is the only difference).

The run on the final commit 43f80fd9d67 is the driver's gate (`../driver/`), with its teeth (the head and a planted
copy).
