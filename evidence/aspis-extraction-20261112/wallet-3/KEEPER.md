# Public-deposit keeper

Status: target not yet established.

The operator authenticates the canonical master and lane and checks their pool,
asset, mint, token program, domain and current index. For a missing page at index
zero or a page in its last two slots, `provision_step` draws a value-one operator
note targeting that public lane. The operator is outside user K3. The mandatory
`RetainKeeper` boundary stores its nullifier key/opening before an AS8D instruction
can be returned. Submit it, await finalization, then re-read. At index 254 it
needs two deposits: one fills the last slot, one allocates page 1 at index 255.
At healthy indices it returns None. A missing non-genesis page fails closed.
Never replan blindly after an unknown submission; reconcile the retained note.

The user path does not draw another user secret to choose a lane. The exact
check is `check_output_lane`: derive master and output lane from the request's
public nullifier; read the canonical Pool-owned lane; decode it; require matching
master/lane and the compiled next_pair_index; read its canonical current page;
validate canonical bytes/header, pool=lane, page and first sequence, filled =
slot+1 and retained root = lane root; require the next write fits this page.
Missing/full/corrupt pages return OutputLaneUnprovisioned. A keeper advance
invalidates the old live compilation, so recompile against the new snapshot
with unchanged payment fields and user secrets. Session preflight runs before
the prover; submission repeats it before funding or upload.

Rollover account flags are exact: the old full page is read-only; the newly
allocated page is writable. The original always-RW client flags caused the
local04 failure. The 256 KiB heap diagnostic did not change it. Both builders
now follow the frozen Pool's `validate_lane_current_page(..., false, ...)` and
`require_program_account` exact-writability check. No on-chain change.

The local fixture deliberately fills one lane all the way through rollover
using public AS8D deposits, rather than preallocating genesis history pages.
Public signed bytes and finalized metadata identify every deposit; private
keeper records bind each authority, public commitment/lane and position. The
failed local04 pool and the fresh corrected local10 pool are both retained.
The transfer/withdrawal missing-page transport test has an empty public trace;
local04 also observed a missing output page before any proof was generated.
local10's naturally drawn initial input/output lanes happen to coincide; its
first transfer exercises the rolled page, without filtering user secrets.

Recovery remains blocked. Every keeper note has value one; C1 and the pinned
single-input compiler require withdrawal>0 and change>0. There is no pair of
positive integers summing to one. Value two would recover one and still leave
one locked. A full-withdrawal compiler/protocol amendment with appropriate pin
checks, or explicit owner disposition of permanent retained keeper dust, is
needed. This lane changes neither rule and retains every authority and all rent.
