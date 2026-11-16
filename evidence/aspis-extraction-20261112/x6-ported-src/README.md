# X6 ported source evidence — REBUILD-X20 round 2

This directory contains all 1,392 Lean files read byte-for-byte from the build
host's `W/x6/ported-src` on 16 November 2026. `W` is
`/home/dombarker/project-offloads/future-version-20261111`. The original x6 tree
was read only: no source, key, object, permission or receipt there was changed.
No compiler was launched for this collection. This copy is evidence, not a
replacement model or a claim that the replay has passed.

The frozen merged source revision before this evidence commit is
`d98d93a516a633cad0b88a20458b1907b4816b0e`; the merged upstream revision is
`e72585ef954d69856fc9eba5d3baf7f0ca01b676`.

`provenance/module-manifest.json` lists each module, relative path, SHA256,
byte count and imports (nested comments removed). `host-inventory.json` records
independently collected source and `.olean` hashes. No objects are copied.
`input-hash-crosscheck.json` gives the per-module receipt comparison.

The original scope receipts under `provenance/receipts` do **not** record direct
per-module source input hashes. They cannot establish those hashes by themselves.
The retained compile driver records a recursive SHA256 key over the source
SHA256, import string and dependency keys. All 1,392 keys reproduce exactly
from this copy, and equal the successful `run/ok` markers. The 227 modules
marked `reused-x3-pass2` additionally match the explicit source hashes in
`run/pass2-src.sha`. The other 1,165 have result `0`. Each copied module has a
corresponding x6 object inventory entry. These are retained historical records,
not a fresh compile or a source-revision attestation from the original compiler.
The round-2 recompile from this committed copy remains the required new evidence.
Run `python3 provenance/verify.py` to repeat the hash/key checks locally.

Retained scripts and inputs are under `provenance`: x6 `bin`, `aspis-lib6`,
`carried-src` (the pre-port inputs), `chain-src`, `chain-src-d012`, closure
and compile tables, omit/drop lists and the retained trim logs. Historical port
diffs, classification, compile table and explanation already committed in
`native-library/port` are copied under `provenance/historical-port` at the frozen
revision. The x6 pipeline prepares the carried tree; it is not a script that
performs all later proof port edits. No retained single script applying those
port edits was found among x6's scripts or the host's top-level port/patch
script candidates. Those edits must not be represented as reproducible from a
nonexistent port script. The pre-port sources and recorded diffs are retained;
the exact final ported bytes are the authoritative inputs for the next replay.
Upstream L187/x3 source trees are referenced by the historical pipeline and
closure tables; they are not copied wholesale here.

Collection command error retained: the first tar request included nonexistent
`x6/run/records.tsv`, exit 2, exact stderr:
`tar: x6/run/records.tsv: Cannot stat: No such file or directory`
`tar: Exiting with failure status due to previous errors`.
The archive's existing members were recovered; subsequent collection of the
actual `result.tsv`, key/ok markers and receipts exited 0. This was a collection
error, not a compiler failure. No `records.tsv` is claimed as evidence.

Step B stop: evidence must land before a replay depends on it. No C–F compile,
rename candidate or axiom gate has run in round 2. Status: target not yet established.
