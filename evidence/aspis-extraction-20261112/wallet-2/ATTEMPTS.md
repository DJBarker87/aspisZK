# WALLET-2 attempt ledger

Status: target not yet established.

Original commands, admission reservations, caps, limits, GNU time, exits,
stdout/stderr and memory events are retained in `receipts/NAME/`.
`scope_wall` records UTC epoch start/end; cgroup peaks include descendants.
No swap was allowed. Development failures are not release passes.
Historical intermediate development trees were not all committed. Their
exact full-source revisions cannot be reconstructed from the branch alone.
Mutation source/plant hashes are recorded separately. Final native-test
source is ff5d55f6979 plus the paired-example import fix; exact final files
are in SOURCE-MANIFEST.json. No Lean target ran; #print axioms is N/A.

| Attempt | Exit | Scope seconds | Cgroup peak MiB | Swap | Result / correction |
| --- | ---: | ---: | ---: | --- | --- |
| WALLET2-core-01 | 101 | 161.086 | 1123.1 | 0 | Core compilation: replaced nonexistent M31::new with checked canonical construction. |
| WALLET2-core-02 | 0 | 4.203 | 202.0 | 0 | 31 initial release unit tests passed. |
| WALLET2-deps-03 | 0 | 4.133 | 135.4 | 0 | Local Python dependencies and official spl-noop source acquisition. |
| WALLET2-noop-04 | 1 | 10.289 | 239.2 | 0 | Ancillary noop toolchain too old for edition2024; selected installed toolchain 3.1.13. |
| WALLET2-noop-05 | 0 | 37.904 | 547.0 | 0 | Official spl-noop release SBF build passed; pinned four binaries were copied unchanged. |
| WALLET2-build-06 | 101 | 8.024 | 166.0 | 0 | Example attempted private ledger field; use explicit held path. |
| WALLET2-build-07 | 0 | 6.028 | 144.5 | 0 | Example release build passed. |
| WALLET2-local-08 | 1 | 60.453 | 22.1 | 0 | Validator log/quiet startup configuration prevented health; fixed launch. |
| WALLET2-build-09 | 0 | 9.028 | 167.3 | 0 | 36 unit tests and example build passed. |
| WALLET2-local-10 | 1 | 60.382 | 1192.3 | 0 | Validator Rayon threads hit TasksMax256; restrict own CPUs/thread count, no cap increase. |
| WALLET2-build-11 | 0 | 11.015 | 166.4 | 0 | 37 tests and example build passed. |
| WALLET2-local-12 | 101 | 69.139 | 1573.5 | 0 | Registry immutability check exposed Agave CLI none metadata bug; explicit immutable loader-v3 genesis. |
| WALLET2-plants-13 | 0 | 64.652 | 158.0 | 0 | Eleven compiled mutation FIRE/PASS pairs. |
| WALLET2-build-14 | 0 | 5.531 | 150.1 | 0 | Immutable genesis example build passed. |
| WALLET2-local-15 | 101 | 82.944 | 1623.0 | 0 | Registry activation horizon expired during finalized setup; lengthened schedule. |
| WALLET2-build-16 | 0 | 3.468 | 149.2 | 0 | Resumable exact-message setup build passed. |
| WALLET2-local-17 | 101 | 6.533 | 1562.8 | 0 | Registry scheduling exceeded default compute budget; request 1.4M units. |
| WALLET2-plants-18 | 0 | 7.938 | 150.8 | 0 | Two sampler/filter compiled FIRE/PASS pairs. |
| WALLET2-build-19 | 0 | 3.897 | 149.1 | 0 | Updated example release build passed. |
| WALLET2-local-20 | 101 | 107.598 | 1717.4 | 0 | Verifier buffer seed was 33 chars; shortened to supported length. |
| WALLET2-build-21 | 101 | 0.498 | 112.5 | 0 | Missing test constant import; corrected. |
| WALLET2-build-22 | 0 | 4.888 | 153.0 | 0 | Real OS nonce-refusal focused test and release example build passed. |
| WALLET2-local-23 | 101 | 32.420 | 1605.6 | 0 | Deposit/checkpoint exceeded default compute budget; explicit 1.4M request. |
| WALLET2-loaded-24 | 1 | 29.211 | 16.5 | 0 | Loaded-program query attempted after validator stopped; unavailable, not a hash mismatch. |
| WALLET2-build-25 | 0 | 2.227 | 147.4 | 0 | Example compiled; accidental changed already-finalized setup message corrected before next run. |
| WALLET2-build-26 | 0 | 2.098 | 147.3 | 0 | Corrected exact-resume example compiled. |
| WALLET2-local-27 | 101 | 134.487 | 2293.9 | 0 | Real transfer pair completed; LUT current confirmed slot not an ancestor. Added finalized recent_slot. |
| WALLET2-slot-28 | 0 | 5.945 | 161.5 | 0 | Recent-slot compiled FIRE/PASS and build. |
| WALLET2-local-29 | 101 | 531.214 | 2732.5 | 0 | Deliberate failed terminal finalized, fresh reproof generated; registry program ID misused as account. Keys/accounts retained. |
| WALLET2-registry-30 | 0 | 6.453 | 161.1 | 0 | Canonical registry-account role compiled FIRE/PASS and build. |
| WALLET2-local-31 | 101 | 192.069 | 2600.1 | 0 | Pending refund recovery; proof reached verifier but insufficient default heap. Added required 256KiB. |
| WALLET2-heap-32 | 0 | 10.845 | 219.6 | 0 | Heap compiled FIRE/PASS and build. |
| WALLET2-local-33 | 101 | 887.034 | 3072.4 | 0 | Transfer and withdrawal finalized and their proof/table/base refunds completed. Final global verifier CLOSE lacked heap; retained buffer for correction. |
| WALLET2-crypto-34 | 0 | 3.842 | 220.2 | 0 | Independent cryptography reference dependency and public commitment utility built. |
| WALLET2-guards-35 | 101 | 11.812 | 156.4 | 0 | Two guard compiled FIRE/PASS pairs; subsequent examples compilation failed after an import cleanup. Restored required import. |
| WALLET2-build-37 | 0 | 3.906 | 223.5 | 0 | Corrected examples release build passed. |
| WALLET2-finalize-38 | 1 | 74.249 | 1753.2 | 0 | Finalization-only closed verifier buffer and pending accounts, checked balances and wire scan. Scope exit1 because independent auditor used wrong presence byte; fixed from pinned source. |
| WALLET2-size-39 | 0 | 1212.861 | 3072.7 | 0 | Prespecified twenty release proof calls, five alternating pairs/type, no funding/submission. See SIZE.md. |
| WALLET2-final-tests-40 | 0 | 3.517 | 164.0 | 0 | One final complete release run: all42 unit tests passed; resolved feature graph recorded. |
| WALLET2-audit-41 | 1 | 0.186 | 22.4 | 0 | Independent reference audit used wrong header endian expectation; corrected from pinned .to_be_bytes encoder. |
| WALLET2-audit-42 | 0 | 0.262 | 35.4 | 0 | Independent reference audit passed all10 recorded ciphertext payloads and plants. |
| WALLET2-export-43 | 125 | 0.064 | 2.2 | 0 | Driver invocation passed timeout twice; exit125 before audit. Corrected command44. |
| WALLET2-export-44 | 0 | 1.783 | 28.7 | 0 | Offline export confidentiality audit; no proving, RPC or funding. |

Attempt36 was not launched: its chain stopped on35. All actual names are
within the80-attempt budget. No OOM-killed job was rerun with a larger cap.
The proof scope has a progress/resource review in
`public/size-resource-review.json.log`. The four pin ELFs were not rebuilt.
Only the separately identified ancillary SPL noop was built.
