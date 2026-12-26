# R13 wallet encodings, recovery and oracle queries

The [PIN-6 client translation](xclient6/raw/AspisV2Client/Funs.lean) includes the functions that convert ten M31 words to and from 40 bytes. I proved that the translated encoder produces the wallet model's bytes and that the translated decoder and the model agree on every input, including rejection. For the surrounding wallet functions I proved properties of Lean models and compared the Rust functions with test cases drawn from those models.

## Encodings

Each M31 word occupies four bytes in little-endian order. The reader rejects a word greater than or equal to \(2^{31}-1\). The [note reader](../../v2-browser-wallet/src/envelope_v2.rs#L141-L171) checks the eight header bytes, then reads the owner, value, asset and salt in order. In the model a value must be below \(2^{30}\), and the asset and every word of the owner and salt must be below \(2^{31}-1\). For any 96 bytes and any opening in these ranges, decoding returns that opening if and only if encoding the opening gives those bytes.

The [viewing-key reader](../../v2-browser-wallet/src/keys_v2.rs#L647-L751) trims the input before parsing. For version 2 the prefix determines the flag and whether the payload includes a 32-byte tag key. Each owner table starts with a two-byte little-endian count. The reader verifies the four checksum bytes and rejects trailing data. I proved the round trip and exact acceptance condition for each prefix, with a common checksum function and the library contract for unpadded Base64url. The older incoming format has a separate decoding rule. Exporting a legacy import in version 2 changes the text.

The [invoice reader](notices/notice.rs#L73-L89) compares the context digest literally, then reads a 32-byte handle and a 1,216-byte public key. I proved that the model accepts precisely the strings that normalise to the issuer's encoding, given the binding digest and the public-key validity predicate. The Rust reader accepts upper-case hex in the handle and key. It also accepts a leading plus in a pair of characters because it calls [u8::from_str_radix](../../v2-browser-wallet/src/local_payment_v2.rs#L105-L119). For example, `+A` and `0a` both decode to ten. I retained both spellings in the tests.

## Recovery from decoded records

In the [TreeV1 scan](../../v2-browser-wallet/src/scan_resolve_v2.rs#L107-L192), an address match can extend either owner table. The model retries the whole list when a table grows, keeps the high-water mark and starts each pass with empty result lists. The sum of the table lengths increases on each retry and has an upper bound of \(2^{20}+(2^{20}-65536)\). I proved termination and equality of the final pass with a single classification against the final tables. Each returned spending key has the owner recorded in the opening. A matching payload suppresses later public candidates for the same event. A public candidate that occurs earlier can survive alongside the payload.

For [spent inputs](../../v2-browser-wallet/src/history_v2.rs#L148-L166), I proved that the two successive map updates agree with reverse searches. The last decodable commitment for a tag wins, then the last event for that commitment wins, even if its slot is earlier. For [disclosures](../../v2-browser-wallet/src/history_v2.rs#L375-L454), the model concatenates the static, writable and read-only account lists. After the package checks, the instruction loop returns a match exactly when every earlier instruction was skipped. A missing field or a base58 error stops the search if the wallet reaches the corresponding read. The model takes decoded payment fields and the recomputed deposit commitment as inputs.

## Shared oracle and adaptive tags

I proved the shared-oracle comparison for independent uniform 32-byte seeds. The observer sees the identity vector and may choose each subsequent byte string after reading earlier 32-byte replies. For each seed, the first ten counter addresses consist of the identity domain, four little-endian counter bytes and the seed. Replies outside this set of addresses for all possible seeds are fixed independently of the private draws.

I split each uniform digest into eight little-endian words and separated the high bit of each word. The remaining 31 bits encode a residue or the refusal value. For distinct seeds, exchanging the private rows with the corresponding rows of the public oracle twice restores the original table. The observer therefore receives identical answers until a query names a private seed. Applying the [identity comparison](keytree13/Identity13.lean) gives the following bound on statistical distance from independent uniform residues for \(n\) seeds and at most \(q\) queries.

\[
nq/2^{256}+n^2/2^{256}+10n/2^{248}.
\]

The last term charges a block of eight refusals. The continuation may behave arbitrarily if ten blocks yield too few residues. At \(n=2^{21}\) and \(q=2^{96}\) the sum is below \(2^{-138}\).

For tags, the programme can choose a 40-byte commitment after each 24-byte reply. Let \(N\) count distinct commitments over all possible branches. Given an independent uniform secret tag key and the existing [HKDF premise](keysproof/KeyTreePrf.lean#L169-L187), I proved an advantage bound of `epsPrf t N` for tests whose composition with the lookup programme fits the work budget \(t\). The ideal table gives independent uniform tags to distinct commitments and returns the original tag on a repeated read. The union over branches can be much larger than the number of calls in a single run. A programme that receives the tag key itself falls outside this comparison.

## Remaining correspondence

The remaining implementation work is to relate the complete Rust readers, library calls and X-Wing validation to the frame models, and to relate the JSON, table, scan, history and disclosure code to the decoded-record models, including record ordering and recovery after interruption. The shared-oracle result still requires a formal connection between the Rust counter loop and the first ten accepted positions. Applying both comparisons to [the wallet experiment](KEYS13.md) requires the actual public observations, a justification of tag-key secrecy for the selected clients, bounds on the possible commitments and the costs of the composed tests.

## Statements and checks

| Source | Principal statements |
| --- | --- |
| [Translated decoder](clientcorr/RustDigest.lean) and [encoder](clientcorr/RustEncode.lean) | `coordinates`, `clientDecoder`, `clientRoundTrip` |
| [Frames](clientcorr/Formats.lean), [viewing keys](clientcorr/ViewText.lean) and [invoices](clientcorr/Invoice.lean) | `noteWire`, `noteReject`, `viewingWire`, `viewingReject`, `exportText`, `legacyText`, `invoiceRoundTrip`, `invoiceReject` |
| [Scan](clientcorr/Scan.lean) and [history](clientcorr/History.lean) | `scanHistory`, `classifiedOwners`, `spentHistory`, `latestIff`, `disclosureScan` |
| [Shared table](clientcorr/Shared.lean) and [digest bytes](clientcorr/IdentityBytes.lean) | `sharedIdentity`, `decodeWord`, `uniqueAddress`, `publicIdentity` |
| [Tags](clientcorr/Tags.lean) and [commitment selection](clientcorr/Adaptive.lean) | `uniformPrefix`, `adaptiveTags`, `chosenCommitments` |

At revision `302c5850780` on `v2-128-clientcorr`, the [14 focused Lean checks](clientcorr/runs.tsv) took 22.37 seconds in total with peak RSS of 4,657,204 KiB. The [45 reports from `#print axioms`](clientcorr/axioms.tsv) contain only `propext`, `Classical.choice` and `Quot.sound`, all in the [86-name baseline](auditfix/axioms-pin6.tsv). I stopped four earlier development checks with a larger import closure near the memory cap. The largest reached 7,719,708 KiB. Importing the probability lemmas and key-tree model directly removed the dependency on the complete wallet comparison.

The [optimised Rust harness](clientcorr/parity.rs) took 2.51 seconds to compile and 0.13 seconds to run. All [17 tests](clientcorr/tests.txt) passed. The cases include 24,576 note-byte assignments, 65,536 refusal patterns, 8,192 event histories, all 120 orders of five scan candidates and one invalid character at each of 2,566 invoice positions. Every recorded final run exited zero with zero swaps.

To reproduce the checks, run `bash docs/v2-128/pin20/pin_check20.sh .` from the repository root, then `python3 -B docs/v2-128/clientcorr/prepare.py "$WORK"` with an unused directory. The [staging script](clientcorr/stage.py) verifies the R13 inputs, exposes the two private note functions to the tests and extracts invoice formatting and parsing through public-key validation. In the new directory verify [the inputs](clientcorr/sources.sha256) with `sha256sum -c`. Supply the read-only PIN-6 replay and Lean 4.36.0-rc2 paths in [one.sh](clientcorr/one.sh), which checks the translations including client `83aeeae3`. Run `bash one.sh MODULE` for each Lean row in the recorded order, using the file stem. The staged identity module differs from the original only in its imports.

Set `RUSTC` to Rust 1.94.1 and `DEPS` to the PIN-6 client release dependency directory. Run `(cd rust && bash rust.sh) >rust.log 2>&1`, compare `rust/deps.sha256` with [the recorded libraries](clientcorr/deps.sha256), then run `python3 -B audit.py "$REVISION"` with the full source revision.
