# Adaptive key derivation and split payments in R13

The R13 wallet can choose a key after seeing other keys, oracle replies and payments. I compared these choices with the [V2-PIN-6](V2-PIN-6.md) transcript simulator. The observation includes the reported output, the numbers of planned, confirmed and submitted parts and the 24-byte spend tags of the reported inputs. The length of a plan is visible.

## The client comparisons

In [Client13.lean](keytree13/Client13.lean) I used the translated derivations on the client side and the mathematical key tree in the simulator. With a common master seed and private randomness I proved that the replies agree at every derivation in the [adaptive programme](keytree13/Adaptive13.lean). Under the client query limits, honest input, device allocation and durable publication conditions, the statistical distance in `client13` is at most

\[
d=620901/10^{45}+2^{-211}<2^{-130.24}.
\]

For the strict inequality I proved that \(64(2^{130}d)^{25}<1\). The simulator computes tags from the same key material as the wallet.

In `wallet13` I replaced the spending seeds, viewing material and tag key by independent uniform values. I assumed a uniform master independent of the private tape and public payments that depend on the master through the derived table. The client may [read any entry](keytree13/Order13.lean) in a fixed set of distinct labels, skip entries and read the same entry again. Every possible branch must stay within the set. I charged the full set, including unused labels, in the [seven HKDF comparisons](KEYSPROOF.md).

With the HKDF assumption and the stated costs for the composed tests, the advantage is at most \(d+\varepsilon_{\rm tree}\). At work 2⁹⁶, with 2²¹ + 1 labels and at most 2⁴⁰ extra work per comparison, I proved that work divided by this upper bound exceeds 2¹⁵⁶. The HKDF expression includes a birthday term of about 2⁻⁶⁵ per comparison at this budget.

## Identity keys and adaptive tags

I modelled the identity stream by a [uniform byte table](keytree13/Digest13.lean) indexed by seed and counter. Each digest consists of eight groups of four bytes. Decoding a group in little-endian order and separating the high bit gives either a residue modulo \(p=2^{31}-1\) or one refusal code, together with an independent bit. I proved this by constructing an inverse and counting the two finite sets.

The generator and the public reader use the [same table](keytree13/Oracle13.lean). At distinct private seeds, exchanging the ten rows per seed with independent rows is an involution. If a public request misses every private seed, its answer is unchanged, so the reader may choose the next request using all the earlier replies. I also [exchanged the first ten accepted residues](keytree13/Identity13.lean) with auxiliary uniform values, preserving the refusal positions. One accepted word in each of ten blocks suffices. For n seeds and q public reads the total loss from guesses, duplicate seeds and entirely refused blocks is at most

\[
L=nq/2^{256}+n^2/2^{256}+10n/(p+1)^8.
\]

I proved \(L<2^{-138}\) at \(n=2^{21},q=2^{96}\). In this experiment the reader sees masked words and may choose the seed and any of the first ten counters. I allowed an arbitrary fallback distribution on a short stream. The Rust sampler continues on rejection.

In [the composed comparison](keytree13/Compose13.lean) (`privacy13`) the reader completes its transcript before the tag queries. The transcript determines a table of m distinct commitment inputs. A programme can select entries using earlier tags, and repeated requests return the same 24 bytes. For a transcript comparison of distance δ with independent keys, I proved a total advantage bound of

\[
\varepsilon_{\rm tree}+L+\varepsilon_{\rm PRF}(u,m)+\delta,
\]

where u includes the work of the tag test. This comparison uses the shared random oracle in place of a separate fixed-function generator assumption. It requires a private tag key. The general client above permits disclosure of that key, so its simulator retains the tag computation.

## Viewing keys and history

For TreeV1 I interpreted the [translated calls](keytree13/Tree.lean.in) using the [salts and labels](keysproof/KeyTreeModel.lean), little-endian indices and final expansion byte. I proved the spending, viewing, owner, change and tag equations and the address range check.

For [version 2 of the binary viewing key](keytree13/Codec13.lean) I proved a round trip for the two 32-byte seeds, optional tag key and both tables of canonical 40-byte owners. The reader checks the full-view flag against the prefix choice, reads the two little-endian counts and consumes all the data before the four checksum bytes. The result assumes a common four-byte checksum function, at most 65,535 entries per table and the [canonicality test](../../v2-browser-wallet/src/keys_v2.rs#L653-L750).

I also proved the [history lookup rules](keytree13/Search13.lean) for the [two ordered maps](../../v2-browser-wallet/src/history_v2.rs#L148-L172). For each tag the last decodable commitment wins, and for each selected commitment the last matching spend supplies the index. The opening lookup instead takes the first note whose stored string matches the requested hexadecimal text. These distinctions matter when history contains duplicates.

## Split payments

I proved that the [translated planner](keytree13/PlanRefine13.lean) selects usable notes without replacement. I derived the indexed reads from the slice and assumed distinct commitments among eligible notes and the permutation properties of removal and sorting. Each part is positive, leaves nonnegative change after the fee and contributes to the requested sum. Given the client arguments matching those inputs, values and fees, I proved the [payment relation](keytree13/PlanPayment13.lean) for every submitted part.

The [CLI overlay](keytree13/confirm.py) saves the 429-byte request before sending it and checks the earlier parts under the wallet lock. To proceed it requires a successful finalised instruction for the same pool, master and domain with the exact saved request, including expiry. On resume, a spent input without that match or an older settled entry without confirmation stops the plan. Each payment verifies and settles in one transaction after staging.

For a [forward pass](keytree13/Journal13.lean) the saved entries form a prefix of confirmations, which form a prefix of submissions. After any completed prefix the relayer may receive the next part just before the response is lost. I proved that one outstanding part is attainable at every such boundary. In the [signed interruption test](notices/split.json) the CLI stopped after sending 463 units and received no confirmation. After scanning finalised history it sent only the remaining 337 units. From 1,000 units the wallet retained 126 after two fees of 37.

## Remaining correspondence

The executable comparison requires the library and encoding correspondence, including base64url, prefix parsing, legacy inputs, checksum, address validation, X-Wing key construction, JSON and the full instruction scan. The shared-oracle result requires a link from the [translated stream](keytree13/Stream13.lean) to the byte table, including counter encoding and allocation, and from the restricted reader to the client transcript. For each wallet the remaining inputs are the actual label and commitment sets, test costs, payment arguments, report contents and event order across crashes.

## Reproduction

I checked [18 files](keytree13/runs6.tsv) individually in 43.93 seconds, with peak process RSS of 5,299,232 KiB. The [audit](keytree13/axioms6.tsv) lists 22 names for each client comparison, all within the [PIN-6 baseline](auditfix/axioms-pin6.tsv). I verified the extracted Rust against the `rust/` rows of the [source manifest](keytree13/sources.sha256) and reused the matching raw Tree and Plan emissions. The current staged source hashes are in the run records.

Use a new working directory with separate `keytree13`, `jointwit` and `notices` packages. Set `V2` to the repository's `docs/v2-128`, `REPLAY` to the [PIN-6 replay](REDO6.md) and the tool and library variables in [one.sh](keytree13/one.sh) to their matching read-only installations. For Joint, set `POOL6` to the checked Pool6 workspace with the browser and retry objects. Copy the chosen package's Lean sources into its own fresh `src` directory. From inside the keytree13 package, prepare the two translations if their raw sources are absent.

```sh
python3 -B "$V2/keytree13/extract.py" rust
bash "$V2/keytree13/emit.sh" tree AspisTree13
bash "$V2/keytree13/emit.sh" planner AspisPlan13
python3 -B "$V2/keytree13/stage.py" Tree13
python3 -B "$V2/keytree13/stage.py" Plan13
```

Run one changed module at a time from its package, for example `bash "$V2/keytree13/one.sh" Tree13`. The run records give the dependency order. The script checks the translation hashes before using the cached objects. From the parent directory run `python3 -B "$V2/keytree13/evidence.py" REVISION` with the full source revision to collect the three sets of receipts.
