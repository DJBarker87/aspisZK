# Compute ceiling for V2-PIN-8

I audited every data-dependent branch, loop, syscall, and cross-program call on the `ASQ2` payment path of the pinned [V2-PIN-8](V2-PIN-8.md) binaries (`aspis_pool.so` `6e7e3627` and `aspis_r1_cost_probe_program.so` `391ae187`) under Agave 4.2.1 and LiteSVM 0.16.0. Every loop and branch on the `ASQ2` path is statically bounded, and `sol_try_find_program_address` is unreachable during settlement. Across 28 register-traced signed LiteSVM payments covering every Pool layout dimension and a 4,000,000-trial adversarial query search, the exact instruction and syscall model reconciled every transaction to zero compute-unit error and peaked at **1,279,425 CU** (measured), leaving 20,575 CU below 1,300,000.

Combining the measured peak with exact analytical maxima for Merkle odd siblings, Shell sort, active single-fold arithmetic reductions, and key-comparison prefix collisions gives a ceiling of **1,292,295 CU** (analytical, excluding three rare-oracle events), which stays 7,705 CU below 1,300,000. Adding the three rare-event branches statically reachable in the verifier ELF for arbitrary hash outputs raises the unconditional static ELF ceiling to **1,336,020 CU** (analytical), which exceeds 1,300,000 CU by 36,020 CU. The three mechanisms responsible for the excess are the 16-attempt out-of-domain retry loop (`+11,835` CU), the eight-block query duplicate loop (`+7,288` CU), and 2,055 conditional two-fold `red_u64` subtraction sites (`+24,555` CU).

## Evidence categories

The table separates the quantities proved in Lean, derived analytically from the pinned ELF control-flow graphs and combinatorics, bounded probabilistically under a classical random oracle, and measured in signed LiteSVM with signature verification enabled.

| Quantity | Value | Kind | Basis |
|---|---:|---|---|
| Verifier core SHA-256 calls | at most 1,369 | Proved in Lean | `V2.NKRefine.Closeout8.single8_code` ([REPLAY8.md](REPLAY8.md)) |
| Total verifier SHA-256 calls (with adapter binding) | at most 1,370 (`174,003` CU) | Analytical from ELF | 245 fixed + 1,061 parents + 48 OOD + 16 query blocks |
| Pool `find_program_address` calls on `ASQ2` | 0 | Analytical from ELF and source | Stored vault-authority bump and explicit hints ([V2-PIN-7.md](V2-PIN-7.md)) |
| Measured adversarial peak (`adv_241_wc_max`) | 1,279,425 CU | Measured in signed LiteSVM | SPL withdrawal, fee 37, V2 registry, rollover, 1-lamport marker, 2,700 B carrier |
| Analytical ceiling without the three rare-oracle events | 1,292,295 CU | Analytical from ELF | Peak + 999 odd siblings + `(9,4)`-poset sort + active carries + key collisions |
| Analytical ceiling with all 8 query blocks included | 1,299,583 CU | Analytical from ELF | No-rare-event ceiling plus `+7,288` CU for 43 query duplicates |
| Unconditional static ELF ceiling (`(9,4)`-poset sort) | 1,336,020 CU | Analytical from ELF | Includes 45 OOD retries, 43 query duplicates, and all `red_u64` carries |
| Unconditional static ELF ceiling (decoupled sort) | 1,336,884 CU | Analytical from ELF | Replaces `(9,4)`-poset sort bound (`2,943`) with naive bound (`3,807`) |
| Probability of any OOD retry in 3 draws | at most $2^{-122.42}$ | Probabilistic (random oracle) | $3 p \lceil 2^{256}/p^5 \rceil / 2^{256}$ |
| Probability of entering query block 4 | $2^{-42.17}$ | Probabilistic (random oracle) | Exact dynamic programme over 24 draws from $2^{21}$ |

## Pool and settlement bounds

I swept every Pool state variable on the `ASQ2` path in [v2_pin8_cuceil.rs](cuceil8/v2_pin8_cuceil.rs) against the pinned Pool (`6e7e3627`), Verifier (`391ae187`), and Noop (`79ece80b`) binaries, holding the exact same 65,372-byte proof fixed wherever the public statement did not change. Every transaction executed under Agave 4.2.1 with a 256 KiB heap (`56` CU per sBPF invocation), and [analyze_cuceil8.py](cuceil8/analyze_cuceil8.py) reconciled all 28 executions in [counts.tsv](cuceil8/receipts/counts.tsv) to zero CU discrepancy.

| Dimension | Worst-case state | Measured Pool + CPIs (CU) | Delta over cheapest state |
|---|---|---:|---:|
| Asset, kind, and fee | SPL withdrawal, nonzero fee | 69,903 | `+21,440` vs SPL transfer fee 0 (`48,463`); `+9,760` vs SPL transfer fee 37 (`60,143`) |
| Registry format | V2 immutable deployment | 69,903 (+3,370 in verifier) | `+6,752` total vs V1 (`+3,382` Pool, `+3,370` verifier, exact same proof) |
| Nullifier marker state | System-owned, 1 lamport (3 System CPIs) | 69,903 | `+7,226` vs zeroed program-owned (`62,677`); `+3,936` vs fresh empty (`65,967`); `+1,536` vs rent-exempt prefunded (`68,367`) |
| Root-history page mode | Rollover (`127 -> 128`, 13 PDAs, 20 accounts) | 69,903 | `+1,459` vs genesis (`68,444`); `+1,501` vs `filled = 1` (`68,402`); `+2,578` vs `filled = 126` (`67,325`) |
| Delivery carrier size | 2,700 bytes (maximum accepted) | 69,903 | `+1,150` vs 400 B (`68,753`); `+1,190` vs 320 B (`68,713`) |
| Vault authority bump | Any valid bump (`241` vs `254`) | 69,903 | `0` CU (identical 39,562 Pool instructions and 13 `create_program_address` calls) |
| SPL mint decimals | Any valid `decimals` in `0..=18` | 69,903 | `0` CU across `0`, `3`, `6`, and `18` on the same proof |
| Unique-key prefix collisions | 3 user key pairs sharing 31 leading bytes | 69,930 | `+27` CU in Pool (`3 x 9` instructions); theoretical 190-pair and lookup cap `+2,070` CU |

Static inspection of `aspis_pool.so` (`37,707` instructions) confirms why the Pool cost stays tightly bounded across every accepted state. The single `sol_try_find_program_address` wrapper (`fn@32979`) appears in the call graph of `withdrawal_vault_address_ok_v1` (`fn@22141`) only on its `None` hint branch, whereas `process_pair_forest_terminal_w24` passes `Some(vault_hints)` with the stored vault-authority bump from master byte 50 and the caller's vault-account bump on every `ASQ2` call, so `ASQ2` performs at most 13 fixed `create_program_address` calls (`19,500` CU) and zero bump searches. All accounts passed to the verifier cross-program call have exact checked byte lengths (`66,220`, `384`, `200`, `928`, `256` or `128`, `320` or `192`, and `1,768` bytes), and the System Program rejects non-empty payer data on `transfer` and `create_account_with_seed` while `allocate_with_seed` and `assign_with_seed` omit the payer from their instruction account metas so Agave never charges payer data translation there. The delivery-carrier check indexes `sysvar::instructions` directly at `current` and `current - 1` without scanning earlier instructions, `spl_noop.so` executes exactly `306` instructions for every carrier length in `320..=2,700`, and each SPL `TransferChecked` call executes `105` instructions in the LiteSVM Token binary.

In `require_unique_accounts` (`fn@24998`, PC `25459..25470`), the compiled loop compares two 32-byte keys four 64-bit words at a time, adding `9` instructions whenever two distinct keys share their first 24 bytes. On a 20-account rollover transaction there are $\binom{20}{2} = 190$ pairs (`+1,710` CU theoretical cap if all 20 keys shared a 24-byte prefix, though fixed program and sysvar addresses cannot collide with each other), plus up to `+360` CU in the linear key-lookup loop (`fn@30175`) inside `invoke_signed`. The verifier's `require_distinct_accounts` compares $\binom{7}{2} = 21$ pairs, adding at most `+189` CU (verified by `sameproof_prefix_collide_1pair`, which added `10` verifier instructions and `18` Pool instructions when `proof_key` shared 31 bytes with `master_key`).

A private transfer executes more instructions inside `f5w24_terminal` and `f5w24_copy` than a withdrawal because a transfer activates the recipient-commitment constraints (`+871` non-Merkle verifier instructions measured on `spl_tr_f0` versus `base_spl_wd_f37`). Even with a nonzero fee, a transfer executes at most one SPL Token transfer (`60,143` Pool + CPI CU), which is `9,760` CU below an SPL withdrawal with a nonzero fee (`69,903` Pool + CPI CU), so an SPL withdrawal with a nonzero fee remains the strict global maximum by roughly `8,889` CU. Setting input occupancy to slot 1 (`occ_second = true`) adds zero Pool instructions and leaves verifier instruction counts within the normal arithmetic spread.

## Verifier loops and combinatorial bounds

Static analysis of `aspis_r1_cost_probe_program.so` (`118,738` instructions, zero `sol_try_find_program_address` sites) accounts for every data-dependent loop and branch on an accepted `ASQ24V01` proof. All semantic round loops, affine batching loops, sparse selector evaluations, and six final sumcheck rounds have compile-time constant trip counts. The remaining variable costs fall into five explicitly bounded components.

### Merkle tree shape, odd siblings, and padding

For 21 distinct query positions in $[0, 2^{21})$, the number of parents at depth $j$ is at most $\min(21, 2^j)$ in the two original trees (depth 21) and at most $\min(d, 2^j)$ for $d \le 21$ distinct folded indices $q_i \gg 2$ in the folded tree (depth 19 plus two root-chain levels above). Summing over all 21 levels gives at most `367`, `367`, and `327` parents (`1,061` total) and at most `347`, `347`, and `307` supplied siblings (`1,001` total). Each unused 32-byte sibling slot adds `20` instructions in `padding_check` (folded tree, `fn@4319`) or `88` instructions in `padding_pair_check` (pair trees, `fn@5288`), whereas using a sibling slot adds `118` CU (folded) or `236` CU (pair) in SHA-256 charges plus loop instructions. Each duplicate folded leaf ($d < 21$) adds one 32-byte digest comparison in `merged_tree_f5` (`fn@1776`) while eliminating at least one parent hash. Therefore total cost is strictly maximised at $d = 21$, `1,061` parents, and `1,001` supplied siblings.

Reading the compiled parent loops in `aspis_r1_cost_probe_program.so` shows that an odd (left-sibling) node adds exactly `19` instructions per pair in `fn@5288` (regardless of level parity) and exactly `9` instructions in `fn@4319` (regardless of level parity) because `sib_buf.0[8..40].copy_from_slice` runs only when `(cur & 1) == 1`. In trees 0 and 1 all `347` siblings can be odd, whereas in tree 2 the indices satisfy $q_i \gg 2 < 2^{19}$, so levels 19 and 20 each have a single node at index `0` (even), bounding folded odd siblings by `307 - 2 = 305` and total odd siblings by `347 + 347 + 305 = 999`. The explicit 21-query set formed by taking the five full 4-bit buckets (`0..9`) together with the 11 odd 5-bit prefixes (`11, 13, ..., 31`) shifted left by 16 bits and ORed with `0xFFFF` attains all three maxima simultaneously (`1,061` parents, `1,001` siblings, `999` odd siblings; verified in [check.py](cuceil8/check.py)). Relative to the measured peak (`odd_c = 195`, `odd_f = 177`), the exact maximum additional odd-sibling cost is $(347 - 195) \times 19 + (305 - 177) \times 9 = 4{,}040$ CU.

### Shell sort

`merged_keys_f5` (`PC 2119..2185`) sorts 21 64-bit keys using Shell sort with gaps `9`, `4`, and `1`. With zero swaps the routine executes `627` instructions, and each swap adds at most `11` instructions in passes 1 and 2 or `12` instructions in pass 3 (minus `4` instructions whenever the inner index drops below the gap). Passes 1 and 2 perform at most `15` and `45` swaps respectively. After passes 1 and 2 the array is simultaneously 9-sorted and 4-sorted, so two positions $0 \le u < v < 21$ can remain inverted in pass 3 only if $v - u$ is not representable as $4a + 9b$ for integers $a, b \ge 0$. The non-representable differences in `[1, 20]` are `{1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19}`, giving at most $\sum_d (21 - d) = 138$ pass-3 swaps and a proved `(9, 4)`-poset upper bound of `627 + 11(15 + 45) + 12(138) = 2,943` instructions (`+1,756` CU above the measured peak's `1,187`). The naive decoupled bound of `210` pass-3 swaps gives `3,807` instructions (`+2,620` CU above the peak), while direct hill-climbing over permutations reached `1,755` instructions (`swaps = [15, 29, 61]`).

### Out-of-domain and query samplers

In `sample_ood_f_simul` (`fn@6035`), each of the three draws tries up to `OOD_MAX_ATTEMPTS = 16` candidates. Because $p = 2^{31} - 1 \equiv 3 \pmod 4$ and $[\mathbb{F}_{p^5} : \mathbb{F}_p] = 5$ is odd, $-1$ is a non-square in $\mathbb{F}_{p^5}$, so $1 + t^2 \ne 0$ for every $t \in \mathbb{F}_{p^5}$. Consequently `circle_point_from_param_f` rejects a candidate if and only if $t \in \mathbb{F}_p$ (its upper four coordinates vanish). Under a uniform 256-bit hash output, the single-draw rejection probability is $p \lceil 2^{256}/p^5 \rceil / 2^{256} \approx 2^{-124.00}$, so the union bound across all three draws is at most $2^{-122.42}$. Statically, however, up to 45 rejected attempts are admitted, each costing `149` loop instructions (`PC 6081..6230`), `12` short-return instructions (`fn@15329`), and `102` CU for `sha(35)`, totalling `+11,835` CU.

In `TranscriptF5::queries` (`fn@8608`), the loop draws up to `8` blocks of `8` candidates (`64` draws total) to collect `21` distinct query indices, checking each candidate linearly against the accepted prefix. Because `done` is tested at the start of the inner loop, collecting the 21st distinct query on draw `24` (the last slot of block `3`, caused by 3 duplicates in the first 24 draws) causes the loop to enter block `4` and execute two additional SHA-256 calls before stopping. An exact dynamic programme over 24 uniform draws from $2^{21}$ gives probability $2.016 \times 10^{-13} \approx 2^{-42.17}$ of entering block `4` (and $6.047 \times 10^{-18} \approx 2^{-57.20}$ of needing draw 25). Statically, up to `5` extra blocks and `43` duplicates are admitted, costing at most `43 x 142 + 5 x (31 + 2 x 101) + 6 x 3 - 1 = +7,288` CU (including `1,010` CU in SHA-256 charges). Across the entire verifier, including `binding_24`, at most `245 + 1,061 + 48 + 16 = 1,370` SHA-256 calls cost at most `174,003` CU.

### Field-arithmetic reduction branches

Profiling all conditional branches in `aspis_r1_cost_probe_program.so` across all 28 traced PIN-8 proofs separates the modular-reduction branches (`imm = 2^31 - 2` or `2^31 - 1`) cleanly into two classes. First, `1,498` active sites (`5,357` executions per proof, corresponding to `M31::add`, `F::add`, `F::sub`, and single-fold `red1`) took both arms across the 28 proofs with roughly even frequency; forcing every single one of these 1,498 sites to take its longer arm on the peak proof adds `+3,417` instructions, and forcing all remaining active straight-line and asymmetric diamonds adds `+1,126 + 299 = +1,425` instructions.

Second, `2,055` sites (`14,098` executions per proof, corresponding to two-fold `red_u64` reductions `v = fold_m31(fold_m31(x)); if v >= P { v - P }`) took the shorter arm on every execution across all 28 proofs (zero long-arm hits in roughly 395,000 executions). Because `fold_m31(x)` lies in $[0, 2^{32}]$, the second fold `v` reaches or exceeds $P$ only when `fold_m31(x)` wraps into the $O(1)$ residue values congruent to $0$ or $1$ modulo $P$ near $P$ or $2P$ (for example when a nonzero intermediate sum or product cancels modulo $P$, probability roughly $2^{-30}$ per random reduction). Statically, every one of those 2,055 sites is reachable, and forcing all `14,098` executions to take their 1-to-6-instruction subtraction paths adds `+24,555` instructions (plus `+47` instructions from other never-taken short diamonds).

## Adversarial measurement and total ceilings

To drive every reachable Pool and proof factor simultaneously, [v2_pin8_cuceil.rs](cuceil8/v2_pin8_cuceil.rs) constructed an SPL withdrawal with fee 37, V2 immutable-deployment registry, root-page rollover (`127 -> 128`), a 1-lamport prefunded nullifier marker (triggering `transfer`, `allocate_with_seed`, and `assign_with_seed`), a 2,700-byte delivery carrier, `decimals = 18`, input occupancy slot `1`, and three prefix-colliding user accounts (`dest`, `payout`, and `proof_key`), and searched 4,000,000 candidate query sets at authority bump 241 (`38` max-capacity hits) and 2,000,000 at authority bump 254 (`19` max-capacity hits) ranked by the exact ELF objective `19 * odd_c + 9 * odd_f + shell_sort_cost`.

| Component | CU | Kind |
|---|---:|---|
| Measured adversarial peak (`adv_241_wc_max`, `1,061` parents, `567` odd siblings, sort `1,187`) | **1,279,425** | Measured (signed LiteSVM) |
| Remaining odd siblings to simultaneous combinatorial max (`567 -> 999`) | `+4,040` | Analytical from ELF |
| Remaining Shell sort cost to proved `(9, 4)`-poset bound (`1,187 -> 2,943`) | `+1,756` | Analytical from ELF |
| All 1,498 active `P`-reduction sites (`5,357` execs) forced to long arm | `+3,417` | Analytical from ELF |
| All other active and asymmetric diamonds forced to long arm | `+1,425` | Analytical from ELF |
| Theoretical max key-comparison prefix collisions (Pool 190 pairs + lookups + Verifier 21 pairs) | `+2,232` | Analytical from ELF |
| **No-rare-event analytical ceiling** (headroom `7,705` CU below `1,300,000`) | **1,292,295** | Analytical from ELF |
| Query sampler up to 8 blocks and 43 duplicates (block 4 prob $2^{-42.17}$) | `+7,288` | Analytical from ELF |
| **Analytical ceiling including all 8 query blocks** (headroom `417` CU below `1,300,000`) | **1,299,583** | Analytical from ELF |
| Out-of-domain sampler up to 48 attempts (any retry prob $\le 2^{-122.42}$) | `+11,835` | Analytical from ELF |
| All 2,055 `red_u64` two-fold reduction sites (`14,098` execs) + other rare diamonds (`+47`) | `+24,602` | Analytical from ELF |
| **Unconditional static ELF ceiling (`(9, 4)`-poset sort)** (`+36,020` CU above `1,300,000`) | **1,336,020** | Analytical from ELF |

At bump 254 on the same worst-case Pool state, `adv_254_wc_max` measured `1,278,881` CU (`545` odd siblings, sort `1,025`) with the exact same `69,930` Pool + CPI CU as bump 241. Under Registry V1, the exact peak proof `adv_241_wc_max` measured `1,272,673` CU (`6,752` CU less than V2).

## Open obligations

The V2-PIN-8 binaries stay strictly below 1,300,000 CU across all 28 measured adversarial layouts (`1,279,425` CU peak) and under the analytical ceiling excluding the rare OOD retry ($2^{-122.42}$) and two-fold `red_u64` wrap events (`1,292,295` CU without extra query blocks, `1,299,583` CU even with all eight query blocks). Two obligations remain for an unconditional machine-checked ceiling below 1,300,000 CU on every syntactically admitted proof: replacing the conditional `if v >= P` subtraction inside `red_u64` with a branchless reduction (or reducing the OOD retry bound in a future pin so the unconditional static ELF sum drops below `1,300,000` CU), and formalising the sBPF v3 instruction and syscall cost semantics in Lean against the compiled binaries.

## Reproduction

Run `python3 -B docs/v2-128/cuceil8/check.py` from the repository root to verify all 28 reconciled signed measurements in [counts.tsv](cuceil8/receipts/counts.tsv), [cuceil8.json](cuceil8/receipts/cuceil8.json), and [summary.json](cuceil8/receipts/summary.json), together with the 999-odd-sibling witness, the `(9, 4)`-poset Shell sort bound, the exact SHA-256 cost, and both random-oracle probabilities.

On `BUILD_HOST`, copy the pinned V2-PIN-8 binaries (`aspis_pool.so` `6e7e3627`, `aspis_r1_cost_probe_program.so` `391ae187`, `spl_noop.so` `79ece80b`), the PIN-8 harness, and a release `harness-target` cache into a fresh sibling workspace, enable `litesvm` feature `register-tracing`, place [v2_pin8_cuceil.rs](cuceil8/v2_pin8_cuceil.rs) in `harness/stage/proofs/emission/r1-cost-probe/src/bin/`, sort worst-case hits by `19 * odd_c + 9 * odd_f + shell_sort_cost`, compile with `-j2 --release` in a capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`), run `v2_pin8_cuceil` with `SBF_TRACE_DIR` pointing to a `live` subdirectory inside the trace root, and run [analyze_cuceil8.py](cuceil8/analyze_cuceil8.py). All run timings, peak RSS figures, and zero-swap receipts are recorded in [runs.tsv](cuceil8/receipts/runs.tsv).
