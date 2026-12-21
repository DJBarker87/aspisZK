# Independent referee report: D1 soundness, privacy, and adaptive redirect proofs (`D1SOUND.md`)

**Verdict: ACCEPT-WITH-SCOPE.** The formalisation in [D1SOUND.md](D1SOUND.md) and `docs/v2-128/d1sound/` (commit `25933ac4591`, targeting candidate [V2-PIN-4](V2-PIN-4.md)) accurately models the `141`-link Option D1 AIR and `ASPIS5F4` transcript format of the frozen candidate verifier translation `AspisV2/Funs.lean` (`ece31aa1`), proves both directions between the `141`-link predicate and `D1AirRelation` (`validD1_iff`), extracts `ProfileSpendRelation (FG.profile FG.d1)` (`spendOfAir`), keeps both copy-check degree bounds (`2,904 ≤ 3,192` and `524 ≤ 532`), derives `Recovery`, `Spends`, `Simulation`, and campaign-slot ledger validity inside `V2Model.secureD1Adaptive`, certifies the `215`-active-row masking ranks (`119 / 209 / 91 / 319`, full `D` rank `320`) and `< 2⁻¹³⁰` privacy bound, and compiles cleanly from zero pre-existing target object files across all `361 / 361` focused modules (`0` failures, `0` swaps, `1,965.48` s summed wall time, `6,275,340` KiB peak RSS, `1,212 / 1,212` `#print axioms` rows matching [d1sound/axioms.tsv](d1sound/axioms.tsv) with standard Lean axioms only, **measured**).

Five scope conditions govern this acceptance:

1. **Repeat of the `MODEL4` row-`1019` sentinel uninhabitability blocker for fixed-parameter `n ≥ 1` campaigns.** `D1SOUND` resolves `MODEL4`'s `Public h m` blocker and `PRIV3`'s static-`Schedule` blocker, and a standalone Lean probe proves logical consistency of all nine hypotheses of `V2Model.secureD1Adaptive` at `n = 0, r = 0, k = 0, h = 1` (`probe_n0_secureD1Adaptive_inhabited`). However, any `n ≥ 1` campaign forces the request index type `I` to be nonempty (`probe_dialogue_pos_nonempty`), while `Pin.Wallet.data` still quantifies universally over all `x : Keys h` under uniform `law`. Because the `141`-link D1 AIR requires nonzero lane `9` on input, change, and transfer-recipient commitments, every fixed-parameter D1 campaign has a nonempty `~2/p` withdrawal (`~3/p` transfer) subset of keys on which `Pin.Wallet g` is provably uninhabitable (`probe_d1_wallet_uninhabitable_on_zero_change`, `probe_d1_wallet_uninhabitable_on_zero_recipient`).
2. **Two inherited `redirect3` modelling restrictions remain unresolved.** `Game.Path h` still allows only deposits and outputs of honest keys in `Fin h`, so `Pin.Registry.complete` fails whenever an external or adversarial spender transfers a note to an honest key (`probe_registry_refuted_by_external_transfer`). In addition, `redirect3/Consumption.lean:findOpening` still scans an un-tabulated triple product of size `k · |targets| · |notes L|`, exceeding the illustrative `u = 2⁶⁴` auxiliary budget on realistic pools (`|notes L| ≥ 2²²`).
3. **Remaining uninstantiated and cryptographic hypotheses in `V2Model.secureD1Adaptive`.** `Pin.Registry.present` relocates `History.backed` rather than deriving it, `Pin.Pool` supplies deposit validity, pre-campaign spend validity, and pool nullifier uniqueness, `Pin.Meter` assumes a complete bounded-work log, `Checks` and `Binding` retain the computational collision assumptions (`NullifierHashCR_24`, `SaltFamilyCR_24 d1`, `Opening.collide`) over abstract `Runs` relations, and `D1.Model` restricts honest keys to single-spend injection (`ownerAt : Fin h ↪ Fin h`) while assuming the ideal-permutation law bridge `Ideal.Realises` for the fixed Plonky3 `0.6.1` permutation.
4. **Clarification on the converse and manifest scope.** `validD1_iff` proves equivalence between the `141`-link predicate `Pin3.relation` and `D1AirRelation`, whereas `spendOfAir` is one-way extraction from `D1AirRelation` to `ProfileSpendRelation (FG.profile FG.d1)`. The D1 formalisation resides in the isolated `d1sound/` staging overlay (`361` focused modules inside `1,215` total, with four unused historical import leaves) rather than the release manifest `SELECTION-V2.tsv` or `SELECTION-MODEL4.tsv`.
5. **Open implementation refinement and SHA-256 birthday limit.** `V2Model.secureD1Adaptive` is a model-level theorem with no proved correspondence to the candidate Aeneas translations `AspisV2/Funs.lean` (`ece31aa1`), `AspisV2Prover/Funs.lean` (`24c8e54d`), or `AspisV2Pool/Funs.lean` (`d9243c1d`), nor to SBF compilation, Solana runtime settlement, or single-transaction compute cost.

Target not yet established. The V2 release objective remains more than `128` bits of classical security without grinding within `1,300,000` compute units (CU) for verification and pool settlement in one Solana transaction after proof staging. Section 6 lists the remaining obligations.

Throughout this report, quantities are labelled as **measured** (observed directly from Lean, Python, or shell executions locally or on `BUILD_HOST`), **calculated** (derived by exact rational or byte arithmetic), or **proved** (established by the Lean `4.36.0-rc2` kernel or direct source comparison).

## 1. Pre-audit candidate pin verification

Before auditing `D1SOUND.md`, I ran `bash docs/v2-128/pin_check4.sh .` on branch `v2-128-d1soundref` at commit `25933ac4591` and `python3 -B docs/v2-128/replay/build_manifest.py --check`. Both exited with status `0` (`35 passed, 0 failed` for `pin_check4.sh`, confirming base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, verifier ELF `ac8ac849`, Pool ELF `f1eb3289`, `AspisV2/Funs.lean` `ece31aa1`, `AspisV2Prover/Funs.lean` `24c8e54d`, and `AspisV2Pool/Funs.lean` `d9243c1d`; `SELECTION-MODEL4.tsv` and `SELECTION-V2.tsv` both matched, **measured**). On `BUILD_HOST`, I independently hashed the three frozen candidate Aeneas emissions (`ece31aa1dabcbffbe76ab0d0c71d6b5d830b418220e7f7018aa9623fa4efc345`, `24c8e54d353c2e7e00a85a01483d20f5649b6cf78c7fa3b72bf777cd3b6d8a62`, and `d9243c1dbb4f67a72006484001a8dbcadd8703699c7f9f5c365ab216f0993df7`), matching `pin4/pin4-lean.sha256` byte for byte (**measured**).

## 2. Check 1: D1 AIR in Lean against the `V2-PIN-4` overlay and frozen `AspisV2/Funs.lean` (`ece31aa1`)

I staged the isolated D1 Lean sources on `BUILD_HOST` using `p11_inverse.rs`, `d1sound/certs.py`, and `d1sound/stage.py --check` (`361 focused targets in 1215 modules`, matching `d1sound/selection.tsv` byte for byte, **measured**) and compared every copy link, pattern, schedule equation, salt squeeze, sentinel check, inactive mask, and wire constant against both [pin4/faerie_v2_pin4.py](pin4/faerie_v2_pin4.py) and the frozen candidate Aeneas verifier emission `AspisV2/Funs.lean` (`ece31aa1`, **proved** by direct programmatic and source inspection).

### 2.1 Link-by-link copy schedule (`141 / 141` exact match) and `14` patterns

Parsing all `141` entries of `aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24` from `AspisV2/Funs.lean` (`ece31aa1`) and `AspisV2Prover/Funs.lean` (`24c8e54d`) confirms that verifier and prover tables are identical (`COPY_LINKS_24_COUNT = 141#usize`, `COPY_PATTERNS_24_COUNT = 14#usize`). Mapping the `14` pattern indices through `pattern_values_windowed_24` (`L34140`, returning `[full24, w0, w1, w2, w10, w10_4, w0_6, lz0, lz1, lz2, lz6, lz10, lz12, lz9]` corresponding to `(0,24), (0,10), (1,10), (2,10), (10,10), (10,4), (0,6), (0,1), (1,1), (2,1), (6,1), (10,1), (12,1), (9,1)`) and comparing all `141` tuples `(tag, wk, wl, p_row, p_slot, p_start, p_width, c_row, c_slot, c_start, c_width)` against `P6/Parameters.lean` concatenated with the eight D1 links in staged `model/Bridge/Air.lean` yields `141 / 141` exact matches and `0` mismatches. The tail eight links in staged `Priv3/Pin3/Layout.lean` also match `model/Bridge/Air.lean` identically (`8 / 8`).

| Index | Tag | `wk` | Producer `(row, slot, cols)` | Consumer `(row, slot, cols)` | Role |
|---:|---|---:|---|---|---|
| `133` | `0x44000085` | `0` | `(427, 0, 0..24)` | `(464, 0, 0..24)` | Change salt carry (Block `26 → 29`) |
| `134` | `0x44000086` | `1` | `(427, 1, 0..24)` | `(512, 0, 0..24)` | Recipient salt carry (Block `26 → 32`, transfer) |
| `135` | `0x44000087` | `0` | `(475, 0, 10..14)` | `(492, 0, 10..14)` | Change salt head `T_chg[10..14]` |
| `136` | `0x44000088` | `0` | `(475, 1, 0..6)` | `(508, 0, 0..6)` | Change salt tail `T_chg[0..6]` |
| `137` | `0x44000089` | `1` | `(523, 0, 10..14)` | `(444, 0, 10..14)` | Recipient salt head `T_rec[10..14]` (transfer) |
| `138` | `0x4400008a` | `1` | `(523, 1, 0..6)` | `(460, 0, 0..6)` | Recipient salt tail `T_rec[0..6]` (transfer) |
| `139` | `0x4400008b` | `0` | `(43, 1, [9])` | `(1019, 0, [0])` | Input commitment sentinel `cm_in[9]` |
| `140` | `0x4400008c` | `0` | `(540, 0, [9])` | `(1019, 1, [2])` | First output commitment sentinel `cm_out0[9]` |

### 2.2 Block `29` / `32` equations, domains, salt packing, sentinels, and wire format

Direct line-by-line comparison confirms exact algebraic equivalence between `AspisV2/Funs.lean` (`ece31aa1`) and the staged D1 Lean definitions (**proved**):

| Component | Frozen `AspisV2/Funs.lean` (`ece31aa1`) | Staged D1 Lean model | Match |
|---|---|---|---|
| Domain constants | `DOMAIN_CHANGE_SALT = 1095958535#u32` (`0x41530007`, `L32163`), `DOMAIN_RECIPIENT_SALT = 1095958536#u32` (`0x41530008`, `L32154`) | `V2Model.FG.domain false = 0x41530007`, `domain true = 0x41530008` ([fgred/Ledger.lean](fgred/Ledger.lean#L17)) | Exact |
| Block `29` / `32` initial row (`low[0]`) | `add_schedule_lanes_24` (`L32194–32218`): `fixed = sel.high[3]` on transfer (Blocks `29, 32` unfixed) and `sel.high[3] + sel.high[27] + sel.high[28] + sel.high[32]` on withdrawal (Block `29` unfixed, Block `32` fixed to zero) | `fixedD1 s b := b = 3 ∨ (s.transfer = false ∧ (b = 27 ∨ b = 28 ∨ b = 32))`, `initialD1` ([d1sound/Base.lean](d1sound/Base.lean#L11-L22)) | Exact |
| Block `29` / `32` absorb row (`low[12]`) | `add_schedule_lanes_24` (`L32348–32384`): `b0 = fixed + sel.high[29] + rec_salt_blk`, subtracting `sel.low[12] * (sel.high[29] * 0x41530007 + rec_salt_blk * 0x41530008)` from lane `0` of `packed[6]` (`z[0..4]`) and zeroing lanes `1..23` | `paymentD1` (`chunk s 29 = chunk s 32 = 0`) enforces `z j - domainWord s b j` for `0 ≤ j < 24`, with `domainWord` equal to `0x41530007` at `(29, 0)`, `0x41530008` at `(32, 0)` on transfer, and `0` elsewhere ([d1sound/Base.lean](d1sound/Base.lean#L26-L38)) | Exact |
| Salt packing | `extract_packed_salt_24`: `[st[10], st[11], st[12], st[13], st[0], st[1], st[2], st[3], st[4], st[5]]` | `FG.packed t i := t (if i.val < 4 then 10 + i.val else i.val - 4)` ([fgred/Ledger.lean](fgred/Ledger.lean#L19-L26)), proved equal to `noteSalt` in `Bridge.derivedSalts` ([d1sound/Squeezes.lean.in](d1sound/Squeezes.lean.in#L24-L43)) | Exact |
| Row `1019` sentinels | `add_occupancy_lanes_24` (`L31542+`): `VALUE_AUX_BLOCK * 16 + 11 = 1019`, adds `z[0]*z[1] - 1` and `z[2]*z[3] - 1` at lanes `14, 15` | `Pin3.sentinel z k` at `r = 1019`, `D1TraceExtra.inputInv/outputInv`, `d1Sentinels`, `outputSentinels` | Exact |
| Active rows & `S2` masks | `215` active / `809` inactive rows (`Selectors24.active`, `L34286`); `S2_INACTIVE_GROUPS` takes `13` values (`0..12`), `inactive_groups_f` returns `Array Quintic 13#usize` (`L26488`) | `model.Bridge.Air.inactive` excludes `{427, 444, 464, 475, 492, 512, 523, 1019}` beyond the `133`-link set; `Priv3.P5.Matrices` sets block `29` and `32` masks to `2049 = 2¹¹ + 2⁰`; `Priv3.Pin3.Layout` checks all `141` links; `d1sound/layout.py` checks `13` unique S2 masks | Exact |
| Proof wire & header | `f5w24_format.MAGIC = ASPIS5F4`, `DOMAIN_TAG = v2-f5h-a2t-gaff-b21-q21-fg4` (`27` bytes), `header = 42 + 27 + 1 + 4 = 74` bytes, initial hash `74 + 2,037 + 32 = 2,143` bytes (`L38926–38956`) | `V2Model.Faerie.wire` (`header.length + 2037 + 32 = 2143`, `ASPIS5F4`, `replayByteTranscriptCost.total = 906,120`, `perAcceptanceCostByte.total = 99,014,419,355`) and `Faerie.rejectOld` rejecting `ASPIS5FG` (staged `model4/Wire.lean`) | Exact |

### 2.3 Converse, extraction, degree bounds, and metered solver

In [d1sound/Links.lean](d1sound/Links.lean#L73-L94), `validD1_iff` proves `Valid (Pin3.relation s D) w ↔ D1AirRelation s D w` cleanly in both directions: the forward direction (`extractTrace`) extracts the base equations and the ten `D1TraceExtra` fields, while the converse (`allLinksD1`) reconstructs all `141` polynomial link equalities and row-`1019` sentinel equations. Extraction from `D1AirRelation` to `ProfileSpendRelation (FG.profile FG.d1)` (`Bridge.spendOfAir`, staged `model/Bridge/Spend.lean`) is one-way and binds `w.sk`, `w.salt`, `w.changeSalt`, and `w.recipientSalt` to the trace cells.

In staged `model/Bridge/Schedule.lean`, `enabledCount` proves at most `141 - 20 = 121` links are enabled (each of the `20` append levels disables one of its two links), `compareBound` proves `((links s a).compare i).natDegree ≤ 121 × 24 = 2,904 ≤ 3,192`, and `numeratorBound` proves `(L.guard x * L.numerator x).natDegree ≤ (1 + 2 × 141) + (120 + 121) = 283 + 241 = 524 ≤ 532`, keeping the `469(3,724a)²` two-test copy charge unchanged (**proved**).

In staged `d1sound/Solver.lean` and `model/Bridge/Batch.lean`, `Dense.readSolved` drops the obsolete PIN-2 `d.check` post-filter (which enforced zero Block `29` and therefore rejected valid D1 traces), and `recoverD1M` omits `checkWitnessFullM` while retaining `checkWitnessFullCost` in the upper bound `recoverD1M_cost_le` (`5,912t + 99,014,419,355k`). This change is sound because `extract_d1` proves `Valid (Pin3.relation s D) a` directly from `Sound.IOP.extract_solution` on the recovery event `batchOK`, and no validity claim is made outside `batchOK` (**proved**).

## 3. Check 2: Before/after comparison of `V2Model.secureD1Adaptive`, remaining hypotheses, and inhabitability

### 3.1 Statement comparison and audit of the four `REDIRECT3` interfaces

In `redirect3/D1.lean` (renamed `secureD1Conditional` in the staged tree), `V2Model.secureD1Adaptive` took `11` explicit hypotheses (`g`, `R : Recovery g`, `H : History g R`, `E : Spends g R`, `reg : D1.Complete g R H`, `law`, `dist`, `s : Simulation g R law dist Q`, `w : Checks`, `b : Binding`, `ideal : D1.Model`) and returned two conjuncts (`win g` and `D1.joint g R H E`), with no soundness bound, no privacy bound, and no `NoEmptyCommitment` guarantee.

In [d1sound/Adaptive.lean](d1sound/Adaptive.lean#L24-L44), `V2Model.secureD1Adaptive` takes `9` hypotheses (`g`, `W : Pin.Wallet g`, `p : Pin.Pool g`, `reg : Pin.Registry g W p`, `law`, `a : Pin.Meter g W law Q`, `w : Checks`, `b : Binding`, `ideal : D1.Model`) and proves `5` conjuncts on `actual := Pin.run g W law`: soundness (`unsound g W ≤ min 1 (Work.error n Q)`), same-nullifier redirect (`win g ≤ bound n Q u 6 K`), joint adaptive privacy (`Close actual (Live.jointCampaign law (simulated g)) (pin3PrivacyBound n r 0 0)`), the prior `D1.joint` bound, and the strengthened `Pin.joint g W p` bound (adding `unsound` and `NoEmptyCommitment`). Staged `model4/Redirect3.lean` (`d1Payments`) adds comparison against every requested payment plus the `conflict` charge, and `commonDisclosureD1` applies post-processing to joint privacy.

Checking each of the four previously assumed interfaces from `REDIRECT3` item 4 against the staged sources establishes what was genuinely derived versus relocated (**proved** by source audit):

| Former `REDIRECT3` premise | Status in `d1sound` | Derivation and remaining dependency |
|---|---|---|
| `Recovery g` | **Genuinely derived** (`Pin.recovery g W`, staged `redirect3/Pin.lean`) | Constructed from `Live.seen`, `Live.candidates` (`readD1M` batch extractor), `Live.batchOK`, `W.verifier : g.accept = V2.Campaign.Pin3.accepts r`, and `V2.Redirect.openedD1`. |
| `Simulation g R law dist Q` | **Genuinely derived** (`Pin.simulate g W law a`, staged `redirect3/Pin.lean`) | `reads : r ≤ Q` is proved from `Pin.Meter` (`a`) and `recordLength`; `transfer` is proved from `V2.MultiRho3.runningPrivacy` (using the `215`-row rank certificates, `W.seeds`, `W.entropy`, `W.masked`) and `Live.simulate_of_close`. |
| `Spends g R` | **Genuinely derived** (`Pin.spends g W`, staged `d1sound/Ledger.lean`) | Constructed from `Pin.entry` (`readD1M` on fresh acceptances, `W.data` on replays along normalised-statement equality), `Pin.valid`, and `Bridge.entry_valid` (`spendOfAir`). |
| `History g R` | **Partially derived, partially relocated** (`Pin.history g W p reg.present`, staged `redirect3/Ledger.lean`) | Campaign-slot `ProfileSpendRelation (profile d1)` and `d1_no_empty` (`NoEmptyCommitment`) are **genuinely derived** from `Pin.valid` and `Bridge.entry_valid`. Deposits (`p.deposits`, `p.positions`), pre-campaign spends (`p.prior`), and nullifier uniqueness (`p.markers`) are assumed via `Pin.Pool g`. `History.backed` is **relocated unchanged** into `Pin.Registry.present` (not derived). |

### 3.2 Complete inventory of remaining hypotheses and real-campaign satisfiability

| Hypothesis | Exact fields / content | Satisfiable by a realistic `n ≥ 1` D1 campaign? |
|---|---|---|
| `g : Game d1 I V h n r k` | Adaptive `Dialogue`, `wallet`, `spend`, `submit`, `accept`, `inventory`, `serial`, `n ≤ 2²⁰` | **Partial.** `g.wallet : Keys h → I → PublicPayment` resolves `MODEL4`'s `Public h m` blocker and `Path h` resolves `PRIV3`'s static-`Schedule` blocker, but `Path h` permits only deposits and outputs of honest keys in `Fin h`, excluding external transfers into honest keys. |
| `W : Pin.Wallet g` | `verifier`, total `data : ∀ x, Live.HonestData (g.wallet x)`, `geom`, `link`, `seeds`, `CSPRNGUniform`, `IsRealMasked` | **No for fixed-parameter `n ≥ 1` campaigns.** Repeats `MODEL4`'s row-`1019` sentinel uninhabitability blocker: universal quantification over all `x : Keys h` conflicts with `cm[9] ≠ 0` on the `~2/p` withdrawal (`~3/p` transfer) zero-sentinel key set. |
| `p : Pin.Pool g` | `deposits`, `PoolDepositsValid`, `slots`, `prior` (`ProfileSpendRelation (profile d1)`), `accepted`, `markers` (`Nodup`) | **Yes in principle** for an honest D1 pool with valid pre-campaign state and B1 nullifier markers; correspondence with `AspisV2Pool/Funs.lean` (`d9243c1d`) remains open. |
| `reg : Pin.Registry g W p` | `present` (targets backed in ledger) and `complete` (every ledger note owned by `owner (x j)` appears in `targets` with a `Path h` salt) | **No when external spenders can pay honest keys.** Because `Path h` excludes external keys, any external transfer to `owner (x j)` refutes `reg.complete`. |
| `law : PMF (Keys h)` + `a : Pin.Meter g W law Q` | `WalletKeysIndependentUniform law`, joint call-log distribution `runs` projecting to `Pin.run` with `filterMap requestOf = trace` and `Work.charge ≤ Q` | **Yes** for any bounded-work campaign whose SHA-256 and Poseidon2-24 work fits within `Q` (uninstantiated concretely in `d1sound/`). |
| `w : Checks ... Q u 6` | `Runs`, `CR` for `SaltFamilyCR_24 d1` and `NullifierHashCR_24`, `Costed` within `(Q, u)`, `Q + u + 6 < 2¹²⁸` | **Conditional on standard CR assumptions** for fixed Plonky3 `0.6.1` Poseidon2-24 (`R_F = 8, R_P = 22`) and a concrete operational `Runs` meter. |
| `b : Binding ... Q u curve` | `Runs`, `CR` for `Opening.collide`, `Costed` for `findOpening` within `(Q, u)`, `Q + u + 6 < 2¹²⁸` | **Blocked at `u = 2⁶⁴` on realistic pools** unless `Consumption.lean:findOpening` is tabulated/origin-filtered (`6 k |targets| |notes L|` permutations exceeds `2⁶⁴` when `k = |targets| = 2²⁰` and `|notes L| ≥ 2²²`); also conditional on commitment-binding assumption `curve`. |
| `ideal : D1.Model ... (Q+u)` | `Ideal.Coins`, `FG.Unlink.Reader`, `Plan` (`ownerAt : Fin h ↪ Fin h`), `Budget`, `Guess`, `Ideal.Realises` | **Restricted and conditional.** `ownerAt : Fin h ↪ Fin h` forbids an honest key from spending two distinct notes (for example, spending a deposit and later spending its own change under the same key), and `Ideal.Realises` is an unproved ideal-permutation assumption for the fixed Poseidon2-24 permutation when `k ≥ 1`. |

### 3.3 Concrete instance and obstruction probe (`D1SoundRefProbe.lean`)

`D1SOUND.md` contains no concrete instance of `V2Model.secureD1Adaptive` (not even `n = 0`). To test inhabitability directly inside the Lean `4.36.0-rc2` kernel against our freshly compiled `361`-module workspace, I wrote and compiled a standalone referee probe (`D1SoundRefProbe.lean`, SHA-256 `4dacda34fc6d`, exit `0`, `3.00` s, peak RSS `4,748,536` KiB, `0` swaps, all six theorems depending strictly on `[propext, Classical.choice, Quot.sound]`, **measured** and **proved**):

1. **Logical consistency at `n = 0` (`probe_n0_secureD1Adaptive_inhabited`):** Constructs concrete inhabitants of every hypothesis (`emptyGame`, `emptyWallet`, `emptyPool`, `emptyRegistry`, `emptyKeyLaw`, `emptyMeter`, `emptyChecks`, `emptyBinding`, `emptyModel` with `h = 1, n = 0, r = 0, k = 0, Q = 6, u = 0, I = Empty, V = Unit`) and applies `V2Model.secureD1Adaptive`. The hypotheses have no internal contradiction at `n = 0`.
2. **Concrete `n ≥ 1` sentinel obstruction (`probe_dialogue_pos_nonempty`, `probe_d1_sentinel_zero_unsat`, `probe_d1_wallet_uninhabitable_on_zero_change`, `probe_d1_wallet_uninhabitable_on_zero_recipient`):** Proves that any `n ≥ 1` dialogue forces `Nonempty I`, that any valid `141`-link trace enforces nonzero lane `9` on input, change, and transfer-recipient commitments, and that whenever any key `x : Keys h` and payment `j : I` produce `change[9] = 0` (or `recipient[9] = 0` on transfer), `¬ Nonempty (Pin.Wallet g)`. Consequently, no realistic fixed-parameter `n ≥ 1` D1 campaign can inhabit `V2Model.secureD1Adaptive` until `Pin.Wallet` is guarded by a `GoodKey` predicate with an explicit sentinel-abort mass term (as proposed in [REFEREE-MODEL4.md](REFEREE-MODEL4.md) §6).
3. **External-transfer obstruction (`probe_registry_refuted_by_external_transfer`):** Proves that any created note owned by an honest key `owner (z.1 j)` whose salt does not appear among `(targets g z.1 v).map (fun b => b.path.salt d1 z.1)` refutes `Pin.Registry g W p`.

## 4. Check 3: Independent recomputation of the D1 privacy figure

Recomputing all masking geometry and exact rational privacy quantities from `pin4/faerie_v2_pin4.py` and the Lean formulas in [model/Hypotheses.lean](model/Hypotheses.lean#L70-L124), `lean436/Priv/P12/Fibre.lean`, and `lean436/Priv/P14/Owner.lean` confirms every figure in `D1SOUND.md` (**calculated** and **proved**):

- **Schedule and masking layout:** `141` copy links (`282` endpoints) activate `215` rows (`+4` relative to `V2-PIN-3`: rows `464, 475, 512, 523`), leaving `809` inactive rows, `13` unique `S2` inactive masks in coefficient order, `1,023 + 2(809 - 1) = 2,639` live mask draws, `|B| = 220` common free base rows, `8,246` relation-free base cells (unchanged because the four newly copy-active rows were already Poseidon2/schedule-constrained), and `151,388,064 + 16 × 8,246 = 151,520,000` internal SHA-256 calls per payment.
- **Certified `GF(2³¹ - 1)` ranks:** Re-running `p11_inverse.rs` and `d1sound/certs.py` verified all `153,723` matrix-inverse entries for `Mask` (`92 × 744`, rank `91`, SHA-256 `dd1a6c3a...`), `D` (`416 × 744`, rank `319`, SHA-256 `e3603db8...`), and `Helper` (`254 × 809`, rank `209`, SHA-256 `e18eeae5...`) against [v2_pin4_rank_right_inverse_certificate.json](v2-pin4-evidence/v2_pin4_rank_right_inverse_certificate.json), alongside unchanged `Trace` (`119 × 220`, rank `119`). Staged `Priv3.Pin3.Ranks` proves ranks `119`, `209`, `91`, and `319` at the test nodes plus rank `320` on all `1,024` `D` columns, preserving the four-minor degree bound `(119 + 209 + 91 + 319) × 255 = 188,190` and `Trial.Four.cost < 897,443 / 10⁷`.
- **Exact rational privacy bound at `n = 2²⁰`, `r = 2⁹⁶`, `k = p = 0` (`pin3PrivacyBound (2^20) (2^96) 0 0`):** Evaluating `privacyBoundOfFree 8246 g (2^20) (2^96) 0 0` at the proved lower and upper bounds on `g = ∑_{i=0}^7 (Trial.Four.cost)^i` (`c_lo = 188,190/(2²¹ - 20) + 15,870/(2³¹ - 1)` and `c_hi = 897,443 / 10⁷`) gives:
  - Lower bound: `620,900.383964997716 × 10⁻⁴⁵` (`-log₂ = 130.242761971634565` bits);
  - Upper bound: `620,900.413452544133 × 10⁻⁴⁵` (`-log₂ = 130.242761903118691` bits);
  - Using `Owner.lean`'s rational ceiling `g ≤ 109,859,241 / 10⁸`: `620,900.416311378009 × 10⁻⁴⁵` (`-log₂ = 130.242761896476026` bits, reduced fraction SHA-256 `8377e80d0d26654f5a27ae8a8f71becf2a3e013856f74db344607100cc518657`).
  - Both endpoints satisfy `620,900 / 10⁴⁵ < x < 620,901 / 10⁴⁵ < 2⁻¹³⁰` (`2⁻¹³⁰ ≈ 734,683.969 × 10⁻⁴⁵`), matching `V2Model.privacyD1_96` and [V2-PIN-4.md](V2-PIN-4.md) (`130.242762` bits).

## 5. Check 4: Clean capped 361-module recompile and `#print axioms` audit

In a fresh sibling directory on `BUILD_HOST` under `BUILD_USER`, I generated the three D1 rank certificates (`p11_inverse.rs` compiled with `rustc +1.94.1 -O -C overflow-checks=yes` and `d1sound/certs.py`), staged `focused.tar.gz` via `d1sound/stage.py --check`, verified `0` banned primitives (`sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, `partial`) across all `361` comment-stripped staged `.lean` files, cleared `lib/` and `logs/`, and ran `JOBS=2 python3 -B d1sound/check.py` using Lean `4.36.0-rc2` (`b35cb10c`) and Aeneas (`0d21a9ec`). Every single `lake env lean -j1 -M7000 -DElab.async=false` invocation ran inside its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup (`16 GiB` combined cap, zero swap, **measured**).

- **Clean rebuild result (`361 / 361` green, measured):** Every focused target exited `0` (`failed [] remaining 0`) with `0` source SHA-256 mismatches against [d1sound/selection.tsv](d1sound/selection.tsv), `0` `sorryAx` or `error:` lines, and `0` swaps. Wall clock elapsed `19 m 25 s` at `JOBS=2` (`1,965.48` s summed single-file wall time; slowest target `Priv3.Adaptivity` at `135.36` s; maximum individual peak RSS `6,275,340` KiB on `Priv3.Priv.P14.Match`).
- **`#print axioms` audit (`1,212 / 1,212` rows, measured):** Parsing all `#print axioms` lines across all `361` fresh compiler logs yielded `1,212` rows matching [d1sound/axioms.tsv](d1sound/axioms.tsv) with exact list equality (`True`). Every audited declaration depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or none); `V2Model.secureD1Adaptive`, `V2Model.commonDisclosureD1`, `V2Model.Redirect3.d1Payments`, `V2Model.privacyD1_96`, `V2Model.Bridge.spendOfAir`, `V2.Sound.IOP.Payment.Pin3.validD1_iff`, and `V2.Sound.IOP.Payment.Pin3.compareBound`/`numeratorBound` all depend strictly on `[propext, Classical.choice, Quot.sound]`, while `V2Model.Faerie.wire` depends on no axioms.

Selected clean single-file receipts (**measured** at commit `25933ac4591`):

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 prefix | `#print axioms` (union) |
|---|---:|---:|---:|---:|---|---|
| `d1sound.Base` | `0` | `2.27` | `4,503,304` | `0` | `3a1c988b9a4e` | `propext, Classical.choice, Quot.sound` |
| `d1sound.Values` | `0` | `3.13` | `4,534,532` | `0` | `b8f5fa24989d` | `propext, Classical.choice, Quot.sound` |
| `d1sound.Opening` | `0` | `4.51` | `4,535,380` | `0` | `5ea5268e5ea7` | `propext, Classical.choice, Quot.sound` |
| `d1sound.Solver` | `0` | `1.71` | `3,948,172` | `0` | `ddec3db85dc4` | `propext, Classical.choice, Quot.sound` |
| `model.Bridge.Air` | `0` | `2.62` | `4,510,740` | `0` | `62d4f0baa59f` | `propext, Classical.choice, Quot.sound` |
| `model.Bridge.Schedule` | `0` | `4.19` | `4,562,100` | `0` | `b8287018a1be` | `propext, Classical.choice, Quot.sound` |
| `model.Bridge.Capacity` | `0` | `3.04` | `4,529,512` | `0` | `f7e6ee4707a2` | `propext, Classical.choice, Quot.sound` |
| `model.Bridge.Spend` | `0` | `3.55` | `4,563,668` | `0` | `5c6704482275` | `propext, Classical.choice, Quot.sound` |
| `model.Bridge.Batch` | `0` | `2.92` | `4,543,424` | `0` | `6508b9b77f0b` | `propext, Classical.choice, Quot.sound` |
| `d1sound.Links` | `0` | `3.07` | `4,513,912` | `0` | `e0fdb04b8b0f` | `propext, Classical.choice, Quot.sound` |
| `model4.Wire` | `0` | `2.55` | `4,556,148` | `0` | `58727dabef82` | `propext, Classical.choice, Quot.sound` (`wire`: none) |
| `Priv3.Priv.P11.Mask` | `0` | `5.09` | `3,656,808` | `0` | `1fc8cfc4589b` | `propext, Classical.choice, Quot.sound` |
| `Priv3.Priv.P11.Helper` | `0` | `30.92` | `3,883,992` | `0` | `39fe91bd220a` | `propext, Classical.choice, Quot.sound` |
| `Priv3.Priv.P11.D` | `0` | `109.27` | `4,217,580` | `0` | `83a28781422a` | `propext, Classical.choice, Quot.sound` |
| `Priv3.Pin3.Layout` | `0` | `2.02` | `3,654,168` | `0` | `34ba3d176055` | `propext, Quot.sound` |
| `Priv3.Pin3.Ranks` | `0` | `1.36` | `3,680,872` | `0` | `a734379f36ed` | `propext, Classical.choice, Quot.sound` |
| `Priv3.Adaptivity` (slowest) | `0` | `135.36` | `5,780,932` | `0` | `4a1177a0d2c3` | `(no #print axioms)` |
| `Priv3.Priv.P14.Match` (peak RSS) | `0` | `39.29` | `6,275,340` | `0` | `099ab88537df` | `(no #print axioms)` |
| `d1sound.Enclosure` | `0` | `2.44` | `4,495,960` | `0` | `dd719fd51b1a` | `propext, Classical.choice, Quot.sound` |
| `redirect3.Pin` | `0` | `2.73` | `4,534,156` | `0` | `11bced44dd81` | `propext, Classical.choice, Quot.sound` |
| `redirect3.Ledger` | `0` | `2.03` | `4,733,108` | `0` | `d3d7b64564ac` | `propext, Classical.choice, Quot.sound` |
| `d1sound.Ledger` | `0` | `1.97` | `4,723,360` | `0` | `3026c50b4686` | `propext, Classical.choice, Quot.sound` |
| `d1sound.Adaptive` | `0` | `1.74` | `4,709,832` | `0` | `8e7a8cdebe98` | `propext, Classical.choice, Quot.sound` |
| `model4.Redirect3` | `0` | `1.83` | `4,715,312` | `0` | `ca56ad3edbaa` | `propext, Classical.choice, Quot.sound` |
| `d1sound.Audit` | `0` | `1.72` | `4,714,812` | `0` | `8beaba58d1a6` | `31 / 31` standard |
| `D1SoundRefProbe` (referee) | `0` | `3.00` | `4,748,536` | `0` | `4dacda34fc6d` | `6 / 6` standard |

## 6. Remaining obligations

Target not yet established. Closing the V2 contract (`> 128` bits of classical attack-work security without grinding within `1,300,000` CU for verification and settlement in one transaction) against `V2-PIN-4` still requires:

1. **Guarding `Pin.Wallet` for `n ≥ 1` inhabitability.** Replace unconditional `∀ x : Keys h` witness existence in `Pin.Wallet.data` by a `GoodKey` predicate with explicit sentinel-abort outcome and abort-mass charge, and exhibit a concrete `n ≥ 1` D1 campaign instance.
2. **Closing the two inherited `redirect3` modelling gaps.** Generalise `Game.Path h` so `Pin.Registry.complete` covers honest notes received from external spenders, and tabulate/origin-filter `Consumption.lean:findOpening` so its work stays within `u = 2⁶⁴` on realistic pool sizes.
3. **Implementation refinement and unified manifest.** Prove accepted-run verifier refinement against `AspisV2/Funs.lean` (`ece31aa1`), prover refinement against `AspisV2Prover/Funs.lean` (`24c8e54d`), and Pool settlement correspondence against `AspisV2Pool/Funs.lean` (`d9243c1d`), then fold the `d1sound/` overlay into a single release replay manifest once `V2-PIN-4` is promoted.
4. **Cryptographic and system boundaries.** Justify key reuse beyond `Fin h ↪ Fin h`, the fixed-permutation assumptions (`Ideal.Realises`, `NullifierHashCR_24`, `SaltFamilyCR_24 d1`, `Opening.collide`) at Plonky3 `0.6.1`'s `128`-bit round schedule, SHA-256 `2¹²⁸` birthday saturation, cross-call wallet entropy freshness, and SBF compiler and Solana runtime correspondence.

## 7. Provenance

This audit was performed on branch `v2-128-d1soundref` at commit `25933ac4591` against candidate [V2-PIN-4](V2-PIN-4.md) (`pin_check4.sh`: `35 / 35` pass). All certificate regenerations, clean `361`-module Lean compilations, frozen Aeneas comparisons, and referee probes ran on `BUILD_HOST` under `BUILD_USER` inside isolated `6G/8G` zero-swap user scopes using Rust `1.94.1`, Lean `4.36.0-rc2` (`b35cb10c`), and Aeneas (`0d21a9ec`), without modifying Rust sources, overlays, pins, or files outside `docs/v2-128`.
