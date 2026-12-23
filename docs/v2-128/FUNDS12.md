# Aspis V2 End-to-End Soundness on V2-PIN-5: Discharging `TwoSliceAgreement` and Adaptive Variable-Payment Owner Extraction (`funds12`)

## Status and Target Assessment

Target not yet established. In this milestone we discharged the two remaining soundness obligations listed in `docs/v2-128/FUNDS11.md` against `V2-PIN-5` (`docs/v2-128/V2-PIN-5.md`) without adding any new runtime axiom and without using `ProposedAsq2VerifierCpiRow24`. First, we discharged `TwoSliceAgreement` (and its equivalent `COMPOSE5`/`COMPOSE6` predicates `OtherCalls` and `Agreement`) directly from the translated `V2-PIN-5` verifier and Pool code (`AspisV2/Funs.lean` `323ccaad`, `AspisV2Pool/Funs.lean` `5b6689ea`) by retaining the concrete executed verifier CPI context already witnessed inside `V2.Funds10.AcceptedW24`. Second, we discharged the fixed-payment owner-extraction restriction (`E.SerialReduction` / `E.Reduction` / `E.GamesFor`) for arbitrary adaptive variable payments whose kind (withdrawal or private transfer), withdrawn amount, fee, recipient, anchor root, change commitment, envelope, and proof are chosen adaptively by the adversary `E.build`. Third, we restated `v2_theoremA5_pin5` and `v2_theoremB6_pin5` without those premises while keeping `C : E.Coupling` as the single named premise for honest-user distribution (discharged separately by the client-proof chain `clientproof5`).

All five Lean modules in `docs/v2-128/funds12/` compiled sequentially on `BUILD_HOST` with exit code `0`, zero warnings, zero `sorry`, zero `native_decide`, zero custom mathematical axioms, and zero swap under `6G`/`8G` cgroup memory limits. The broader 128-bit single-transaction objective remains open because separate obligations sit outside `funds12`: discharging `E.Coupling` from the compiled Rust prover (`clientproof5`), establishing binary correspondence between the compiled SBF ELFs (`72256713`, `48502802`) and their Aeneas Lean translations (`323ccaad`, `5b6689ea`), obtaining a worst-case analytical compute-unit upper bound alongside the measured LiteSVM figures, and deciding whether to adopt any lower-level return-data attribution row at the `invoke_for_return_data_v1` syscall boundary.

Every quantitative statement below is labelled as **proved** (checked by Lean 4.36.0-rc2 against `V2-PIN-5`), **measured** (timed by `/usr/bin/time` on `BUILD_HOST` or observed by `pin_check5.sh`), or **estimated**.

## 1. Pinned Target and Build Hygiene

Before editing any Lean file we ran `bash docs/v2-128/pin_check5.sh .` on base revision `03dd6490f97cca6c224c58d01151807fb4afb91c` (**measured**: 38 passed, 0 failed). The pinned artefacts are:

| Artefact | Pin-5 identifier / SHA-256 prefix |
| --- | --- |
| Base Rust commit | `43efee80665356da7e07ca4cbb9617f7f1f01cbc` |
| Verifier Lean translation (`AspisV2/Funs.lean`) | `323ccaadd349a76a...` |
| Prover Lean translation (`AspisV2Prover/Funs.lean`) | `6dd16b61185fdb73...` |
| Pool Lean translation (`AspisV2Pool/Funs.lean`) | `5b6689ead0d7c3e7...` |
| Verifier ELF (`pin5/pin5-elf.tsv`) | `722567136051d4bf...` (1,761,064 bytes) |
| Pool ELF (`pin5/pin5-elf.tsv`) | `48502802b3051d76...` (505,272 bytes) |
| Lean toolchain | `leanprover/lean4:v4.36.0-rc2` (`b35cb10cf2ced51a...`) |

All read-only PIN-5 `.olean` directories placed on `LEAN_PATH` on `BUILD_HOST` were checked for exact `Funs.lean` hash identity before compilation. New objects were compiled into a fresh isolated scratch directory and deleted once receipts were collected; no file outside `docs/v2-128` and no pre-existing cache directory was modified.

## 2. Discharging `TwoSliceAgreement` from the Translated Verifier and Pool Code

### 2.1 Root Cause of `TwoSliceAgreement` / `OtherCalls`

In `docs/v2-128/compose/Adapter.lean` and `docs/v2-128/compose5/` (`COMPOSE5`/`COMPOSE6`), the predicate `V2.Compose.Invoked q c` existentially quantified over the verifier program ID `id`, the forwarded 7-account slice `accounts`, and the return vector `vec`:

```lean
def Invoked (q : Query) (c : Call) : Prop :=
  ∃ id accounts vec,
    AspisV2.r1_pool_adapter_w24.process_w24 id accounts q.data = .ok (.Ok vec) ∧
    alloc.vec.Vec.deref vec = q.ret ∧
    VerifiedAt c id accounts q.data vec
```

Because `AspisV2.r1_pool_adapter_w24.encode_result_w24` hashes `live_seq` and `pay_bytes` and copies `afterstate_bytes` into the 888-byte return payload `q.ret`, while omitting the 848-byte `live_tree_bytes` and the 65,372-byte STARK `proof` from `q.ret`, two distinct verifier executions on different account slices can legitimately accept distinct randomised proofs for the same `(q.data, q.ret)`. Consequently, universal quantification over `Invoked q c` inside `PhysicalRuntime.replay` forced an unprovable proof-uniqueness obligation (`OtherCalls`, equivalently `TwoSliceAgreement` in `COMPOSE6`).

### 2.2 Executed-CPI Determinism in `docs/v2-128/funds12/CpiContext.lean`

Inspecting `V2.Funds10.AcceptedW24` shows that the Pool execution already exposes the concrete executed verifier CPI pair `(verifier.key, accounts)` through `DispatchLinkW24` and `Forwarded a layout accounts`, with no additional runtime assumption and without `ProposedAsq2VerifierCpiRow24`. In `docs/v2-128/funds12/CpiContext.lean` we defined:

- `InvokedOn id accounts q c`, which fixes the concrete `(id, accounts)` passed to `process_w24`;
- `AcceptedW24On p q id accounts`, which exposes `(verifier.key, accounts)` directly from `AcceptedW24` (`acceptedW24_iff_exists_on` proves exact equivalence `AcceptedW24 p q ↔ ∃ id accounts, AcceptedW24On p q id accounts`);
- `PhysicalRuntimeOn E spec cpi` and `VisibleRuntimeOn E spec cpi`, which bind each settled spend `q ∈ E.spends s` to its concrete executed CPI `(id, accounts) = cpi s q` via `acceptedOn` and narrow `replay` from `∀ c, Invoked q c` to `∀ c, InvokedOn (cpi s q).1 (cpi s q).2 q c`.

From the translated `V2-PIN-5` verifier (`AspisV2/Funs.lean` `323ccaad`) we proved:

1. `auth_master_domain_eq_payment` (**proved**): for every variable payment request `req` accepted by `AspisV2.r1_pool_adapter_w24.auth_master_and_registry_w24`, the returned `masterHash` equals `PaymentPublic24.deployment_domain req.payment`.
2. `verifiedAt_unique` and `invokedOn_unique` (**proved**): for fixed `(id, accounts, q)`, the translated verifier code (`decode_terminal_request_24`, `auth_master_and_registry_w24`, `try_borrow_data`, `build_payment_public_24`, and the slice projections at offsets `0..848` and `848..66220`) unconditionally determines all 12 fields of `Call`, yielding `c₁ = c₂`.
3. `invokedOn_two_slices` (**proved**): for fixed `(id, accounts, q)`, both unhashed slices (`c₁.slices.live_tree_bytes = c₂.slices.live_tree_bytes` and `bytes c₁.proof.val = bytes c₂.proof.val`) agree unconditionally across every variable payment.
4. `invokedOn_unique_of_acceptedOn` (**proved**): every `AcceptedW24On p q id accounts` determines a unique `c` satisfying `InvokedOn id accounts q c`.
5. `PhysicalRuntimeOn.ofPhysicalRuntime` (**proved**): every `V2.Funds11.PhysicalRuntime E spec` implies `∃ cpi, PhysicalRuntimeOn E spec cpi`, establishing that replacing `PhysicalRuntime` by `PhysicalRuntimeOn` strictly weakens the runtime premise while preserving `TheoremA5Result` verbatim.

### 2.3 Witness-Only Step-3 Discharge in `docs/v2-128/funds12/Step3Discharge.lean`

In the isolated witness-only file `docs/v2-128/funds12/Step3Discharge.lean`, we instantiated the concrete Step-3 withdrawal capture (`48502802` / `72256713`) from `docs/v2-128/compose5/Withdrawal.lean`:

- `signedInvocationOn` and `invokedOn_eq_signed` (**proved**): on the concrete forwarded CPI `(keyAt s 9, forwarded s h)`, every `InvokedOn` call equals `signedCall` verbatim without `TwoSliceAgreement`, `OtherCalls`, or `Agreement`.
- `jointWithdrawal_no_twoSlice` (**proved**): discharges `AcceptedW24On`, both the `PhysicalRuntimeOn` replay obligation and the `VisibleRuntimeOn` visible-trace replay obligation, `authorisedOn F cpi a (withdrawal k) 0`, and `F.authorised a (withdrawal k) 0` unconditionally without `TwoSliceAgreement`, `OtherCalls`, `Agreement`, or `ProposedAsq2VerifierCpiRow24`.

## 3. Discharging Adaptive Variable-Payment Owner Extraction

### 3.1 Why `Extract10` Only Covered Fixed Payment Vectors

In `docs/v2-128/compose/Security.lean` and `docs/v2-128/funds11/ComposedSoundness.lean`, redirect resistance took `A : E.SerialReduction t` (or `A : E.Reduction t`) and `crypto : E.GamesFor A` built over `Extract10.Op`. Because `Extract10.Op` had no SHA-256 query opcode, an adversarial payment builder `E.build` that varied the payment kind, withdrawn amount, fee, or recipient adaptively as a function of the public challenge `publish E.schedule x` and interactive SHA-256 transcript could not be compiled into a fixed-payment `Extract10` program.

### 3.2 Wire-Level Variable-Payment Extractor in `docs/v2-128/funds12/VariableRedirect.lean`

To eliminate `E.SerialReduction`, `E.Reduction`, and `E.GamesFor` while keeping `C : E.Coupling` as the single honest-user distribution premise, we routed redirect resistance through the simulated campaign `Live.simCampaign` and the public-data wire extractor:

1. **Trace transfer (`recorded_tr_ask_to_tr_pure_final`, proved)**: On any simulated execution `res = Wire.interact v2EquivF_comp (E.plan x).family (record (E.plan x).client [] []) start sw` avoiding `V2.SimSound3.TxDigestHit` and `V2.Campaign.Live.missing`, every SHA-256 request issued by the `V2-PIN-5` verifier (`Observed.verify_unobserved_with_slices`) across all nine Fiat-Shamir transcript phases, all six FRI final-round folds, and all three merged Merkle trees (`c0`, `c1`, `c2`) maps outside `res.P_tx` (proved symbolically using the exact section lengths and `IffParam.V2.Refine.*` determinism theorems). Consequently, verifier acceptance recorded against the adversarial view trace `res.tr_ask` transfers directly to `res.tr_pure_final` for any adaptive variable payment `pay` and proof `b` accepted on `res.tr_ask`.
2. **Public-data wire extractor (`wireAlgorithm`, `wireBatchSteps_le`, proved)**: `wireAlgorithm E.build pub sw` simulates the public-challenge interaction `Wire.interact` using only `pub = publish E.schedule x` and the simulated oracle tape `sw : Live.Tape Npriv Qpriv`, applies `V2.Campaign.toBatch` and `Pin3.B3.recoverBatch` to every submitted adaptive variable payment offer `i : Fin k`, and returns the extracted opening `(w.owner_sk, w.owner_salt)` whenever `V2.ZK3.Campaign.openedD1` succeeds. We proved `wireBatchSteps_le`:
   $$\mathrm{wireBatchSteps}\;k \le 5912\,(Q_{\mathrm{priv}} + 1124\,N_{\mathrm{priv}}) + 99\,014\,419\,355\,k,$$
   matching the `V2.Campaign.work Npriv Qpriv k U` work-accounting predicate (`wireAccounted_within`).
3. **Adaptive redirect reduction (`variable_redirectOn_core`, `variable_redirectOn_le`, `variable_redirectOn_level_le`, proved)**: Under `VisibleRuntimeOn E spec cpi` (requiring the executed verifier's SHA-256 queries to appear in the visible trace `(E.out s).1`, which `C.asks` guarantees is a sublist of `E.trace s`) and `C : E.Coupling`, we proved `viewOfferRedirect_of_redirectOn` and transported the redirect event from `E.law` through `C.coupled` and `V2.MultiRho3.runningPrivacy` (`simulate_view_of_privacyLimit`) to `simWorldLaw v2EquivF_comp Npriv Qpriv`. On clean simulated tapes, `sim_viewOfferRedirect_hits` extracts a D1 opening `w` for the fresh adaptive payment and splits on whether `(w.owner_sk, w.owner_salt)` matches the target owner input (`V2.Redirect2.guessed`) or collides on the nullifier (`V2.Redirect2.clash`). Summing over `x : Keys h` yields:
   - `variable_redirectOn_le` (**proved**):
     $$\Pr_{E.\mathrm{law}}[\mathrm{redirectOn}\;E\;\mathrm{cpi}] \le \mathrm{overheadPriv} + \mathrm{openingBound}(\mathrm{work}\;N_{\mathrm{priv}}\;Q_{\mathrm{priv}}\;k\;U,\;h,\;m)$$
     under `wireAccounted`, `OwnerNfPre`, and `NullifierCR`;
   - `variable_redirectOn_level_le` (**proved**):
     $$\Pr_{E.\mathrm{law}}[\mathrm{redirectOn}\;E\;\mathrm{cpi}] \le \mathrm{overheadPriv} + 2 \cdot \mathrm{level}(\mathrm{work}\;N_{\mathrm{priv}}\;Q_{\mathrm{priv}}\;k\;U)$$
     under `wireAccounted`, `OwnerNfPreLevel`, and `NullifierCRLevel`, where
     $$\mathrm{overheadPriv} = \mathrm{privacyLimit} + \frac{1369\,N_{\mathrm{priv}}\,(Q_{\mathrm{priv}} + 1124\,N_{\mathrm{priv}})}{2^{256}} + \mathrm{oracleCost}(Q_{\mathrm{priv}} + 1124\,N_{\mathrm{priv}}).$$

In `docs/v2-128/funds12/Step3Discharge.lean`, `adaptivePay_nonconstant` and `nonvacuity_v2_theoremB6_pin5_adaptive_variable` (**proved**) construct an explicit adaptive builder `adaptivePay` whose payment kind (`transfer`), withdrawn `amount`, `fee`, and `recipient` all vary non-constantly with `publish E.schedule x`, and invoke both `v2_theoremB6_pin5` and `v2_theoremB6_pin5_level` directly.

## 4. Before and After: Restated End-to-End Theorems

### 4.1 Unaided Soundness Theorem (`v2_theoremA5_pin5`)

**Before (`docs/v2-128/funds11/ComposedSoundness.lean`)**:

```lean
theorem v2_theoremA5_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance) :
    TheoremA5Result E spec ops events extW external allowance
```

**After (`docs/v2-128/funds12/ComposedSoundness.lean`)**:

```lean
theorem v2_theoremA5_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {cpi : CpiMap R h Q}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (rt : PhysicalRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext E spec ops events extW external allowance) :
    TheoremA5Result E spec ops events extW external allowance
```

**Change summary for `v2_theoremA5_pin5`**: The conclusion `TheoremA5Result` is unchanged verbatim (STARK soundness `≤ starkTerm Q k + shaTerm Q`, quantitative chronological UTXO conservation and vault solvency `≤ starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance)`, marker uniqueness and retention, physical native-SOL or legacy-SPL vault custody, strict-drop authorisation, and cross-crate `binding_24` equality). The only change is strictly weakening `rt : PhysicalRuntime E spec` (which quantified over existential `Invoked q c` and triggered `TwoSliceAgreement`) to `rt : PhysicalRuntimeOn E spec cpi` (quantifying over the concrete executed CPI `InvokedOn (cpi s q).1 (cpi s q).2 q c`). Compatibility theorem `v2_theoremA5_pin5_of_physical` lifts any `FUNDS11.PhysicalRuntime` into `v2_theoremA5_pin5`. Neither `E.Coupling`, `E.SerialReduction`, `TwoSliceAgreement`, nor `ProposedAsq2VerifierCpiRow24` appears.

### 4.2 Full Composed Soundness Theorem (`v2_theoremB6_pin5`)

**Before (`docs/v2-128/funds11/ComposedSoundness.lean`)**:

```lean
theorem v2_theoremB6_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance)
    (C : E.Coupling) (A : E.SerialReduction t) (crypto : E.GamesFor A) :
    TheoremB6Result E spec ops events extW external allowance t
```

**After (`docs/v2-128/funds12/ComposedSoundness.lean`)**:

```lean
theorem v2_theoremB6_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {cpi : CpiMap R h Q}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : VisibleRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext E spec ops events extW external allowance)
    (C : E.Coupling)
    (paid : wireAccounted E.schedule E.build meter U)
    (pre : OwnerNfPre meter)
    (cr : NullifierCR meter) :
    TheoremB6Result12 E spec cpi ops events extW external allowance U

theorem v2_theoremB6_pin5_level (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {cpi : CpiMap R h Q}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : VisibleRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext E spec ops events extW external allowance)
    (C : E.Coupling)
    (paid : wireAccounted E.schedule E.build meter U)
    (pre : OwnerNfPreLevel meter)
    (cr : NullifierCRLevel meter) :
    TheoremB6LevelResult12 E spec cpi ops events extW external allowance U
```

**Change summary for `v2_theoremB6_pin5`**:

| Aspect | Before (`FUNDS11`) | After (`FUNDS12`) |
| --- | --- | --- |
| Verifier CPI replay premise | `PhysicalRuntime` (existential `Invoked`, requiring `TwoSliceAgreement`/`OtherCalls`) | `VisibleRuntimeOn E spec cpi` (concrete executed CPI `InvokedOn`, verifier queries visible in `(E.out s).1`, no `TwoSliceAgreement`, no `ProposedAsq2VerifierCpiRow24`) |
| Payment-vector scope | Fixed payment vectors only via `A : E.SerialReduction t` / `E.Reduction t` | Arbitrary adaptive variable payments (`transfer`, `amount`, `fee`, `recipient`, `anchor`, `change`, `env`, `proof`) via `wireAlgorithm E.build` |
| Honest-user distribution premise | `C : E.Coupling` | `C : E.Coupling` (unchanged; single named premise, discharged separately by `clientproof5`) |
| Cryptographic redirect assumptions | `crypto : E.GamesFor A` (fixed-payment `Extract10` games) | `wireAccounted` + `OwnerNfPre` + `NullifierCR` (or `OwnerNfPreLevel` + `NullifierCRLevel` at `level t = min(1, t / 2^128)`) |
| Redirect event and bound | `mass E.law E.redirect ≤ starkTerm Q k + shaTerm Q + 3 * level (t + Extract10.overhead h k)` | `mass E.law (redirectOn E cpi) ≤ overheadPriv + openingBound (work Npriv Qpriv k U) h m` (or `overheadPriv + 2 * level (work Npriv Qpriv k U)`) |
| Unaided soundness & privacy | `TheoremA5Result` + `privacyLimit < dy 130` (`< 2^-130.24`) | Identical `TheoremA5Result` + identical `privacyLimit < dy 130` (`< 2^-130.24`) |

## 5. Isolation Audit (`docs/v2-128/funds12/Isolation.lean`)

Following the owner's 16 December 2026 isolation rule, `docs/v2-128/funds12/Isolation.lean` imports only `funds12.ComposedSoundness` and executes a `run_cmd` environment audit over all 21 headline soundness declarations. The audit compiled with exit code `0`, confirming that zero witness-only namespaces (`V2.Funds12.Step3Discharge`, `V2.Funds11.NonVacuity`, `V2.Compose.Step3`, `V2.Compose.Step3.Capture`, `V2.Compose.Codec`, `V2.Compose.Realisability`), zero witness-only liveness rows (`stackHeightLivenessRow`, `clearReturnDataLivenessRow`, `sysvarLivenessRow`), zero occurrences of `ProposedAsq2VerifierCpiRow24`, zero occurrences of `TwoSliceAgreement` / `OtherCalls`, and zero occurrences of `E.SerialReduction` / `E.Reduction` / `E.GamesFor` enter any headline soundness theorem.

## 6. Compilation Receipts and `#print axioms` Audit

All five modules were compiled sequentially from a clean `lib/funds12/` directory on `BUILD_HOST` inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lake env lean -j1 -M7000 -DElab.async=false` (reproduction script: `docs/v2-128/funds12/check.sh`). Recorded receipts (`docs/v2-128/funds12/runs.tsv`, **measured**):

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 | `#print axioms` reports |
| --- | --- | --- | --- | --- | --- | --- |
| `funds12/CpiContext` | `0` | `13.05` | `4,887,256` | `0` | `1930194ad6286de5448af9d01c83cc85be5253ef9d7c3fe726425d88fdc51b05` | `15` |
| `funds12/VariableRedirect` | `0` | `6.34` | `4,948,868` | `0` | `37ea9db3bdbce5b85e73aba1d0e4e23b592f69d2e600763f59ccc8feac9edfe5` | `10` |
| `funds12/ComposedSoundness` | `0` | `1.79` | `4,841,932` | `0` | `8d152b73993a30eca0b24f7cdb0caf8a741c412825181388d6f3ba60753cbe5f` | `4` |
| `funds12/Isolation` | `0` | `5.65` | `4,842,132` | `0` | `0374a88de1d92a5212e4b5e236bb4ed35a7ae47c379ba2f1a200871691f54eb5` | `21` |
| `funds12/Step3Discharge` | `0` | `3.36` | `4,919,500` | `0` | `d0c889a1f8a0bafb8281efc272a368093758cd763f073db31f85f5d303ae58c5` | `6` |

Total wall time across all five modules was **30.19 s** (**measured**), maximum peak RSS was **4,948,868 KiB** (~4.72 GiB, well below the 6 GiB `MemoryHigh` and 8 GiB `MemoryMax` bounds), and swap activity was **0** on every module.

The full verbatim `#print axioms` output (56 theorem reports across all five modules) is stored in `docs/v2-128/funds12/axioms.txt`. Summary of axiom footprints:

- Pure arithmetic, trace, and probability theorems (`tr_ask_consistent`, `wireBatchSteps_le`, `wireAccounted_within`, `simulate_view_of_privacyLimit`, `adaptivePay_nonconstant`): `[propext, Classical.choice, Quot.sound]` only (`0` external declarations).
- Verifier-side CPI and transcript-transfer theorems (`recorded_tr_ask_to_tr_pure_final`, `call_logged_of_sublist`, `sim_viewOfferRedirect_hits`, `auth_master_domain_eq_payment`, `verifiedAt_unique`, `invokedOn_unique`, `invokedOn_two_slices`, `signedInvocationOn`, `invokedOn_eq_signed`): `[propext, Classical.choice, Quot.sound]` plus `5` to `35` Aeneas-generated Rust stdlib / Solana SDK external declarations from `AspisV2` and `AspisV2Pool`.
- Pool-side CPI equivalence and restated end-to-end theorems (`acceptedW24_iff_exists_on`, `invokedOn_of_acceptedOn`, `invokedOn_unique_of_acceptedOn`, `PhysicalRuntimeOn.sound`, `PhysicalRuntimeOn.chronoFailure_mass_le`, `variable_redirectOn_core`, `variable_redirectOn_le`, `variable_redirectOn_level_le`, `v2_theoremA5_pin5`, `v2_theoremA5_pin5_of_physical`, `v2_theoremB6_pin5`, `v2_theoremB6_pin5_level`, `jointWithdrawal_no_twoSlice`, `nonvacuity_v2_theoremA5_pin5_funds12`, `nonvacuity_v2_theoremB6_pin5_adaptive_variable`): `[propext, Classical.choice, Quot.sound]` plus `80` or `81` Aeneas-generated Solana SDK / Rust stdlib external declarations (matching `FUNDS11` exactly).
- Zero occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `native_decide`, custom mathematical axioms, or `ProposedAsq2VerifierCpiRow24`.

## 7. Remaining Obligations Beyond `funds12`

Establishing the full V2 128-bit single-transaction objective still requires:

1. Discharging `E.Coupling` from the compiled `V2-PIN-5` Rust prover (`AspisV2Prover/Funs.lean` `6dd16b61`, handled separately by `clientproof5`).
2. Establishing binary correspondence between the compiled SBF ELFs (`72256713`, `48502802`) and their Aeneas Lean translations (`323ccaad`, `5b6689ea`).
3. Providing a worst-case analytical compute-unit upper bound complementing the measured LiteSVM single-transaction CU figures.
4. Deciding whether to adopt a lower-level `invoke_for_return_data_v1` attribution row in the V2 runtime ledger to replace the `DispatchLinkW24` abstraction directly at the syscall boundary (independent of `ProposedAsq2VerifierCpiRow24`, which is unused).
