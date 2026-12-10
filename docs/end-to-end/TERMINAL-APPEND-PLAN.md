# Plan: Deriving `TerminalAppendVerified` from Verifier Soundness (M-F1-6 Open Item 1)

- **Status (updated, fifth pass: lane codec, forward-run adapter and `TerminalAppendVerified` from acceptance proved modulo two named premises, see `E2E-F16-RESULT.md` "Fifth pass"; fourth pass:)**  Stages 4 and 5 and the verifier-side assembly are now proved on the CURRENT pin (`E2EPoseidonCompressBridge`, `E2ETransitionLoopShape`, `E2ETerminalAppendBridge`, `E2ETerminalAppendRun`); Stage 1 identification of the Pool's lane and result with the verifier's (`AppendLinks`) and the forward-run adapter remain open. See `E2E-F16-RESULT.md`, section "Fourth pass". Not yet built against the HVZK pin.
- **Scope:** Closes Open Item 1 of [`docs/end-to-end/REVIEW-gm-e2ef16b.md`](REVIEW-gm-e2ef16b.md) by replacing the open per-terminal-root hypothesis `TerminalAppendVerified` / `TerminalRootAppendSound` in `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant` (Headline 2) with a theorem derived from `AspisX1` verifier soundness and `validate_transition`.
- **Pool stability:** `AspisX2` (`proofs/extracted/pool-v2-notes/src/AspisX2/*`) is byte-identical on the HVZK pin; none of the Pool-side M-F1-6 modules need to change when the verifier bridge is added.

---

## 1. Exact Target Predicate to Derive

In `proofs/end-to-end/E2ELeafTreeCore.lean:2389–2408`, a single terminal Pool root (`ASQ8`: `PrivateTransfer` or `Withdrawal`, SPL or Native SOL) targeting `master` with decoded `inputs : pair_forest.TerminalInputsV1` and verifier return value `result : PoolV1PairForestTerminalResultV1` needs:

```lean
def TerminalAppendVerified
    (lane : Lane12)
    (req : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) : Prop :=
  let prev := toIncrTree lane.tree
  let pair := terminalOutputPairDigest req
  let c := carryLevel 20 prev.nextIdx
  prev.nextIdx < 2 ^ 20 ∧                                                                  -- (C1)
  CanonicalWords11 pair ∧                                                                   -- (C2)
  afterstate.next_pair_index.val = prev.nextIdx + 1 ∧                                       -- (C3)
  afterstate.next_root =
    appendPathPrefix poolCompress poolEmptyLeaf prev.nextIdx prev.frontier pair 20 ∧        -- (C4)
  (∀ hc : c < 20,
    frontierAt afterstate.next_frontier ⟨c, hc⟩ =
      appendPathPrefix poolCompress poolEmptyLeaf prev.nextIdx prev.frontier pair c) ∧      -- (C5)
  (∀ level : Fin 20, level.val ≠ c →
    frontierAt afterstate.next_frontier level =
      if level.val < c ∨ bitAt prev.nextIdx level.val = false then
        emptyNode poolCompress poolEmptyLeaf level.val
      else
        prev.frontier level)                                                                -- (C6)
```

Once `TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate` is derived for the root's single forward run under its per-invocation `env : InvocationSyscalls7`, `AspisE2E.LeafTreeCore.terminalRootAppendSound_of_forward_run` (`E2ELeafTreeCore.lean:2514`) immediately discharges `TerminalRootAppendSound env pool masterBytes root`, closing Open Item 1 in Headline 2.

---

## 2. Exact Verifier Theorems to Use (End-to-End Proof Chain)

The derivation splits cleanly into six stages. Almost every heavy theorem already exists on `main` / `codex/hvzk-pin-20261209`; the missing work is a focused cross-program codec/representation glue module (`proofs/end-to-end/E2ETerminalAppendBridge.lean`).

### Stage 1 — Pool Terminal CPI Call (`AspisX2`) → Concrete Verifier Acceptance (`AspisX1`)

Existing theorems:
1. **`AspisRefine.Payment.handler_context19`** (`proofs/soundness/relayer-updates/refine/AspisPaymentExperiment19.lean:48`):
   Converts a successful Pool terminal CPI call (`HandlerSuccess19`) into `RunContext19 dc lc run c`, tying the Pool's `verifyTrace` CPI instruction/accounts/return-data to a concrete `EntryContext` `c`.
2. **`AspisRefine.Payment.concrete_result`** (`proofs/soundness/verifier-and-pool/refine/AspisPaymentResult.lean:12`):
   From `ConcreteVerifierAccepts dc lc ix infos returned`, extracts `owned`, `slot`, 792-byte `bytes`, `resultData`, verifier request `req_v`, `validated : ValidatedAsqa`, `pub : EmittedPublic`, and `proofSlice` such that:
   - `r1_pool_adapter.owned.stage2_owned ix.program_id owned ix.data.slice slot = .ok (.Ok bytes)`,
   - `r1_pool_adapter.owned.validate_asq8 ix.program_id owned ix.data.slice slot = .ok (.Ok validated)`,
   - `PoolV1PairForestTerminalStatementV1.semantic_public validated.statement = .ok pub`,
   - `encode_pool_v1_pair_forest_terminal_result_v1 (statementResult validated.statement) = .ok (.Ok bytes)`,
   - `returned = some (ix.program_id, resultData)` with `resultData.slice.val = bytes.val`.
3. **`AspisE2E.Custody.runContext19_rustVerdict_true`** (`proofs/end-to-end/E2ESplCustodyBridge.lean:177`, invoking **`AspisRefine.Stage2.deployed_acceptance_oca_lib`**):
   Under `AspisContracts.RuntimeSha256Value.digest H`, `AspisContracts.CoreIteratorAny.chunksExactU8`, and `AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact`, proves `rustVerdict H c = true` (equivalently `∃ input, RustAccepts c H input`).
4. **`AspisE2E.CodecBridge.pool_encode_verifier_decode_eq`** (`proofs/end-to-end/E2ERequestCodecBridge.lean`):
   Identifies the verifier's decoded request `req_v` (`AspisX1`) with the Pool's `inputs.request` (`AspisX2`) via `Codecs.poolPoolV1PairForestTerminalRequestV1 req_v = inputs.request`, with zero `RequestCodecAgreement` hypothesis.

New glue lemmas to write in `E2ETerminalAppendBridge.lean`:
- **`result_verifier_encode_pool_decode`** (mirror of `E2ERequestCodecBridge.pool_encode_verifier_decode_eq` on the 792-byte return payload): proves that if `AspisX1.encode_pool_v1_pair_forest_terminal_result_v1 (statementResult validated.statement) = .ok (.Ok bytes)` and `AspisX2.decode_pool_v1_pair_forest_terminal_result_v1 s = .ok (.Ok result)` on `s.val = bytes.val`, then `result.verified_afterstate` (`AspisX2`) equals the Pool-side projection of `scanned.candidate_afterstate` (`AspisX1`) inside `validated.statement`.
- **`lane_snapshot_pool_verifier_eq`**: combines `AspisRefine.Adapter.validate_asq8_success` with `EntryData` + `dc` on the shared lane account (`infos[2]`) to identify `t.live_snapshot` (`AspisX1` `Transition.live_snapshot`) with `inputs.lane.tree` (`AspisX2`), yielding `t.live_snapshot.next_pair_index = inputs.lane.tree.next_leaf_index` and `t.live_snapshot.frontier = inputs.lane.tree.frontier`.

### Stage 2 — Verifier Campaign Soundness → Extracted `Rspend decoded w` and `AppendBinding decoded`

Existing theorems:
1. **`AspisBlitzRustClean.rust_campaign_soundness_final`** and **`AspisBlitzRustClean.rust_campaign_soundness_split_filter3_clean`** (`proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean:26`), wrapped by **`AspisE2E.Verifier.rust_campaign_soundness_strict_d4`** (`proofs/end-to-end/E2EVerifierSoundness.lean:123`):
   For any unaided adversary (`Q` hash queries, `k ≥ 1` verifier submissions) under `AspisContracts.CoreIteratorAny.chunksExactU8` and `AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact`, bounds the failure mass of `rustFails`:
   $$\mathrm{rustCampaignMass}\; D\; d\; \mathrm{adv}\; k\; g \le \frac{Q + k}{2^{100}}.$$
2. **`AspisE2E.Verifier.not_rustFails_extracts_valid`** (`proofs/end-to-end/E2EVerifierSoundness.lean:203`, via **`extractWords_some_valid`** at `:184` and **`AspisR1.GSByteJointSpendExtractor.returned_valid`**):
   On any `(H, coins)` avoiding `rustFails`, every accepted submission `r ∈ runs` (`r.reply = true`) yields `decoded : R0P.Public M31Exact` and `w : Wspend` satisfying:
   - `SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded`, and
   - `AspisR1.SpendRelation.Rspend decoded w`.
3. **`AspisR1.SpendRelation.Rspend`** (`proofs/foundations/relayer-updates/SpendRelation.lean:42–47`):
   Already contains **`AspisR1.SpendRelation.AppendBinding decoded`** (`proofs/foundations/core/SpendAppendBinding.lean:17–22`) as its final conjunct (`hr.2.2.2.2.2`), which is proved inside the extractor from:
   - **`AspisR1.SpendRelationExtraction.append_of_production`** (`proofs/foundations/relayer-updates/R1SpendRelationExtraction.lean:19`),
   - **`AspisR1.AppendSemantics.of_production`** (`proofs/foundations/core/R1AppendSemantics.lean:56`),
   - **`AspisR1.AppendPath.next_root`** & **`AspisR1.AppendPath.next_frontier_carry`** (`proofs/foundations/core/R1AppendPath.lean:93, 102`),
   - **`AspisR1.AppendPair.transfer_output`** & **`AspisR1.AppendPair.withdrawal_output`** (`proofs/foundations/core/R1AppendPair.lean`).

   Concretely, `AppendBinding decoded` delivers:
   ```lean
   ∃ pair, SpendRelation.outputPair decoded = some pair ∧
     decoded.nextRoot = AppendPath.pathPrefix decoded pair 20 ∧
     ∀ hc : digestCarry decoded.nextPairIndex < 20,
       decoded.nextFrontier ⟨digestCarry decoded.nextPairIndex, hc⟩ =
         AppendPath.pathPrefix decoded pair (digestCarry decoded.nextPairIndex)
   ```

### Stage 3 — Emitted Public Wire Identification (`decoded` ↔ `(p_v, t)`)

Existing theorems:
1. **`AspisE2E.Custody.callerInputs_validate_eq`** (`proofs/end-to-end/E2ESplCustodyBridge.lean:63`), **`AspisRefine.Adapter.validate_asq8_success`**, and **`AspisRefine.Adapter.reconstruct_asq8_statement_success`**:
   Identifies `pub : EmittedPublic` with `.Transfer p_v t` (for `PrivateTransfer`) or `.Withdrawal p_v t` (for `Withdrawal`), where `t = (authenticatedCommon auth scanned.candidate_afterstate).lane_transition`.
2. **`AspisE2E.Verifier.emitted_transfer_decoded_eq`** (`proofs/end-to-end/E2EVerifierSoundness.lean:265`) and **`AspisE2E.Verifier.emitted_withdrawal_decoded_eq`** (`proofs/end-to-end/E2EVerifierSoundness.lean:235`), backed by **`AspisRefine.Semantic.BindPublicEmission.public_transfer_model_bytes`** / **`public_withdrawal_model_bytes`** (`proofs/soundness/relayer-updates/refine/bind/BindPublicEmission.lean:99, 197`) and **`AspisRefine.Semantic.parsePublic_some_decode`** (`AspisSemanticPublicProjection.lean:13`):
   Proves `decoded = SemanticPublicWire.toPublic (BindPublicEmission.transferWire p_v t)` (resp. `withdrawalWire p_v t`), plus `CanonTransitionBytes t` and canonicality of `p_v`'s digests (`public_{transfer,withdrawal}_canonical_from_success`).
   By definition of `transferWire` / `withdrawalWire` (`BindPublicEmission.lean:77–96, 139–158`), this directly equates:
   - `decoded.nextPairIndex = absIndex t.live_snapshot.next_pair_index`,
   - `decoded.snapshotFrontier = absFrontier t.live_snapshot.frontier`,
   - `decoded.nextRoot = absDigest t.candidate_afterstate.next_root`,
   - `decoded.nextFrontier = absFrontier t.candidate_afterstate.next_frontier`,
   - `decoded.change = absDigest p_v.change_commitment`, and `decoded.recipient = some (absDigest p_v.recipient_commitment)` (for transfers).

### Stage 4 — Verifier Host Pre-Check `validate_transition` → Conjuncts (C1), (C3), and (C6) (`NonCarryShape`)

Because the arithmetic circuit checks only the root and carry cell (`AppendBinding`), the capacity bound **(C1)**, index increment **(C3)**, and all 19 non-carry frontier cells **(C6)** come deterministically from the verifier's host pre-check `validate_transition`:

Existing theorems:
1. **`AspisBlitzRustConvW15.validate_transition_of_rustAccepts`** (`proofs/soundness/rust-verifier/src/AspisBlitzRustConvW15Filter.lean:100`):
   From `RustAccepts c H input`, proves `validate_transition sp = .ok (.Ok ())`.
2. **`AspisBlitzRustConvW15.transitionConsistent_of_validate_transition`** (`proofs/soundness/rust-verifier/src/AspisBlitzRustConvW15Filter.lean:36`):
   Unpacks `validate_transition sp = .ok (.Ok ())` to obtain:
   - `sp.transition.live_snapshot.next_pair_index.val < 2 ^ 20` (**discharges (C1)**),
   - `sp.transition.candidate_afterstate.next_pair_index = next_pair_index + 1` (checked directly inside `validate_transition`, **discharges (C3)**), and
   - `bounded_append_carry next_pair_index = .ok c0` together with `validate_transition_loop { start := 0#usize, «end» := 20#usize } frontier candidate_afterstate next_pair_index c0 = .ok (.Ok ())`.

New glue lemma to write in `E2ETerminalAppendBridge.lean`:
- **`validate_transition_loop_nonCarryShape`**: induction on the 20-iteration loop `validate_transition_loop` proving that for every `level : Fin 20` with `level.val ≠ carryLevel 20 prev.nextIdx`,
  `frontierAt afterstate.next_frontier level = if level.val < c ∨ bitAt prev.nextIdx level.val = false then POOL_V1_PAIR_EMPTY_ROOTS[level] else prev.frontier level`.
  Composing with `AspisE2E.ForestBase.emptyNode_pool_eq_emptyAt3` (`E2EForestCarriedBorrow.lean`) **discharges (C6)** (and corresponds directly to `AspisR1.AppendSemantics.NonCarryShape`, `R1AppendSemantics.lean:16`).

### Stage 5 — Model (`M31Exact`) ↔ Rust (`AspisX2` `Digest12`) Compression & Empty-Root Bridge → Conjuncts (C2), (C4), and (C5)

`AppendBinding decoded` states **(C4)** and **(C5)** in `R0P.Digest M31Exact` using `R0P.nodeCompress` and `AspisR1.AppendNode.frozenEmpty` (`R1AppendNode.lean:77`), whereas `TerminalAppendVerified` states them in `AspisX2` `Digest12 = Array M31 8#usize` using `poolCompress` and `emptyNode poolCompress poolEmptyLeaf`. Four small, purely algebraic glue lemmas close this representation gap:

1. **`absDigest_poolCompress_eq_nodeCompress`** (+ **`poolCompress_canonical`**):
   For canonical `l r : Digest12`, `poolCompress l r` is canonical (`CanonicalWords11`, already proved in `AspisPoolHashTreeLoops2`, **discharging (C2)**) and `absDigest (poolCompress l r) = R0P.nodeCompress (absDigest l) (absDigest r)` (matching `AspisX2.aspis_statement.pool_v1.format.pool_v1_tree_parent` to `R0P.nodeCompress` via the existing Poseidon2 permutation refinement in the verifier cone).
2. **`absDigest_emptyNode_eq_frozenEmpty`**:
   For `level : Fin 21`, `absDigest (emptyNode poolCompress poolEmptyLeaf level.val) = AspisR1.AppendNode.frozenEmpty level` (bridging `AspisPoolHashChainCertified3.checked_chain_nat3` / `POOL_V1_PAIR_EMPTY_ROOTS` to `emptyRootsNat` in `R1AppendNode.lean:77`).
3. **`absDigest_appendPathPrefix_eq_pathPrefix`**:
   20-step induction on `n ≤ 20` proving:
   `absDigest (appendPathPrefix poolCompress poolEmptyLeaf prev.nextIdx prev.frontier pair n) = AspisR1.AppendPath.pathPrefix decoded (absDigest pair) n`,
   using `carryLevel 20 prev.nextIdx = R0P.digestCarry prev.nextIdx` (for `prev.nextIdx < 2^20`) and `bitAt prev.nextIdx level = false ↔ R0P.digestBitZero decoded level`.
4. **`absDigest_injective_of_canonical`**:
   Injectivity of `absDigest : Digest12 → R0P.Digest M31Exact` on canonical words (`CanonicalWords11`, guaranteed for `afterstate.next_root`, `afterstate.next_frontier`, and `appendPathPrefix` by `CanonTransitionBytes t` + `poolCompress_canonical`). Applying injectivity to `AppendBinding decoded` **discharges (C4) and (C5)**.

### Stage 6 — Plugging into Headline 2 & Combined Campaign Soundness

- **Single-world deterministic plug-in:** On any fixed `(H, coins)` avoiding `rustFails`, Stages 1–5 produce `TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate` for every committed terminal root targeting `master`. Applying `AspisE2E.LeafTreeCore.terminalRootAppendSound_of_forward_run env` discharges `TerminalRootAppendSound env pool masterBytes root` in `checkpoint_tree_sequence_invariant` (Headline 2).
- **Combined computational security theorem (Headline 2 + Headline 3 + Verifier Soundness):**
  For an unaided random-oracle adversary making at most `Q` SHA-256 / transcript queries, `k` terminal verifier submissions, and `Q_P` Poseidon2 compression evaluations, union-bounding `rust_campaign_soundness_strict_d4` (`≤ (Q + k) / 2^100`) with `checkpoint_tree_sequence_invariant_with_p2cr` (`≤ poseidon2BirthdayBound Q_P ≤ Q_P^2 / 2^248`) bounds the joint probability of either forging a bad terminal append or forging a colliding alternative 8-lane leaf multiset by:
  $$\Pr[\text{BadAppend} \lor \text{BadMultiset}] \le \frac{Q + k}{2^{100}} + \frac{Q_P^2}{2(2^{31}-1)^8}.$$
  *(Note: lifting multi-root Pool sequences from a single fixed oracle `H` into a random-oracle campaign over `H` requires the same host-parametricity refactor noted in `docs/end-to-end/E2E-RESULT.md` and `proofs/end-to-end/E2ESplCustodyBridge.lean:39–41`, replacing fixed-host `process_pair_forest_terminal_v1` with host-parameterized `process_pair_forest_terminal_with_host_v1`.)*

---

## 3. What Changes on the HVZK Pin (`AspisX1` `copy_residual` Change)

The HVZK pin (`codex/hvzk-pin-20261209`, commits `eb15277a460`, `15762bf2f90`, `e2463e06235`, `12b7a6a9520`) modifies the copy-argument check in the verifier so the prover's LogUp helper is total and pole-free. Below is the exact impact on every layer of the plan above:

### 3.1 Exact `AspisX1` Code Change

In `proofs/extracted/relayer-base/verifier/src/AspisX1/Funs.lean:21659–21669` (SHA-256 `a29cb399… → cd85f828…`), `aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual` changes from:

```lean
  -- Pre-HVZK (main f8885630f3c):
  aspis_core.field.QM31.sub q22 q23
```

to the **muted** copy residual:

```lean
  -- HVZK pin (codex/hvzk-pin-20261209):
  let unmuted ← aspis_core.field.QM31.sub q22 q23
  let q24 ← aspis_core.field.QM31.mul producer_denominator consumer_denominator
  aspis_core.field.QM31.mul q24 unmuted
```

All 6 files of `AspisX2` (`proofs/extracted/pool-v2-notes/src/AspisX2/*`) are **unchanged (byte-identical)**.

### 3.2 Proof-Layer Impact Inside the Verifier Soundness Cone

| Layer / Module | What Changes on the HVZK Pin | Impact on `TerminalAppendVerified` Plan |
|---|---|---|
| `R0P/Copy.lean`, `R0P/CopyMuted.lean` | `copyResidual` = `copyDenomProd * copyResidualUnmuted`; `copy_residual_eq_zero_iff` becomes `copyDenomProd row chi = 0 ∨ unmuted = 0`. | Internal to LogUp soundness; transparent above `CopyLinkBalance`. |
| `R0P/SemDegFamilies.lean`, `R0P/CopyDegMuted.lean`, `R0P/SemVirtualDeg.lean` | `vdeg_copyResidual` `9 → 17`, `vdeg_copyEvaluate` `10 → 18`; **unchanged**: `ldeg_copyFamily ≤ 26`, `vdeg_laneAt ≤ 26`, `vdeg_terminalValue = 27` (`IndDeg 27`). | **Zero change** to `SemBadSets` / `IndDeg 27` soundness budget. |
| `R0P/LogUpChain.lean`, `R0P/LogUpChainMuted.lean` | `logupL1` discharges `copyDenomProd ≠ 0` off `{0} ∪ poleSet t lam`. Fresh `mutedPoleBad` bound proves `≤ 273` pole values per candidate (`mutedPoleBad_card_le_273`), `≤ 544` with numerator roots (`mutedChiRoundBad_card_le_544`), and round-1 mass `≤ 27,300 · (1 + 2^-120) / (2^31 - 1)^4 ∈ [0.0016272, 0.0016273] · 2^-100` (`mutedPoleBad_round1_semChal_mass`). | **Exact match** to the old unmuted pole count (`273` / `544`); `semRoundBudget 1 = 544` and `verifierCharge40` are unchanged. |
| `AspisSemBCopyResidual.lean`, `AspisSemanticCopyTransport.lean` | `SemBFact_copy_residual` adds the two `qm31_mul_refines` steps for `q24` and `out = q24 * unmuted`; `map_copyResidual` unfolds `copyDenomProd` / `copyResidualUnmuted`. | **Statement identical**; refines the new emitted `AspisX1.Funs.copy_residual`. |
| `AspisBlitzRustCleanFinal.lean`, `E2EVerifierSoundness.lean`, `AspisBlitzRustConvW15Filter.lean`, `R1SpendRelationExtraction.lean`, `R1AppendSemantics.lean`, `SpendRelation.lean` | **Zero statement or bound changes.** `rust_campaign_soundness_final`, `rust_campaign_soundness_strict_d4` (`≤ (Q + k) / 2^100`), `not_rustFails_extracts_valid`, `emitted_{transfer,withdrawal}_decoded_eq`, `validate_transition_of_rustAccepts`, `transitionConsistent_of_validate_transition`, and `SpendRelation.AppendBinding` retain **identical** types and bounds. | Stages 1–6 above work **verbatim** on the HVZK pin without altering any statement in the plan! |

### 3.3 Why Implementation Waits for the Sealed HVZK Root

Although every top-level theorem statement in Stages 1–6 is invariant across the `copy_residual` change, every compiled `.olean` in the `AspisX1` cone (`AspisX1.Funs`, `AspisSemBCopyResidual`, `AspisBlitzRustCleanFinal`, `E2EVerifierSoundness`, `E2ERequestCodecBridge`, `E2ESplCustodyBridge`) is hash-bound to `AspisX1/Funs.lean`. Compiling `E2ETerminalAppendBridge.lean` today against the pre-HVZK `pnland-ed79a5b0bb9/stage/objects` would have to be recompiled once the HVZK Step-3 sealed object root lands.

**Execution order once the HVZK root is sealed:**
1. Recompile `E2ERequestCodecBridge`, `E2EVerifierSoundness`, and `E2ESplCustodyBridge` against the HVZK sealed objects (zero source edits expected).
2. Write and compile `proofs/end-to-end/E2ETerminalAppendBridge.lean` implementing the 6 glue lemmas listed in Stages 1, 4, and 5 (`result_verifier_encode_pool_decode`, `lane_snapshot_pool_verifier_eq`, `validate_transition_loop_nonCarryShape`, `absDigest_poolCompress_eq_nodeCompress`, `absDigest_emptyNode_eq_frozenEmpty`, `absDigest_appendPathPrefix_eq_pathPrefix`, `absDigest_injective_of_canonical`) to derive `TerminalAppendVerified` from `RunContext19` + `¬ rustFails`.
3. Add a single corollary in `E2ELeafProvenanceInvariant.lean` (or a thin wrapper module importing both) instantiating Headline 2 with `terminalRootAppendSound_of_forward_run` discharged from verifier soundness, plus `#print axioms` verification.
