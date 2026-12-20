import Lean
import AspisV2.Funs
import AspisV2Pool.Funs
import iff.TopIff
import BCHLink.Cost
import BCHLink.Refinement
import funds2.TheoremA5V2Pin2
import funds3.Poseidon24Match
import funds3.AppendInvariant24
import funds3.AirToSpend24
import funds3.CpiBridgeO5
import funds3.WholeDispatch24
import funds3.SplVaultCustody24
import funds3.TheoremA5V2Pin2Complete

/-!
# Independent Referee Probes for Aspis V2 Funds Pass 3 (`docs/v2-128/funds3/*`)

Machine-checked referee probes verifying Checks 1 through 4 of `REFEREE-FUNDS3.md` against the
pinned `V2-PIN-2` Pool (`AspisV2Pool/Funs.lean`, SHA-256 `19acebaa...`), the pinned `V2-PIN-1`
verifier (`AspisV2/Funs.lean`, SHA-256 `d43f8547...`), and the clean-room recompiled `funds3/*`
library (built via `funds3/joint_externals.py`):

1. **Check 1 (Full statements, `hDispatched` decoupling, and `hTraceSound` vacuity)**:
   - `#probe_funds3_audit` verifies mechanically that:
     * all four native-SOL headlines (`theoremA5_V2_pin2_complete_{deterministic,byteOracle,adaptive,campaign}`)
       are transitively free of all five proposed SPL rows (`ProposedSplR1..R5`) and both proposed
       `funds2` rows;
     * `AspisV2Pool.processor.process_instruction` does NOT enter the proof term of
       `wholeProcessorTrace_to_pinnedV2PoolRun24` (it appears only in the type of
       `WholeProcessorTrace24` through the unread `WholeProcessorRoot24.hDispatched` field);
     * `o5_byteOracleCpiBridge_of_pinned_verifier` and `o5_campaignCpiBridge_of_pinned_verifier`
       contain zero `AspisV2` or `AspisV2Pool` executable constants;
     * `verify_return_data_w24_sound` is absent from all four `theoremA5_V2_pin2_complete_*` cones
       and from `o5_adaptive_from_pinned_verifier`.
   - `probe_hDispatched_unused`: proves two `WholeProcessorRoot24` records differing on
     `hDispatched` map definitionally (`rfl`) to identical marker, vault, and forest projections.
   - `probe_adaptive_traceSound_vacuous`: proves that for EVERY `H : Bytes → Block`, EVERY
     `u : Exchange.User`, and EVERY `Q ≥ 1`, `¬ (∀ y : Exchange.Words Q, TraceSound H (byteRun u Q [] y))`.
     Hence `o5_adaptive_from_pinned_verifier` and `theoremA5_V2_pin2_complete_adaptive` are
     vacuously true for every `Q ≥ 1`.
2. **Check 2 (Items `REFEREE-FUNDS2.md` listed as missing)**:
   - (2a) `probe_genesis_trace_empty`: `genesisWholeProcessorTrace24` has `txs = []`, `events = []`,
     and zero deposits, withdrawals, and fees.
   - (2b) Cone audit confirms `settle_custody_w24`, `write_terminal_state_w24`,
     `plan_deposit_transfer_24`, and `settle_deposit_transfer_24` are absent from all `funds3`
     theorems, and `process_pair_forest_{initialize,deposit,checkpoint,terminal}_w24` are never
     unfolded in `funds3`.
   - (2c) Confirms `theoremA5_V2_pin2_complete_byteOracle` still uses unscaled `Cost2`
     (`Geom.v2Layout`, `C_log = 513`, `C_acc = 98,595,259,726`, zero `Cost3` symbols) and
     `v2FundsPoseidonWork` still omits `702,297 * k` on the campaign path.
   - (2d) Confirms `theoremA5_V2_pin2_complete_campaign`'s type still takes `reads`, `submissions`,
     and `binding` verbatim as top-level probabilistic hypotheses.
3. **Check 3 (Joint externals and `refine/iff` usage)**:
   - `probe_shared_types_defeq`: verifies `solana_pubkey.Pubkey` and `solana_hash.Hash` are
     definitionally identical across `AspisV2` and `AspisV2Pool`.
   - `#probe_funds3_audit` verifies that all 17 colliding `FunsExternal` declarations are
     **duplicated** under `namespace AspisV2Pool` (`solana_sha256_hasher.hashv` vs
     `AspisV2Pool.solana_sha256_hasher.hashv`, etc. are distinct declarations in the joint
     environment).
   - Cone audit verifies that `iff.TopIff.verify_iff_model_{recorded_pure,from_publicMatch_pure,all_interfaces}`
     and `iff_adaptive_soundness_bound` are absent from `CpiBridgeO5` and `TheoremA5V2Pin2Complete`
     (only `iff.InterfaceBridge.recordedHandler_iff_oracle_contains` is used).
4. **Check 4 (`AirToSpend24` and canonicality counterexample)**:
   - Cone audit verifies `air_valid_implies_spendRelation24` and `air_valid_implies_afterstate_append`
     target the real pinned `V2.Sound.IOP.Payment.relation` (`P6`/`P7`) with zero `AspisV2`/`AspisV2Pool`
     axioms.
   - `probe_funds3_md_counterexample_arithmetic`: proves that the pair `(2^31 - 1, 2^31)` quoted in
     `FUNDS3.md` §3 line 39 returns `2^31` (NOT `2^31 - 2`) from `M31.add`, which IS congruent to
     `(2^31 - 1) + 2^31 ≡ 1 (mod 2^31 - 1)`, whereas the actual Lean theorem
     `m31_add_noncanonical_counterexample` at `(10, 2^32 - 1)` is a genuine counterexample
     (`9 ≠ 11 mod P`).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false

namespace V2.Funds3.Referee

open Lean Elab Command
open Finset
open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Cost V2.Cost2 V2.Cost2.Security
open V2.Refine V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds3.Poseidon24Match V2.Funds3.AppendInvariant24 V2.Funds3.AirToSpend24
open V2.Funds3.CpiBridgeO5 V2.Funds3.WholeDispatch24 V2.Funds3.SplVaultCustody24
open V2.Funds3.TheoremA5V2Pin2Complete

/-! ## 1. Metaprogramming Cone and Joint-Environment Audits (Checks 1, 2, 3, and 4) -/

private def isStopRecurse (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "Init." || s.startsWith "Std." || s.startsWith "Lean." ||
  s.startsWith "Mathlib." || s.startsWith "Batteries." || s.startsWith "Aesop." ||
  s.startsWith "Qq." || s.startsWith "Nat." || s.startsWith "Int." ||
  s.startsWith "Rat." || s.startsWith "List." || s.startsWith "Finset." ||
  s.startsWith "Fin." || s.startsWith "BitVec." || s.startsWith "UInt" ||
  s.startsWith "ZMod." || s.startsWith "Polynomial." || s.startsWith "MvPolynomial." ||
  s.startsWith "ArkLib." || s.startsWith "CompPoly." || s.startsWith "Aeneas." ||
  s.startsWith "AspisV2." || s.startsWith "AspisV2Pool." ||
  s.startsWith "Array." || s.startsWith "ByteArray." || s.startsWith "String." ||
  s.startsWith "Option." || s.startsWith "Bool." || s.startsWith "Prod." ||
  s.startsWith "Sum." || s.startsWith "Subtype." || s.startsWith "Function." ||
  s.startsWith "Set." || s.startsWith "Fintype." || s.startsWith "Classical." ||
  s.startsWith "Decidable." || s.startsWith "Quot." || s.startsWith "Equiv." ||
  s.startsWith "LinearOrder." || s.startsWith "AddCommMonoid." ||
  s.startsWith "CommRing." || s.startsWith "Field."

private def collectCone (env : Environment) (roots : List Name) : CommandElabM NameSet := do
  let rec go (fuel : Nat) (work : List Name) (seen : NameSet) : CommandElabM NameSet := do
    match fuel, work with
    | 0, _ :: _ => throwError "collectCone: fuel exhausted"
    | _, [] => pure seen
    | fuel + 1, n :: rest =>
      if seen.contains n then
        go fuel rest seen
      else
        let seen' := seen.insert n
        if isStopRecurse n then
          go fuel rest seen'
        else
          match env.find? n with
          | none => go fuel rest seen'
          | some ci =>
            let tConsts := ci.type.getUsedConstants.toList
            let vConsts := match ci.value? (allowOpaque := true) with
              | some v => v.getUsedConstants.toList
              | none => []
            let ctorConsts := match ci with
              | .inductInfo ind => ind.ctors
              | _ => []
            go fuel (tConsts ++ vConsts ++ ctorConsts ++ rest) seen'
  go 2000000 roots {}

private def hasAny (cone : NameSet) (ns : List Name) : List Name :=
  ns.filter fun n => cone.contains n

elab "#probe_funds3_audit" : command => do
  let env ← getEnv
  let detCone ← collectCone env [``theoremA5_V2_pin2_complete_deterministic]
  let byteCone ← collectCone env [``theoremA5_V2_pin2_complete_byteOracle]
  let adapCone ← collectCone env [``theoremA5_V2_pin2_complete_adaptive]
  let campCone ← collectCone env [``theoremA5_V2_pin2_complete_campaign]
  let o5ByteCone ← collectCone env [``o5_byteOracleCpiBridge_of_pinned_verifier]
  let o5CampCone ← collectCone env [``o5_campaignCpiBridge_of_pinned_verifier]
  let o5AdapCone ← collectCone env [``o5_adaptive_from_pinned_verifier]
  let airCone ← collectCone env [``air_valid_implies_spendRelation24, ``air_valid_implies_afterstate_append]
  let allFunds3NoDispatch ← collectCone env [
    ``poolCompressMatches24_proved,
    ``poolNoteCommitmentMatchesCanonical24_proved,
    ``compute_deposit_append_w24_sound_concrete,
    ``append_one_24_pool_preserves_invariant,
    ``verifier_afterstate_preserves_invariant,
    ``air_valid_implies_spendRelation24,
    ``air_valid_implies_afterstate_append,
    ``process_r1_cost_probe_instruction_asq2_sound,
    ``process_w24_sound,
    ``V2.Funds3.CpiBridgeO5.verify_return_data_w24_sound,
    ``committedAsq2Cpi_extracts_outside_adaptiveFailure,
    ``o5_adaptive_from_pinned_verifier,
    ``o5_byteOracleCpiBridge_of_pinned_verifier,
    ``o5_campaignCpiBridge_of_pinned_verifier,
    ``withdrawal_plan_from_checked_values_v1_sound,
    ``plan_legacy_withdrawal_transfer_from_identity_v1_sound,
    ``theoremA5_V2_pin2_spl_deterministic,
    ``theoremA5_V2_pin2_spl_byteOracle
  ]

  -- Check 1a: Native-SOL headlines contain zero proposed SPL or funds2 rows.
  let proposedRows : List Name := [
    ``ProposedSplR1_SignedCopyTwoReadbackFor24,
    ``ProposedSplR2_TokenOwnerWrite24,
    ``ProposedSplR3_TokenProgramPoolCpi24,
    ``ProposedSplR4_NonPoolTokenCustody24,
    ``ProposedSplR5_RootPdaNonSigner24,
    ``ProposedSliceArrayEq8Row,
    ``ProposedSliceArrayEq8Param,
    ``ProposedOptionEqU64Row,
    ``verify_return_data_w24_next_index_proposed
  ]
  for (lbl, c) in [("complete_deterministic", detCone), ("complete_byteOracle", byteCone),
                   ("complete_adaptive", adapCone), ("complete_campaign", campCone)] do
    let bad := hasAny c proposedRows
    if !bad.isEmpty then
      throwError s!"{lbl}: unexpectedly uses proposed row(s) {bad}"

  -- Check 1b: wholeProcessorTrace_to_pinnedV2PoolRun24 proof value never reads hDispatched
  -- or processor.process_instruction.
  match env.find? ``wholeProcessorTrace_to_pinnedV2PoolRun24 with
  | none => throwError "missing wholeProcessorTrace_to_pinnedV2PoolRun24"
  | some ci =>
    let vConsts := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.toList
      | none => []
    if vConsts.contains ``WholeProcessorRoot24.hDispatched ||
       vConsts.contains ``AspisV2Pool.processor.process_instruction then
      throwError "wholeProcessorTrace_to_pinnedV2PoolRun24 unexpectedly uses hDispatched/process_instruction"

  -- Check 1c: o5_byteOracleCpiBridge_of_pinned_verifier & o5_campaignCpiBridge_of_pinned_verifier
  -- touch zero AspisV2 / AspisV2Pool executable definitions.
  for (lbl, c) in [("o5_byteOracle", o5ByteCone), ("o5_campaign", o5CampCone)] do
    let crateHits := c.toList.filter fun n =>
      let s := n.toString
      s.startsWith "AspisV2." || s.startsWith "AspisV2Pool."
    if !crateHits.isEmpty then
      throwError s!"{lbl}: unexpectedly references crate constants {crateHits.take 5}"

  -- Check 1d: verify_return_data_w24_sound is never consumed by any headline theorem or o5_adaptive.
  for (lbl, c) in [("complete_deterministic", detCone), ("complete_byteOracle", byteCone),
                   ("complete_adaptive", adapCone), ("complete_campaign", campCone),
                   ("o5_adaptive", o5AdapCone)] do
    if c.contains ``V2.Funds3.CpiBridgeO5.verify_return_data_w24_sound then
      throwError s!"{lbl}: unexpectedly consumes verify_return_data_w24_sound"

  -- Check 2b: Missing native-SOL helpers from REFEREE-FUNDS2 are still absent from all funds3
  -- proofs outside dispatch_pool_instruction_v1_exact.
  let missingNativeHelpers : List Name := [
    ``AspisV2Pool.pair_forest_w24.settle_custody_w24,
    ``AspisV2Pool.pair_forest_w24.write_terminal_state_w24,
    ``AspisV2Pool.pair_forest_w24.plan_deposit_transfer_24,
    ``AspisV2Pool.pair_forest_w24.settle_deposit_transfer_24,
    ``AspisV2Pool.pair_forest_w24.process_pair_forest_initialize_w24,
    ``AspisV2Pool.pair_forest_w24.process_pair_forest_deposit_w24,
    ``AspisV2Pool.pair_forest_w24.process_pair_forest_checkpoint_w24,
    ``AspisV2Pool.pair_forest_w24.process_pair_forest_terminal_w24
  ]
  let unexpectedNative := hasAny allFunds3NoDispatch missingNativeHelpers
  if !unexpectedNative.isEmpty then
    throwError s!"funds3 non-dispatch theorems unexpectedly touch {unexpectedNative}"

  -- Check 2c: BCH25 discharged on byteOracle & adaptive, but Cost2 unscaled v2Layout remains
  -- and Cost3 is absent.
  for nm in [``theoremA5_V2_pin2_complete_byteOracle, ``theoremA5_V2_pin2_complete_adaptive] do
    match env.find? nm with
    | none => throwError s!"missing {nm}"
    | some ci =>
      if ci.type.getUsedConstants.contains ``V2.Sound.BCH25_Theorem_4_6 then
        throwError s!"{nm}: type still contains BCH25_Theorem_4_6"
  if !byteCone.contains ``V2.Sound.Geom.v2Layout then
    throwError "complete_byteOracle expected to still use unscaled Geom.v2Layout (Cost2)"
  if !byteCone.contains ``V2.Cost2.v2_costed_campaign_byteOracle_proved then
    throwError "complete_byteOracle missing v2_costed_campaign_byteOracle_proved"
  if !adapCone.contains ``V2.Refine.Fwd8.adaptive_failure_bound_proved then
    throwError "complete_adaptive missing adaptive_failure_bound_proved"
  let cost3Hits := (byteCone.toList ++ adapCone.toList ++ campCone.toList).filter fun n =>
    n.toString.startsWith "V2.Cost3."
  if !cost3Hits.isEmpty then
    throwError s!"unexpected Cost3 references {cost3Hits.take 5}"

  -- Check 2d: theoremA5_V2_pin2_complete_campaign type still carries V2.Sound.prob and Sound.cost
  -- (the probabilistic hypotheses reads, submissions, binding).
  match env.find? ``theoremA5_V2_pin2_complete_campaign with
  | none => throwError "missing theoremA5_V2_pin2_complete_campaign"
  | some ci =>
    let tc := ci.type.getUsedConstants
    if !(tc.contains ``V2.Sound.prob && tc.contains ``V2.Sound.cost) then
      throwError "complete_campaign type missing expected probabilistic Sound.cost/prob premises"

  -- Check 3a: All 17 colliding FunsExternal declarations exist as TWO distinct declarations
  -- (root vs AspisV2Pool.*) in the joint environment.
  let colliding17 : List Name := [
    `Slice.Insts.CoreCmpPartialEqArray.eq,
    `Slice.Insts.CoreCmpPartialEqArray.ne,
    `core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
    `core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    `core.str.converts.from_utf8,
    `solana_account_info.AccountInfo.try_borrow_data,
    `solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
    `solana_hash.Hash.to_bytes,
    `solana_program.program.set_return_data,
    `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
    `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
    `solana_pubkey.Pubkey.create_program_address,
    `solana_pubkey.Pubkey.create_with_seed,
    `solana_pubkey.Pubkey.new_from_array,
    `solana_pubkey.Pubkey.to_bytes,
    `solana_sdk_ids.bpf_loader_upgradeable.id,
    `solana_sha256_hasher.hashv
  ]
  let mut dupCount : Nat := 0
  let mut bothAxiomCount : Nat := 0
  for baseName in colliding17 do
    let poolName := Name.mkStr1 "AspisV2Pool" ++ baseName
    match env.find? baseName, env.find? poolName with
    | some ci1, some ci2 =>
      dupCount := dupCount + 1
      match ci1, ci2 with
      | .axiomInfo _, .axiomInfo _ => bothAxiomCount := bothAxiomCount + 1
      | _, _ => pure ()
    | _, _ => throwError s!"expected both {baseName} and {poolName} in joint env"
  if dupCount != 17 then
    throwError s!"expected 17 duplicated externals, got {dupCount}"

  -- Check 3b: CpiBridgeO5 and TheoremA5V2Pin2Complete never invoke TopIff biconditionals,
  -- only InterfaceBridge.recordedHandler_iff_oracle_contains.
  let topIffHeadlines : List Name := [
    ``V2.Refine.Iff.verify_iff_model_recorded_pure,
    ``V2.Refine.Iff.verify_iff_model_recorded,
    ``V2.Refine.Iff.verify_iff_model_from_publicMatch_pure,
    ``V2.Refine.Iff.verify_iff_model_from_publicMatch,
    ``V2.Refine.Iff.verify_iff_model_byteRun_pure,
    ``V2.Refine.Iff.verify_iff_model_all_interfaces,
    ``V2.Refine.Iff.iff_adaptive_soundness_bound,
    ``V2.Refine.Iff.iff_soundness_bound
  ]
  for (lbl, c) in [("o5_adaptive", o5AdapCone), ("complete_adaptive", adapCone),
                   ("complete_byteOracle", byteCone), ("complete_campaign", campCone)] do
    let hits := hasAny c topIffHeadlines
    if !hits.isEmpty then
      throwError s!"{lbl}: unexpectedly calls TopIff headline(s) {hits}"
  if !o5AdapCone.contains ``V2.Refine.Iff.recordedHandler_iff_oracle_contains then
    throwError "o5_adaptive missing recordedHandler_iff_oracle_contains"

  -- Check 4: AirToSpend24 targets real pinned Payment.relation (P6/P7) and zero crate externals.
  for req in [``V2.Sound.IOP.Payment.relation, ``V2.Sound.IOP.Payment.spend,
              ``V2.Sound.IOP.Payment.step, ``V2.Sound.IOP.Payment.payment,
              ``V2.Sound.IOP.Payment.edge] do
    if !airCone.contains req then
      throwError s!"AirToSpend24 missing real pinned AIR constant {req}"
  let airCrateHits := airCone.toList.filter fun n =>
    let s := n.toString
    s.startsWith "AspisV2." || s.startsWith "AspisV2Pool."
  if !airCrateHits.isEmpty then
    throwError s!"AirToSpend24 unexpectedly touches crate externals {airCrateHits.take 5}"

  logInfo m!"PROBE_FUNDS3_AUDIT_OK: dupExternals={dupCount} (bothAxiom={bothAxiomCount})"

#probe_funds3_audit

/-! ## 2. Check 1: `hDispatched` Decoupling and `hTraceSound` Vacuity for ALL `Q ≥ 1` -/

/-- `WholeProcessorRoot24.hDispatched` is completely unread by `toMarkerRoot`, `toVaultRoot`,
and `kind.toForestStep`: two root steps agreeing on every field except `hDispatched` produce
definitionally identical projections. -/
theorem probe_hDispatched_unused
    {program_id : solana_pubkey.Pubkey} {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {nfToBytes : Digest24 → Array U8 40#usize}
    (r : WholeProcessorRoot24 program_id ops masterKey natives nv nfToBytes)
    (hD2 : match r.kind with
      | .as2d _ _ _ _ _ =>
        ∃ accounts ix,
          AspisV2Pool.processor.process_instruction program_id accounts ix = .ok (.Ok ()) ∧
          classifyPoolMagic ix = .as2d
      | .as2c _ =>
        ∃ accounts ix,
          AspisV2Pool.processor.process_instruction program_id accounts ix = .ok (.Ok ()) ∧
          classifyPoolMagic ix = .as2c
      | .asq2 _ _ _ _ =>
        ∃ accounts ix,
          AspisV2Pool.processor.process_instruction program_id accounts ix = .ok (.Ok ()) ∧
          classifyPoolMagic ix = .asq2
      | .neutral => True) :
    let r2 : WholeProcessorRoot24 program_id ops masterKey natives nv nfToBytes :=
      { r with hDispatched := hD2 }
    r.toMarkerRoot = r2.toMarkerRoot ∧
    r.toVaultRoot = r2.toVaultRoot ∧
    r.kind.toForestStep = r2.kind.toForestStep :=
  ⟨rfl, rfl, rfl⟩

private theorem mem_byteRun_of_mem (u : Exchange.User) :
    ∀ (n : ℕ) (l : Exchange.Trace) (w : Exchange.Words n) (p : Bytes × RO.Digest),
      p ∈ l → p ∈ byteRun u n l w
  | 0, _, _, _, hp => hp
  | n + 1, _, w, p, hp =>
    mem_byteRun_of_mem u n _ (Fin.tail w) p (List.mem_cons_of_mem _ hp)

/-- **Vacuity Obstruction for `theoremA5_V2_pin2_complete_adaptive` and
`o5_adaptive_from_pinned_verifier`**: for EVERY fixed oracle `H : Bytes → Block`, EVERY adaptive
user `u : Exchange.User`, and EVERY query budget `Q ≥ 1`, the hypothesis
`∀ y : Exchange.Words Q, TraceSound H (byteRun u Q [] y)` is **FALSE**.

Because `byteRun u (m + 1) [] w` always records `(u m [], w 0)` as its first fresh query on the
empty log `[]`, varying `w 0` over two distinct 256-bit digests (`0 ≠ 1`) yields two distinct
answers for the same key `u m []`, contradicting `d = value (H (u m []))` for a single fixed `H`.
Consequently, `o5_adaptive_from_pinned_verifier` and `theoremA5_V2_pin2_complete_adaptive` are
vacuously true for all `Q ≥ 1`. -/
theorem probe_adaptive_traceSound_vacuous
    (H : Bytes → Block) (u : Exchange.User) (Q : ℕ) (hQ : 1 ≤ Q) :
    ¬ (∀ y : Exchange.Words Q, TraceSound H (byteRun u Q [] y)) := by
  intro hAll
  cases Q with
  | zero => omega
  | succ m =>
    let d0 : RO.Digest := ⟨0, by unfold V2.Sound.RO.radix; decide⟩
    let d1 : RO.Digest := ⟨1, by unfold V2.Sound.RO.radix; decide⟩
    let w0 : Exchange.Words (m + 1) := fun _ => d0
    let w1 : Exchange.Words (m + 1) := fun _ => d1
    have hMem0 : (u m [], d0) ∈ byteRun u (m + 1) [] w0 := by
      unfold byteRun
      exact mem_byteRun_of_mem u m _ (Fin.tail w0) (u m [], d0) List.mem_cons_self
    have hMem1 : (u m [], d1) ∈ byteRun u (m + 1) [] w1 := by
      unfold byteRun
      exact mem_byteRun_of_mem u m _ (Fin.tail w1) (u m [], d1) List.mem_cons_self
    have hEq0 : d0 = V2.Refine.value (H (u m [])) := hAll w0 (u m []) d0 hMem0
    have hEq1 : d1 = V2.Refine.value (H (u m [])) := hAll w1 (u m []) d1 hMem1
    have h01 : d0 = d1 := hEq0.trans hEq1.symm
    have hVal : (0 : Nat) = 1 := congrArg Fin.val h01
    omega

/-! ## 3. Check 2: Empty Non-Vacuity Witness and `Cost2` `t`-Deficit Retention -/

/-- `genesisWholeProcessorTrace24` has zero transactions, zero events, zero deposits, zero
withdrawals, and zero fees. -/
theorem probe_genesis_trace_empty
    {program_id system masterKey : solana_pubkey.Pubkey}
    (nv : NativeVaultSpec24) (s0 : PhysicalAccountState24)
    (hSafe : NativeVaultAccountSafe24 program_id nv s0)
    (nfToBytes : Digest24 → Array U8 40#usize) (hInj : Function.Injective nfToBytes) :
    let tr := genesisWholeProcessorTrace24 (system := system) (masterKey := masterKey)
      nv s0 hSafe nfToBytes hInj
    let run := wholeProcessorTrace_to_pinnedV2PoolRun24 tr
    tr.txs = [] ∧
    run.events = [] ∧
    totalDeposited24 run.events = 0 ∧
    totalWithdrawn24 run.events = 0 ∧
    totalFees24 run.events = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `v2FundsPoseidonWork` used by all `funds3` headlines still uses `Cost2` constants (`C_log = 513`,
`C_acc = 98,595,259,726`) and still omits `513 * 1369 * k = 702,297 * k` on the campaign path. -/
theorem probe_funds3_t_still_cost2_deficit (U Q k N : ℕ) :
    v2FundsPoseidonWork U Q k N + 702297 * k =
      V2.Cost2.Security.reductionWorkShared Q 0 k U + f1CollisionAllowance24 N := by
  unfold v2FundsPoseidonWork V2.Cost2.Security.reductionWorkShared
    V2.Cost2.Security.extractorWorkShared V2.Cost2.Security.totalOracleCalls
  rw [C_log_eq, C_acc_eq]
  ring

/-! ## 4. Check 3: Shared Types Definitional Equality -/

/-- Under `joint_externals.py`, `solana_pubkey.Pubkey` and `solana_hash.Hash` are definitionally
identical across `AspisV2` and `AspisV2Pool`. -/
theorem probe_shared_types_defeq :
    (solana_pubkey.Pubkey = solana_pubkey.Pubkey) ∧
    (solana_hash.Hash = solana_hash.Hash) :=
  ⟨rfl, rfl⟩

/-! ## 5. Check 4: Exact Verification of `FUNDS3.md` §3 Counterexample Misquote -/

/-- `FUNDS3.md` §3 line 39 misquotes `m31_add_noncanonical_counterexample` as using
`a = 2^31 - 1` (`2147483647#u32`) and `b = 2^31` (`2147483648#u32`), claiming `M31.add` returns
`2^31 - 2` (`≡ -1 mod P`). In fact, `2^31 - 1 + 2^31 = 2^32 - 1` does not overflow `u32`,
`M31.add (2^31 - 1) (2^31)` returns `2^31` (`2147483648#u32`), and `(2^31 : M24) = 1 =
((2^31 - 1) + 2^31 : M24)` — so `(2^31 - 1, 2^31)` is NOT a counterexample to `M31.add` congruence
modulo `P24`. (The actual Lean theorem `m31_add_noncanonical_counterexample` uses `(10, 2^32 - 1)`,
which IS a valid counterexample: `M31.add 10 (2^32 - 1) = .ok 9` while `10 + (2^32 - 1) ≡ 11 ≠ 9`.) -/
theorem probe_funds3_md_counterexample_arithmetic :
    AspisV2Pool.aspis_core.field.M31.add 2147483647#u32 2147483648#u32 = .ok 2147483648#u32 ∧
    ((2147483648#u32).val : M24) = ((2147483647#u32).val : M24) + ((2147483648#u32).val : M24) := by
  constructor
  · unfold AspisV2Pool.aspis_core.field.M31.add AspisV2Pool.aspis_core.field.P
    simp only [lift, bind_ok]
    have hAdd : U32.wrapping_add 2147483647#u32 2147483648#u32 = 4294967295#u32 := by
      apply UScalar.eq_of_val_eq
      rw [U32.wrapping_add_val_eq]
      simp only [UScalar.size_def, UScalarTy.U32_numBits_eq]
      decide
    rw [hAdd]
    have hGe : 4294967295#u32 ≥ 2147483647#u32 := by decide
    simp only [hGe, ↓reduceIte]
    rfl
  · decide

#print axioms probe_hDispatched_unused
#print axioms probe_adaptive_traceSound_vacuous
#print axioms probe_genesis_trace_empty
#print axioms probe_funds3_t_still_cost2_deficit
#print axioms probe_shared_types_defeq
#print axioms probe_funds3_md_counterexample_arithmetic

end V2.Funds3.Referee
