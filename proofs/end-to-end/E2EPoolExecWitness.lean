import E2ETheoremA5
import E2ETheoremB5NonVacuityA4
import E2EHKDFKeyIndependence
import E2ELeafProvenanceInvariant

/-!
# E2EPoolExecWitness — Pool-Executing Runner, `PoolTreeStateInv` Initial State, and Real HKDF Wallet Law

Addresses the witness obstructions proved in `docs/end-to-end/AUDIT-B5.md` and
`proofs/end-to-end/audit/AuditB5Indep.lean`:

1. **Initial state `s0_v6` satisfying `PoolTreeStateInv`** (defeating `s0_v5_no_poolTreeStateInv`):
   - `master`: Pool-owned, `384` bytes, nonzero;
   - `laneKeys 0..7`: **8 distinct** Pool-owned `768`-byte accounts encoding canonical `ASL8`
     empty depth-20 incremental Merkle trees via `laneBytes3` (`emptyTree12`), proved to decode
     via `lane_decode3` with `IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree emptyTree12) []`;
   - `rootPage`: Pool-owned, `8,256` bytes;
   - `priorMarker`: Pool-owned, `208` bytes, nonzero (`OccupiedMarker`);
   - `vault`: Pool-owned, `0` bytes (`NativeVaultShape pool`, `5_890_880 ≥ 890_880` lamports);
   - `payer`, `dest`: System-owned, `0` bytes (`10_000_000` and `1_000_000` lamports).
   Proves `s0_v6_poolTreeStateInv` unconditionally (and preservation across `debitFee`).

2. **Pool-executing runner `poolExecRunner`** (defeating `no_committed_deposit_on_threeRoundRunner`
   and `no_committed_withdrawal_on_threeRoundRunner`):
   - Executes `processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data []` and updates
     every physical account (owner, lamports, and `copied_data`) via
     `fold32 u s v w lp (debitFee st payer 5000) log`.
   - Proves `RuntimeFaithfulPool33S (sp := solanaSpec)` by construction for every committed Pool root.
   - Proves `AgaveExecutesPoolEntrypointRow` by construction for every committed non-terminal Pool root.
   - Proves committed `AS8D` deposit updates account data via `fold32` and discharges `hNoLoadDep`
     from magic bytes (`load_terminal_inputs_magic`); proves committed `ASQ8` withdrawal commits,
     emits its nullifier into `committedNullifiersForMaster`, and satisfies `OccupiedMarker` (208 B);
     proves concrete `[0, 0, 0, 0]` rejected call unconditionally fails and discharges `hNoLoadRej`.
   - Proves `hNatInit` at post-deposit state `initialState H` directly from `s0_v6_vault_init` via
     `invocation_seq_solvency` + `debit_forces_terminal`.

3. **Real HKDF-SHA256 wallet key law `realWalletPhi6`** (defeating `Phi_real = Phi_ideal`):
   - Implements FIPS 180-4 SHA-256, RFC 5869 HMAC-SHA256 / HKDF-SHA256, and counter-mode SHA-256
     `deriveLegacyIdentityKeyV1` matching `crates/aspis-pq-notes/src/kdf.rs:208-218, 316-350`
     using the exact domain-separation labels in `E2EHKDFKeyIndependence.lean`.
   - Proves `realWalletPhi6_ne_ideal : realWalletPhi6 ≠ idealKeyProduct (point ()) 2` symbolically
     via `uniformKey_mass` and `card_key_q` (zero kernel reduction of SHA-256).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.PoolExecWitness

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisX2.PortS
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.NativeSol
open AspisRefine.BorrowFix11 (CanonicalWords11)
open AspisRefine.BorrowFix12 (Tree12 Lane12 Digest12)
open AspisRefine.BorrowFix43 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisSequenceInvariants.PoolSeq4 AspisSequenceInvariants.PoolSeq4.PortS
open AspisSequenceInvariants.PoolPreserve58 AspisSequenceInvariants.PoolSeq58V3
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.LeafProvenance
open AspisE2E.ForestBase AspisE2E.MerkleForest AspisE2E.UtxoConservation
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G3
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.TheoremA AspisE2E.TheoremB5.NonVacuityA4
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2WitnessIdeal (card_key_q)
open AspisE2E.F2NonVacuity (uniformKey uniformKey_mass)
open AspisE2E.HKDFKeyIndep (solflareSeedHkdfSaltV1 accountSeedInfo legacyIdentityKeyLabelV1
  idealKeyProduct uniformKeys pushLaw mass_pushLaw expectation_pushLaw)
open HonestCall (Law)
open ManySpend.FiniteLaw (point)

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. `PoolTreeStateInv`-Satisfying Release-Sized Initial State (`s0_v6`) -/

private theorem vec_deref_val6 (v : alloc.vec.Vec U8) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

private theorem vecOfArray5_deref_eq (n : Usize) (a : Std.Array U8 n) :
    (vecOfArray5 a).deref = Array.to_slice a := by
  apply Slice.ext
  rw [vec_deref_val6]
  simp [vecOfArray5, Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]

/-- Concrete empty depth-20 incremental Merkle tree built from `EmptyTable` (matching
`pair_forest.genesis_lane_state`). -/
def emptyTree12 : Tree12 where
  next_leaf_index := 0#u64
  root := emptyAt3 EmptyTable 20
  frontier := Array.make 20#usize (List.ofFn (fun i : Fin 20 => emptyAt3 EmptyTable i.val))

theorem emptyTree12_valid :
    IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree emptyTree12) [] := by
  obtain ⟨empty, hEmptyOk, _, hEmptyAt⟩ := emptyNode_pool_eq_emptyAt3
  have hSame : empty = EmptyTable := Result.ok_injective (hEmptyOk.symm.trans pair_table_image3)
  subst hSame
  have hEq : toIncrTree emptyTree12 = emptyIncrTree poolCompress poolEmptyLeaf 20 := by
    unfold toIncrTree emptyTree12 emptyIncrTree
    congr 1
    · exact (hEmptyAt 20 (le_refl 20)).symm
    · funext j
      unfold AspisRefine.Payment.Codecs.frontierAt
      simp only [Array.make_val, List.getElem_ofFn]
      exact (hEmptyAt j.val (by omega)).symm
  rw [hEq]
  exact incrTreeValid_empty poolCompress poolEmptyLeaf 20

private theorem spec_result6 {α : Type} {m : Result α} {p : α → Prop} (h : Aeneas.Std.WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

theorem emptyTree12_validate :
    aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
      emptyTree12 EmptyTable = .ok (.Ok ()) := by
  have hValid := emptyTree12_valid
  have hShape := frontierShape12_of_incrTreeValid emptyTree12 [] hValid
  obtain ⟨cap, hCapOk, hCapVal⟩ := spec_result6 capacity3
  unfold aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
  rw [hCapOk, bind_ok]
  have hNotGt : ¬ emptyTree12.next_leaf_index > cap := by
    change ¬ (0 : Nat) > cap.val
    omega
  rw [ite_eq_right hNotGt]
  rw [AspisRefine.PoolHash3.validate_shape3 emptyTree12.next_leaf_index emptyTree12.frontier EmptyTable hShape]
  have hIdx0 : emptyTree12.next_leaf_index = 0#u64 := rfl
  simp only [bind_ok, ↓reduceIte, hIdx0]
  unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  rw [AspisRefine.PoolHash3.empty_read_level3 EmptyTable 20#usize (by scalar_tac), bind_ok]
  simp only [UScalar.ofNatCore_val_eq, emptyTree12]
  rw [AspisRefine.PoolHash3.field_array_ne_self3]
  simp

/-- Canonical empty `Lane12` for `(masterBytes, laneId, bump)`. -/
def emptyLane12 (masterBytes : Array U8 32#usize) (laneId bump : U8) : Lane12 where
  bump := bump
  master := masterBytes
  lane_id := laneId
  tree := emptyTree12

theorem emptyLane12_decode
    (masterBytes : Array U8 32#usize) (laneId bump : U8)
    (hMasterNz : masterBytes.val ≠ List.replicate 32 (0#u8))
    (hLidLt : laneId.val < 8) :
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
      (Array.to_slice (laneBytes3 masterBytes laneId bump emptyTree12)) EmptyTable =
      .ok (.Ok (emptyLane12 masterBytes laneId bump)) := by
  obtain ⟨hRC, hFC⟩ := canonical_of_incrTreeValid emptyTree12 [] emptyTree12_valid (fun _ hm => nomatch hm)
  exact lane_decode3 masterBytes laneId bump emptyTree12 EmptyTable
    hMasterNz hLidLt (by decide) hRC hFC emptyTree12_validate

/-- Concrete canonical leaf (`poolEmptyLeaf`). -/
theorem emptyLeaf_canonical : CanonicalWords11 poolEmptyLeaf :=
  AspisE2E.LeafTreeCore.canonical_poolEmptyLeaf

/-- Concrete 1-leaf tree produced by appending `poolEmptyLeaf` to `emptyTree12` via
`append_coherent3`, used to prove that `poolExecRunner` genuinely advances `PoolTreeStateInv`
from `[]` to `[poolEmptyLeaf]`. -/
theorem exists_one_leaf_lane
    (masterBytes : Array U8 32#usize) (laneId bump : U8)
    (hMasterNz : masterBytes.val ≠ List.replicate 32 (0#u8))
    (hLidLt : laneId.val < 8) :
    ∃ nextTree : Tree12,
      IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree nextTree) [poolEmptyLeaf] ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_lane_state_v1
        (Array.to_slice (laneBytes3 masterBytes laneId bump nextTree)) EmptyTable =
        .ok (.Ok { bump := bump, master := masterBytes, lane_id := laneId, tree := nextTree }) := by
  obtain ⟨hOldRC, hOldFC⟩ := canonical_of_incrTreeValid emptyTree12 [] emptyTree12_valid (fun _ hm => nomatch hm)
  have hOldShape := frontierShape12_of_incrTreeValid emptyTree12 [] emptyTree12_valid
  obtain ⟨empty', hEmpty'Ok, hEmpty'C, hEmpty'Chain⟩ := fixed_pair_empty_chain3
  have hS2 : empty' = EmptyTable := Result.ok_injective (hEmpty'Ok.symm.trans pair_table_image3)
  subst hS2
  have hCap : emptyTree12.next_leaf_index.val < 1048576 := by
    change 0 < 1048576; decide
  obtain ⟨nextTree, append, hApp, _, _, _, _, _, _, _, hValTree⟩ :=
    append_coherent3 emptyTree12.next_leaf_index emptyTree12.root poolEmptyLeaf emptyTree12.frontier
      EmptyTable hCap emptyLeaf_canonical hOldFC hEmpty'C hOldShape hEmpty'Chain
  have hNextValid : IncrTreeValid poolCompress poolEmptyLeaf (toIncrTree nextTree) ([] ++ [poolEmptyLeaf]) := by
    have hEq := append_one_to_validated_eq_depositAppendTree emptyTree12 nextTree poolEmptyLeaf append
      hCap hApp
    have hD := incrTreeValid_depositAppendTree poolCompress poolEmptyLeaf (toIncrTree emptyTree12) []
      poolEmptyLeaf emptyTree12_valid (by change 0 < 2 ^ 20; decide)
    simpa [hEq] using hD
  simp only [List.nil_append] at hNextValid
  obtain ⟨hRC, hFC⟩ := canonical_of_incrTreeValid nextTree [poolEmptyLeaf] hNextValid
    (fun x hx => by simp at hx; subst hx; exact emptyLeaf_canonical)
  have hIdxLe : nextTree.next_leaf_index.val ≤ 1048576 := by
    have h1 := hNextValid.1
    simp [toIncrTree] at h1
    omega
  exact ⟨nextTree, hNextValid,
    lane_decode3 masterBytes laneId bump nextTree EmptyTable hMasterNz hLidLt hIdxLe hRC hFC hValTree⟩

/-- Full 14-account release key bundle for a Pool witness satisfying `PoolTreeStateInv`:
`master` (384 B), **8 distinct** `laneKeys 0..7` (768 B each), `rootPage` (8,256 B),
`priorMarker` (208 B), `vault` (0 B, Pool-owned), `payer` (0 B, System-owned), `dest` (0 B, System-owned). -/
structure PoolWitnessKeys6 where
  pool : solana_pubkey.Pubkey
  token : solana_pubkey.Pubkey
  system : solana_pubkey.Pubkey
  master : solana_pubkey.Pubkey
  laneKeys : Fin 8 → solana_pubkey.Pubkey
  rootPage : solana_pubkey.Pubkey
  priorMarker : solana_pubkey.Pubkey
  payer : solana_pubkey.Pubkey
  vault : solana_pubkey.Pubkey
  dest : solana_pubkey.Pubkey
  hLanesInj : Function.Injective laneKeys
  hLaneNeMaster : ∀ i, laneKeys i ≠ master
  hLaneNePage : ∀ i, laneKeys i ≠ rootPage
  hLaneNeMarker : ∀ i, laneKeys i ≠ priorMarker
  hLaneNePayer : ∀ i, laneKeys i ≠ payer
  hLaneNeVault : ∀ i, laneKeys i ≠ vault
  hLaneNeDest : ∀ i, laneKeys i ≠ dest
  hMP : master ≠ payer
  hMV : master ≠ vault
  hMR : master ≠ rootPage
  hMMk : master ≠ priorMarker
  hMD : master ≠ dest
  hRP : rootPage ≠ payer
  hRV : rootPage ≠ vault
  hRMk : rootPage ≠ priorMarker
  hRD : rootPage ≠ dest
  hMkP : priorMarker ≠ payer
  hMkV : priorMarker ≠ vault
  hMkD : priorMarker ≠ dest
  hPV : payer ≠ vault
  hPD : payer ≠ dest
  hVD : vault ≠ dest

private def mkPrefixedArray (n : Usize) (pref : List U8) (h : pref.length ≤ n.val) :
    Array U8 n :=
  Array.make n (pref ++ List.replicate (n.val - pref.length) 0#u8) (by
    simp only [List.length_append, List.length_replicate]
    omega)

/-- Concrete 32-byte nonzero `masterBytes` (`[65, 83, 56, 77, 0, ...]`). -/
def concreteMasterBytes : Array U8 32#usize :=
  mkPrefixedArray 32#usize [65#u8, 83#u8, 56#u8, 77#u8] (by decide)

theorem concreteMasterBytes_nz : concreteMasterBytes.val ≠ List.replicate 32 (0#u8) := by
  intro h
  have h0 := congrArg (fun l => l[0]?) h
  simp [concreteMasterBytes, mkPrefixedArray] at h0

/-- Concrete 384-byte nonzero master account image (`"AS8M"` prefix). -/
def concreteMaster384 : Array U8 384#usize :=
  mkPrefixedArray 384#usize [65#u8, 83#u8, 56#u8, 77#u8] (by decide)

theorem concreteMaster384_nz : HasNonzeroByte concreteMaster384.val :=
  ⟨65#u8, by
    unfold concreteMaster384 mkPrefixedArray
    simp only [Array.make_val, List.mem_append, List.mem_cons, true_or], by decide⟩

/-- Concrete 208-byte nonzero nullifier marker account image (`"ASNM"` prefix). -/
def concreteMarker208 : Array U8 208#usize :=
  mkPrefixedArray 208#usize [65#u8, 83#u8, 78#u8, 77#u8] (by decide)

theorem concreteMarker208_nz : HasNonzeroByte concreteMarker208.val :=
  ⟨65#u8, by
    unfold concreteMarker208 mkPrefixedArray
    simp only [Array.make_val, List.mem_append, List.mem_cons, true_or], by decide⟩

/-- Concrete 8,256-byte root-history page account image (`"ASPR"` prefix). -/
def concretePage8256 : Array U8 8256#usize :=
  mkPrefixedArray 8256#usize [65#u8, 83#u8, 80#u8, 82#u8] (by decide)

/-- Release-shaped initial `PhysicalAccountState` with all 8 distinct `768`-byte Pool lanes
encoding empty incremental Merkle trees via `laneBytes3`, a nonzero `384`-byte `master`,
an `8,256`-byte `rootPage`, a `208`-byte `priorMarker`, a `0`-byte `NativeVaultShape` `vault`,
and System-owned `payer` and `dest`. -/
def s0_v6 (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize)
    (laneBumps : Fin 8 → U8)
    (mB : Array U8 384#usize)
    (pB : Array U8 8256#usize)
    (mkB : Array U8 208#usize) : PhysicalAccountState :=
  fun k =>
    if k = ks.payer then
      { copied_owner := ks.system, copied_lamports := 10000000#u64, copied_data := emptyVec5 }
    else if k = ks.vault then
      { copied_owner := ks.pool, copied_lamports := 5890880#u64, copied_data := emptyVec5 }
    else if k = ks.master then
      { copied_owner := ks.pool, copied_lamports := 3566400#u64, copied_data := vecOfArray5 mB }
    else if hLane : ∃ i : Fin 8, k = ks.laneKeys i then
      let i := Classical.choose hLane
      { copied_owner := ks.pool
        copied_lamports := 6241920#u64
        copied_data := vecOfArray5
          (laneBytes3 masterBytes (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac))
            (laneBumps i) emptyTree12) }
    else if k = ks.rootPage then
      { copied_owner := ks.pool, copied_lamports := 58360320#u64, copied_data := vecOfArray5 pB }
    else if k = ks.priorMarker then
      { copied_owner := ks.pool, copied_lamports := 2338560#u64, copied_data := vecOfArray5 mkB }
    else if k = ks.dest then
      { copied_owner := ks.system, copied_lamports := 1000000#u64, copied_data := emptyVec5 }
    else
      { copied_owner := ks.system, copied_lamports := 0#u64, copied_data := emptyVec5 }

theorem s0_v6_at_payer (ks : PoolWitnessKeys6) (mb : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize) :
    s0_v6 ks mb bumps mB pB mkB ks.payer =
      { copied_owner := ks.system, copied_lamports := 10000000#u64, copied_data := emptyVec5 } := by
  simp [s0_v6]

theorem s0_v6_at_vault (ks : PoolWitnessKeys6) (mb : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize) :
    s0_v6 ks mb bumps mB pB mkB ks.vault =
      { copied_owner := ks.pool, copied_lamports := 5890880#u64, copied_data := emptyVec5 } := by
  simp [s0_v6, ks.hPV.symm]

theorem s0_v6_at_master (ks : PoolWitnessKeys6) (mb : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize) :
    s0_v6 ks mb bumps mB pB mkB ks.master =
      { copied_owner := ks.pool, copied_lamports := 3566400#u64, copied_data := vecOfArray5 mB } := by
  simp [s0_v6, ks.hMP, ks.hMV]

theorem s0_v6_at_lane (ks : PoolWitnessKeys6) (mb : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize) (i : Fin 8) :
    s0_v6 ks mb bumps mB pB mkB (ks.laneKeys i) =
      { copied_owner := ks.pool
        copied_lamports := 6241920#u64
        copied_data := vecOfArray5
          (laneBytes3 mb (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac))
            (bumps i) emptyTree12) } := by
  have hex : ∃ j : Fin 8, ks.laneKeys i = ks.laneKeys j := ⟨i, rfl⟩
  have hch : Classical.choose hex = i := ks.hLanesInj (Classical.choose_spec hex).symm
  unfold s0_v6
  simp only [ks.hLaneNePayer i, ks.hLaneNeVault i, ks.hLaneNeMaster i, ↓reduceIte, hex, ↓reduceDIte, hch]

theorem s0_v6_at_rootPage (ks : PoolWitnessKeys6) (mb : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize) :
    s0_v6 ks mb bumps mB pB mkB ks.rootPage =
      { copied_owner := ks.pool, copied_lamports := 58360320#u64, copied_data := vecOfArray5 pB } := by
  have hNoLane : ¬ ∃ i : Fin 8, ks.rootPage = ks.laneKeys i := fun ⟨i, h⟩ => ks.hLaneNePage i h.symm
  unfold s0_v6
  simp only [ks.hRP, ks.hRV, ks.hMR.symm, hNoLane, ↓reduceIte, ↓reduceDIte]

theorem s0_v6_at_priorMarker (ks : PoolWitnessKeys6) (mb : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize) :
    s0_v6 ks mb bumps mB pB mkB ks.priorMarker =
      { copied_owner := ks.pool, copied_lamports := 2338560#u64, copied_data := vecOfArray5 mkB } := by
  have hNoLane : ¬ ∃ i : Fin 8, ks.priorMarker = ks.laneKeys i := fun ⟨i, h⟩ => ks.hLaneNeMarker i h.symm
  unfold s0_v6
  simp only [ks.hMkP, ks.hMkV, ks.hMMk.symm, hNoLane, ks.hRMk.symm, ↓reduceIte, ↓reduceDIte]

/-- All five release account sizes `{0, 208, 384, 768 × 8, 8256}` in `s0_v6`. -/
theorem s0_v6_sizes (ks : PoolWitnessKeys6) (mb : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize) :
    (s0_v6 ks mb bumps mB pB mkB ks.master).copied_data.val.length = 384 ∧
    (∀ i : Fin 8, (s0_v6 ks mb bumps mB pB mkB (ks.laneKeys i)).copied_data.val.length = 768) ∧
    (s0_v6 ks mb bumps mB pB mkB ks.rootPage).copied_data.val.length = 8256 ∧
    (s0_v6 ks mb bumps mB pB mkB ks.priorMarker).copied_data.val.length = 208 ∧
    (s0_v6 ks mb bumps mB pB mkB ks.vault).copied_data.val.length = 0 := by
  refine ⟨?_, fun i => ?_, ?_, ?_, ?_⟩
  · rw [s0_v6_at_master]; exact vecOfArray5_length mB
  · rw [s0_v6_at_lane]; exact vecOfArray5_length _
  · rw [s0_v6_at_rootPage]; exact vecOfArray5_length pB
  · rw [s0_v6_at_priorMarker]; exact vecOfArray5_length mkB
  · rw [s0_v6_at_vault]; rfl

theorem s0_v6_vault_init (ks : PoolWitnessKeys6) (mb : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize) :
    NativeVaultShape ks.pool (s0_v6 ks mb bumps mB pB mkB ks.vault) ∧
    890880 ≤ (s0_v6 ks mb bumps mB pB mkB ks.vault).copied_lamports.val := by
  rw [s0_v6_at_vault]
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  change 890880 ≤ 5890880
  decide

theorem s0_v6_priorMarker_occupied (ks : PoolWitnessKeys6) (mb : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize)
    (hMkZero : history.page_bytes_are_zero (Array.to_slice mkB) = .ok false) :
    OccupiedMarker ks.pool (s0_v6 ks mb bumps mB pB mkB) ks.priorMarker := by
  rw [OccupiedMarker, AspisRefine.State.Occupied, s0_v6_at_priorMarker]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · rw [vecOfArray5_deref_eq]; exact hMkZero
  · rw [vec_deref_val6]; exact vecOfArray5_length mkB

/-- **DIRECT REFUTATION OF `AuditB5Indep.s0_v5_no_poolTreeStateInv`**:
`s0_v6` unconditionally satisfies `PoolTreeStateInv` (empty 8-lane forest, nonzero 384 B master,
8 distinct canonical 768 B `ASL8` lanes decoding via `lane_decode3` to `emptyLane12`, zero
spurious master lanes, zero unbacked 192 B checkpoints). -/
theorem s0_v6_poolTreeStateInv (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize)
    (hMasterBytesNz : masterBytes.val ≠ List.replicate 32 (0#u8))
    (hMasterNz : HasNonzeroByte mB.val) :
    PoolTreeStateInv ks.pool ks.master masterBytes ks.laneKeys (fun _ => []) [] []
      (s0_v6 ks masterBytes bumps mB pB mkB) where
  masterPresent := by
    rw [PoolNonzeroAccount, s0_v6_at_master]
    refine ⟨rfl, ?_⟩
    rw [vec_deref_val6]
    simpa [vecOfArray5] using hMasterNz
  masterLen := by
    rw [s0_v6_at_master, vec_deref_val6]
    exact vecOfArray5_length mB
  lanesDistinct := ⟨ks.hLanesInj, ks.hLaneNeMaster⟩
  lanesValid := fun i => by
    let lid : U8 := UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)
    have hLidLt : lid.val < 8 := i.isLt
    refine ⟨emptyLane12 masterBytes lid (bumps i), ?_, emptyTree12_valid⟩
    rw [LaneAccountDecodesAs, s0_v6_at_lane]
    have hDeref := vecOfArray5_deref_eq 768#usize (laneBytes3 masterBytes lid (bumps i) emptyTree12)
    refine ⟨rfl, ?_, rfl, rfl, hDeref, hMasterBytesNz, hLidLt⟩
    rw [hDeref]
    exact emptyLane12_decode masterBytes lid (bumps i) hMasterBytesNz hLidLt
  noOtherMasterLanes := by
    intro k _ hHdr
    have hLen := hHdr.1
    rw [vec_deref_val6] at hLen
    unfold s0_v6 at hLen
    split_ifs at hLen with h1 h2 h3 h4 h5 h6 h7
    · dsimp only at hLen; change 0 = 768 at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; change 0 = 768 at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; rw [vecOfArray5_length] at hLen; exact absurd hLen (by decide)
    · exact h4
    · dsimp only at hLen; rw [vecOfArray5_length] at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; rw [vecOfArray5_length] at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; change 0 = 768 at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; change 0 = 768 at hLen; exact absurd hLen (by decide)
  leavesFromEvents := fun _ _ hx => nomatch hx
  eventsCanonical := fun _ hev => nomatch hev
  snapshotsValid := fun _ hsnap => nomatch hsnap
  checkpointsBacked := by
    intro k ck hCk
    have hLen := decode_checkpoint_len_192 _ ck hCk.2.1
    rw [vec_deref_val6] at hLen
    unfold s0_v6 at hLen
    split_ifs at hLen with h1 h2 h3 h4 h5 h6 h7
    · dsimp only at hLen; change 0 = 192 at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; change 0 = 192 at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; rw [vecOfArray5_length] at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; rw [vecOfArray5_length] at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; rw [vecOfArray5_length] at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; rw [vecOfArray5_length] at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; change 0 = 192 at hLen; exact absurd hLen (by decide)
    · dsimp only at hLen; change 0 = 192 at hLen; exact absurd hLen (by decide)

theorem s0_v6_after_fee_poolTreeStateInv (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize)
    (hMasterBytesNz : masterBytes.val ≠ List.replicate 32 (0#u8))
    (hMasterNz : HasNonzeroByte mB.val) :
    PoolTreeStateInv ks.pool ks.master masterBytes ks.laneKeys (fun _ => []) [] []
      (debitFee (s0_v6 ks masterBytes bumps mB pB mkB) ks.payer 5000) :=
  poolTreeStateInv_of_data_owner_eq
    (s0_v6_poolTreeStateInv ks masterBytes bumps mB pB mkB hMasterBytesNz hMasterNz)
    (fun k => ⟨debitFee_owner _ ks.payer 5000 k, debitFee_data _ ks.payer 5000 k⟩)

/-! ## 2. Pool-Executing Validator Runner (`poolExecRunner`) -/

/-- **Pool-executing `CampaignValidatorRunner`**: executes the actual translated Pool entrypoint
`processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data []` and updates physical
accounts (owner, lamports, and `copied_data`) via `fold32 u s v w lp (debitFee st payer 5000) log`.
Non-terminal Pool instructions commit if and only if `processTraceAt7S solanaSpec` succeeds. -/
def poolExecRunner (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool) :
    CampaignValidatorRunner pool where
  metas := metasOf
  signers := fun _ _ => [payer]
  preprocess := fun st _ => debitFee st payer 5000
  postState := fun st ev =>
    let entry := debitFee st payer 5000
    match ev with
    | ⟨.terminal c, _, _⟩ =>
      if c.pool = pool then
        if h : ∃ log, processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] =
            .ok (.Ok (), log) then
          fold32 u s v w lp entry (Classical.choose h)
        else entry
      else entry
    | ⟨.direct _ _, _, _⟩ => entry
  rollbackState := fun st _ => debitFee st payer 5000
  body := bodyOf
  nonTerminalCommitted := fun _ ev =>
    match ev with
    | ⟨.terminal c, _, _⟩ =>
      if c.pool = pool then
        decide (∃ log, processTraceAt7S solanaSpec (envOf c.data) pool c.accounts c.data [] =
          .ok (.Ok (), log))
      else false
    | ⟨.direct _ _, _, _⟩ => false
  extraLog := fun _ _ => []

private theorem processTraceAt7S_log_unique
    {env : InvocationSyscalls7} {pool : solana_pubkey.Pubkey}
    {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}
    {log1 log2 : List (Entry32 processor.SolanaPoolCpiRuntimeV1)}
    (h1 : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log1))
    (h2 : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log2)) :
    log1 = log2 :=
  (Prod.mk.inj (Result.ok_injective (h1.symm.trans h2))).2

/-- **Discharged by construction**: every committed Pool root executed by `poolExecRunner`
satisfies `RuntimeFaithfulPool33S (sp := solanaSpec)` (`Endpoint32`). -/
theorem poolExecRunner_runtimeFaithful
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st0 : PhysicalAccountState) (stream : List VisibleCall) :
    let runner := poolExecRunner pool payer u s v w lp envOf metasOf bodyOf
    ∀ tx ∈ campaignTxLog pool runner st0 stream, tx.1.committed = true →
      ∀ r ∈ tx.1.instructions, ∀ ix infos sg b a ok body,
        r = .call ix infos sg b a ok body → ix.program_id = pool →
        RuntimeFaithfulPool33S (sp := solanaSpec) (envOf ix.data.slice) pool infos ix.data.slice
          u s v w lp r := by
  intro runner
  induction stream generalizing st0 with
  | nil => intro _ ht; cases ht
  | cons ev rest ih =>
    intro tx htx hCom r hr ix infos sg b a ok body hEq hProg
    simp only [campaignTxLog, campaignRun, List.mem_cons] at htx
    rcases htx with rfl | htail
    · rcases ev with ⟨c, ans, own⟩
      cases c with
      | direct ix0 infos0 =>
        unfold stepTx at hCom hr
        dsimp only [runner, poolExecRunner] at hCom hr
        by_cases hP : ix0.program_id = pool
        · rw [ite_eq_left hP] at hCom; exact Bool.noConfusion hCom
        · rw [ite_eq_right hP] at hCom; exact Bool.noConfusion hCom
      | terminal tc =>
        unfold stepTx at hCom hr
        dsimp only at hCom hr
        rcases List.mem_singleton.mp hr with rfl
        cases hEq
        intro _ log hTrace
        have hSlice : (vecOfSlice tc.data).slice = tc.data := vecOfSlice_slice tc.data
        rw [hSlice] at hTrace
        have hEx : ∃ l, processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] = .ok (.Ok (), l) :=
          ⟨log, hTrace⟩
        have hCh : Classical.choose hEx = log :=
          processTraceAt7S_log_unique (Classical.choose_spec hEx) hTrace
        unfold Endpoint32
        dsimp only [Execution21.pre, Execution21.post, runner, poolExecRunner]
        have hCom' : (if tc.pool = pool ∧ hasTerminalMagic tc.data then terminalCallSucceeded pool tc ans
            else if tc.pool = pool then
              decide (∃ log, processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] =
                .ok (.Ok (), log))
            else false) = true := hCom
        rw [hCom']
        change tc.pool = pool at hProg
        simp only [↓reduceIte, hProg, dite_eq_left hEx, hCh]
    · exact ih _ tx htail hCom r hr ix infos sg b a ok body hEq hProg

/-- **Discharged by construction**: every committed NON-TERMINAL Pool root (`¬ hasTerminalMagic`,
e.g. `AS8D` deposit, `AS8I` init, `AS8C` checkpoint) executed by `poolExecRunner` satisfies
`AgaveExecutesPoolEntrypointRow` unconditionally! -/
theorem poolExecRunner_agaveExec_nonTerminal
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st0 : PhysicalAccountState) (stream : List VisibleCall) :
    let runner := poolExecRunner pool payer u s v w lp envOf metasOf bodyOf
    ∀ tx ∈ campaignTxLog pool runner st0 stream, tx.1.committed = true →
      ∀ r ∈ tx.1.instructions, ∀ ix infos sg b a ok body,
        r = .call ix infos sg b a ok body → ix.program_id = pool →
        ¬ hasTerminalMagic ix.data.slice →
        AgaveExecutesPoolEntrypointRow pool (envOf ix.data.slice) r := by
  intro runner
  induction stream generalizing st0 with
  | nil => intro _ ht; cases ht
  | cons ev rest ih =>
    intro tx htx hCom r hr ix infos sg b a ok body hEq hProg hNonTerm
    simp only [campaignTxLog, campaignRun, List.mem_cons] at htx
    rcases htx with rfl | htail
    · rcases ev with ⟨c, ans, own⟩
      cases c with
      | direct ix0 infos0 =>
        unfold stepTx at hCom hr
        dsimp only [runner, poolExecRunner] at hCom hr
        by_cases hP : ix0.program_id = pool
        · rw [ite_eq_left hP] at hCom; exact Bool.noConfusion hCom
        · rw [ite_eq_right hP] at hCom; exact Bool.noConfusion hCom
      | terminal tc =>
        unfold stepTx at hCom hr
        rcases List.mem_singleton.mp hr with rfl
        cases hEq
        have hSlice : (vecOfSlice tc.data).slice = tc.data := vecOfSlice_slice tc.data
        rw [hSlice] at hNonTerm
        dsimp only at hCom
        rw [ite_eq_right (fun h => hNonTerm h.2)] at hCom
        dsimp only [runner, poolExecRunner] at hCom
        rw [ite_eq_left hProg] at hCom
        obtain ⟨log, hTr⟩ := of_decide_eq_true hCom
        intro ix' infos' sg' b' a' ok' body' hEq' _ _
        cases hEq'
        rw [hSlice]
        have hSim := processTraceAt7_simulationS (sp := solanaSpec) (envOf tc.data) pool tc.accounts tc.data []
        unfold Projects at hSim
        rw [hTr, bind_ok] at hSim
        exact hSim.symm
    · exact ih _ tx htail hCom r hr ix infos sg b a ok body hEq hProg hNonTerm

/-- Helper: payer owner preservation and preprocessing rows across every `stepTx` of
`poolExecRunner` whenever `fold32` on committed Pool calls leaves `(st payer).copied_owner = system`. -/
theorem poolExecRunner_all_tx_preprocessing
    (pool system payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (st0 : PhysicalAccountState) (hInitOwn : (st0 payer).copied_owner = system)
    (hPayerPres : ∀ st (tc : TerminalCall Unit) log,
      (st payer).copied_owner = system →
      tc.pool = pool →
      processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] = .ok (.Ok (), log) →
      (fold32 u s v w lp (debitFee st payer 5000) log payer).copied_owner = system)
    (stream : List VisibleCall) :
    let runner := poolExecRunner pool payer u s v w lp envOf metasOf bodyOf
    ∀ t ∈ campaignTxLog pool runner st0 stream,
      (t.1.committed = true →
        PreprocessFeePayerOwnerRow system t.1 ∧
        AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1) ∧
      (t.1.committed = false → FailedTransactionRow43 system t.1) := by
  intro runner
  have hStepOwn : ∀ st ev, (st payer).copied_owner = system →
      ((stepTx pool runner st ev).2 payer).copied_owner = system := by
    intro st ev hOwn
    rcases ev with ⟨c, ans, own⟩
    cases c with
    | direct ix infos =>
      unfold stepTx Transaction21.after
      dsimp only [runner, poolExecRunner]
      split_ifs <;> simpa [debitFee_owner] using hOwn
    | terminal tc =>
      unfold stepTx Transaction21.after
      dsimp only [runner, poolExecRunner]
      by_cases hCom : (if tc.pool = pool ∧ hasTerminalMagic tc.data then terminalCallSucceeded pool tc ans
          else if tc.pool = pool then
            decide (∃ log, processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] =
              .ok (.Ok (), log))
          else false) = true
      · rw [ite_eq_left hCom]
        by_cases hP : tc.pool = pool
        · rw [ite_eq_left hP]
          by_cases hEx : ∃ log, processTraceAt7S solanaSpec (envOf tc.data) pool tc.accounts tc.data [] =
              .ok (.Ok (), log)
          · rw [dite_eq_left hEx]
            exact hPayerPres st tc (Classical.choose hEx) hOwn hP (Classical.choose_spec hEx)
          · rw [dite_eq_right hEx]; simpa [debitFee_owner] using hOwn
        · rw [ite_eq_right hP]; simpa [debitFee_owner] using hOwn
      · rw [ite_eq_right hCom]; simpa [debitFee_owner] using hOwn
  induction stream generalizing st0 with
  | nil => intro t ht; cases ht
  | cons ev rest ih =>
    intro t ht
    simp only [campaignTxLog, campaignRun, List.mem_cons] at ht
    rcases ht with rfl | htRest
    · have hBefore : (stepTx pool runner st0 ev).1.1.before = st0 := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | terminal _ => rfl
        | direct _ _ => dsimp only [stepTx, runner, poolExecRunner]; split <;> rfl
      have hEntry : (stepTx pool runner st0 ev).1.1.entry = debitFee st0 payer 5000 := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | terminal _ => rfl
        | direct _ _ => dsimp only [stepTx, runner, poolExecRunner]; split <;> rfl
      have hRoll : (stepTx pool runner st0 ev).1.1.rolledBack = debitFee st0 payer 5000 := by
        rcases ev with ⟨c, ans, own⟩
        cases c with
        | terminal _ => rfl
        | direct _ _ => dsimp only [stepTx, runner, poolExecRunner]; split <;> rfl
      refine ⟨fun _ => ⟨debitFee_preprocessFeePayerOwnerRow system payer 5000 _ (by rw [hEntry, hBefore])
          (by rw [hBefore]; exact hInitOwn),
        debitFee_preprocess13 system payer 5000 systemId _ (by rw [hEntry, hBefore])⟩,
        fun _ => debitFee_failedTransactionRow43 system payer 5000 _ (by rw [hRoll, hBefore])
          (by rw [hBefore]; exact hInitOwn)⟩
    · exact ih _ (hStepOwn st0 ev hInitOwn) t htRest

/-- **Genuine deposit commitment under `poolExecRunner`**:
When `cDep` targets `pool` with `"AS8D"` magic (`[65, 83, 56, 68]`) and the translated Pool
entrypoint succeeds (`processTraceAt7S solanaSpec ... = .ok (.Ok (), logDep)`):
1. `cDep` cannot load as a terminal (`ASQ8`) instruction (`hNoLoadDep` discharged unconditionally!);
2. `stepTx` emits a **committed** transaction (`txDep.1.committed = true`) with root `rDep`;
3. `rDep.post` is updated by the Pool's own `fold32` result (`fold32 u s v w lp (debitFee st payer 5000) logDep`). -/
theorem poolExecRunner_deposit_commits
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (cDep : TerminalCall Unit)
    (ans : (ShaCall.terminal cDep).Answer) (own : ShaHistory)
    (logDep : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hPool : cDep.pool = pool)
    (hMagic : cDep.data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
    (hTrace : processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), logDep)) :
    let runner := poolExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal cDep, ans, own⟩
    (¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cDep.pool cDep.accounts cDep.data = .ok (.Ok inputs)) ∧
    res.1.1.committed = true ∧
    ∃ rDep, res.1.1.instructions = [rDep] ∧
      rDep.RootSuccess ∧
      rDep.pre = debitFee st payer 5000 ∧
      rDep.post = fold32 u s v w lp (debitFee st payer 5000) logDep ∧
      res.2 = fold32 u s v w lp (debitFee st payer 5000) logDep := by
  intro runner res
  have hNotTerm : ¬ hasTerminalMagic cDep.data := by
    intro hT
    have hEq := hMagic.symm.trans hT
    have h3 : (68#u8 : U8) = 81#u8 := by
      have := congrArg (fun l => l[3]?) hEq
      simp at this
    exact absurd h3 (by decide)
  have hNoLoad : ¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cDep.pool cDep.accounts cDep.data = .ok (.Ok inputs) := by
    rintro ⟨inputs, hL⟩
    exact hNotTerm (AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hL)
  have hEx : ∃ l, processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] = .ok (.Ok (), l) :=
    ⟨logDep, hTrace⟩
  have hCh : Classical.choose hEx = logDep :=
    processTraceAt7S_log_unique (Classical.choose_spec hEx) hTrace
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx, runner, poolExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2), ite_eq_left hPool, decide_eq_true hEx]
  refine ⟨hNoLoad, hCom, ?_⟩
  refine ⟨_, rfl, hCom, rfl, ?_, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, poolExecRunner]
    have hCom' : (if cDep.pool = pool ∧ hasTerminalMagic cDep.data then terminalCallSucceeded pool cDep ans
        else if cDep.pool = pool then
          decide (∃ log, processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] =
            .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']
    simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, poolExecRunner]
    have hCom' : (if cDep.pool = pool ∧ hasTerminalMagic cDep.data then terminalCallSucceeded pool cDep ans
        else if cDep.pool = pool then
          decide (∃ log, processTraceAt7S solanaSpec (envOf cDep.data) pool cDep.accounts cDep.data [] =
            .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']
    simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]

/-- **Genuine withdrawal commitment under `poolExecRunner`**:
When `cWdr` targets `pool` with `"ASQ8"` magic (`[65, 83, 81, 56]`), loads valid terminal inputs
for `master` with nullifier `n`, succeeds under `terminalCallSucceeded`, and executes via
`processTraceAt7S solanaSpec ... = .ok (.Ok (), logWdr)`:
1. `stepTx` emits a **committed** transaction (`txWdr.1.committed = true`) with root `rWdr`;
2. `rWdr.post = fold32 u s v w lp (debitFee st payer 5000) logWdr`;
3. `rootNullifierForMaster pool master rWdr = some n` and
   `committedNullifiersForMaster pool master [txWdr] = [n]` (NON-EMPTY!). -/
theorem poolExecRunner_withdrawal_commits
    (pool payer master : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (cWdr : TerminalCall Unit)
    (ans : (ShaCall.terminal cWdr).Answer) (own : ShaHistory)
    (logWdr : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (mAcc : solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (n : NullifierWords)
    (hPool : cWdr.pool = pool)
    (hIdx0 : Slice.index_usize cWdr.accounts 0#usize = .ok mAcc)
    (hMasterKey : mAcc.key = master)
    (hLoad : pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n)
    (hSucc : terminalCallSucceeded pool cWdr ans = true)
    (hTrace : processTraceAt7S solanaSpec (envOf cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr)) :
    let runner := poolExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal cWdr, ans, own⟩
    res.1.1.committed = true ∧
    ∃ rWdr, res.1.1.instructions = [rWdr] ∧
      rWdr.RootSuccess ∧
      rWdr.pre = debitFee st payer 5000 ∧
      rWdr.post = fold32 u s v w lp (debitFee st payer 5000) logWdr ∧
      res.2 = fold32 u s v w lp (debitFee st payer 5000) logWdr ∧
      rootNullifierForMaster pool master rWdr = some n ∧
      committedNullifiersForMaster pool master [res.1] = [n] := by
  intro runner res
  have hMagic : hasTerminalMagic cWdr.data := AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hLoad
  have hEx : ∃ l, processTraceAt7S solanaSpec (envOf cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), l) :=
    ⟨logWdr, hTrace⟩
  have hCh : Classical.choose hEx = logWdr :=
    processTraceAt7S_log_unique (Classical.choose_spec hEx) hTrace
  have hCom : res.1.1.committed = true := by
    dsimp only [res, stepTx]
    rw [ite_eq_left ⟨hPool, hMagic⟩]
    exact hSucc
  have hRootNull : rootNullifierForMaster pool master
      (.call { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ans, own⟩,
               data := vecOfSlice cWdr.data }
        cWdr.accounts [payer] (debitFee st payer 5000)
        (runner.postState st ⟨.terminal cWdr, ans, own⟩) res.1.1.committed
        (bodyOf st ⟨.terminal cWdr, ans, own⟩).toExec) = some n := by
    unfold rootNullifierForMaster
    have hRM := rootMasterNullifier_of_call (pool := pool)
      (ix := { program_id := cWdr.pool, accounts := metasOf st ⟨.terminal cWdr, ans, own⟩,
               data := vecOfSlice cWdr.data })
      (infos := cWdr.accounts)
      (sg := [payer]) (b := debitFee st payer 5000)
      (a := runner.postState st ⟨.terminal cWdr, ans, own⟩)
      (s := res.1.1.committed) (body := (bodyOf st ⟨.terminal cWdr, ans, own⟩).toExec)
      hPool hIdx0 (by rw [vecOfSlice_slice]; exact hLoad) hNull
    rw [hRM, hMasterKey]
    simp
  refine ⟨hCom, _, rfl, hCom, rfl, ?_, ?_, hRootNull, ?_⟩
  · dsimp only [res, stepTx, Execution21.post, runner, poolExecRunner]
    have hCom' : (if cWdr.pool = pool ∧ hasTerminalMagic cWdr.data then terminalCallSucceeded pool cWdr ans
        else if cWdr.pool = pool then
          decide (∃ log, processTraceAt7S solanaSpec (envOf cWdr.data) pool cWdr.accounts cWdr.data [] =
            .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']
    simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · dsimp only [res, stepTx, Transaction21.after, runner, poolExecRunner]
    have hCom' : (if cWdr.pool = pool ∧ hasTerminalMagic cWdr.data then terminalCallSucceeded pool cWdr ans
        else if cWdr.pool = pool then
          decide (∃ log, processTraceAt7S solanaSpec (envOf cWdr.data) pool cWdr.accounts cWdr.data [] =
            .ok (.Ok (), log))
        else false) = true := hCom
    rw [hCom']
    simp only [↓reduceIte, hPool, dite_eq_left hEx, hCh]
  · unfold committedNullifiersForMaster AspisSequenceInvariants.Multi.committedNullifiersMulti
      AspisSequenceInvariants.Multi.rootsNullifiers
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hCom]
    simp only [↓reduceIte]
    dsimp only [res, stepTx, runner, poolExecRunner]
    simp only [List.filterMap_cons, List.filterMap_nil]
    have hRN := hRootNull
    dsimp only [res, stepTx, runner, poolExecRunner] at hRN
    rw [hRN]

/-- Concrete 4-byte invalid instruction payload `[0, 0, 0, 0]`. -/
def rejectedPayload : Slice U8 :=
  Array.to_slice (Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8])

private theorem slice_eq_false_of_head_ne (a b : Slice U8) (x y : U8)
    (ha : a.val[0]? = some x) (hb : b.val[0]? = some y) (hne : x ≠ y) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok false := by
  have hEq : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) :=
    AspisRefine.PoolHash3.byte_slice_eq3 a b
  rw [hEq]
  congr 1
  rw [decide_eq_false_iff_not]
  intro h
  have := congrArg (fun s : Slice U8 => s.val[0]?) h
  rw [ha, hb] at this
  exact hne (Option.some.inj this)

private theorem plain32_ok_inv {R α : Type} {m : Result α} {l0 l1 : List (Entry32 R)} {a : α}
    (h : plain32 m l0 = .ok (a, l1)) : m = .ok a ∧ l1 = l0 := by
  unfold plain32 at h
  obtain ⟨a0, hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  rcases Prod.mk.inj (Result.ok_injective heq) with ⟨rfl, rfl⟩
  exact ⟨hm, rfl⟩

private theorem trace32_lift_bind_inv {R α β : Type} {m : Result α}
    {f : α → Trace32 R β} {l0 l1 : List (Entry32 R)} {b : β}
    (h : (do let x ← liftM m; f x) l0 = .ok (b, l1)) :
    ∃ a, m = .ok a ∧ f a l0 = .ok (b, l1) := by
  change (do let (a, l') ← plain32 m l0; f a l') = .ok (b, l1) at h
  obtain ⟨⟨a, l'⟩, hp, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨hm, rfl⟩ := plain32_ok_inv hp
  exact ⟨a, hm, hf⟩

private theorem trace32_bind_inv {R α β : Type} {m : Trace32 R α}
    {f : α → Trace32 R β} {l0 l2 : List (Entry32 R)} {b : β}
    (h : (do let x ← m; f x) l0 = .ok (b, l2)) :
    ∃ a l1, m l0 = .ok (a, l1) ∧ f a l1 = .ok (b, l2) := by
  change (do let (a, l1) ← m l0; f a l1) = .ok (b, l2) at h
  obtain ⟨⟨a, l1⟩, hm, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact ⟨a, l1, hm, hf⟩

/-- `processTraceAt7S solanaSpec` NEVER returns `.ok (.Ok (), log)` on `[0, 0, 0, 0]`. -/
theorem processTraceAt7S_rejectedPayload_not_ok
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) :
    processTraceAt7S solanaSpec env pool accounts rejectedPayload [] ≠ .ok (.Ok (), log) := by
  intro h
  unfold processTraceAt7S at h
  obtain ⟨s, _, h⟩ := trace32_lift_bind_inv h
  obtain ⟨_, _, h⟩ := trace32_lift_bind_inv h
  obtain ⟨i, _, h⟩ := trace32_lift_bind_inv h
  obtain ⟨r, _, h⟩ := trace32_lift_bind_inv h
  obtain ⟨cf, _, h⟩ := trace32_lift_bind_inv h
  cases cf with
  | Break res =>
    have ⟨hFrom, _⟩ := plain32_ok_inv h
    exact from_residual_not_ok _ _ _ hFrom
  | Continue _ =>
    have hNotLt : ¬ Slice.len rejectedPayload < 4#usize := by
      change ¬ (4 : Nat) < 4; decide
    rw [ite_eq_right hNotLt] at h
    obtain ⟨r1, l6, hDisp, h⟩ := trace32_bind_inv h
    have hCut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        rejectedPayload { «end» := 4#usize } = .ok rejectedPayload := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
        UScalar.ofNatCore_val_eq]
      have hLe : 4 ≤ rejectedPayload.length := by simp [rejectedPayload]
      rw [ite_eq_left hLe]
      apply congrArg Result.ok
      apply Slice.ext
      simp [rejectedPayload]
    have hArr : ∀ a : Array U8 4#usize,
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a () = .ok a.to_slice := fun _ => rfl
    have hB0 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 rejectedPayload
        (Array.make 4#usize [65#u8, 83#u8, 56#u8, 73#u8]).to_slice = .ok false :=
      slice_eq_false_of_head_ne _ _ 0#u8 65#u8 rfl rfl (by decide)
    have hB1 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 rejectedPayload
        (Array.make 4#usize [65#u8, 83#u8, 56#u8, 67#u8]).to_slice = .ok false :=
      slice_eq_false_of_head_ne _ _ 0#u8 65#u8 rfl rfl (by decide)
    have hB2 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 rejectedPayload
        (Array.make 4#usize [65#u8, 83#u8, 56#u8, 68#u8]).to_slice = .ok false :=
      slice_eq_false_of_head_ne _ _ 0#u8 65#u8 rfl rfl (by decide)
    have hB3 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 rejectedPayload
        (Array.make 4#usize [65#u8, 83#u8, 81#u8, 56#u8]).to_slice = .ok false :=
      slice_eq_false_of_head_ne _ _ 0#u8 65#u8 rfl rfl (by decide)
    have hStepPlain : ∀ {α β : Type} (m : Result α) (a : α) (f : α → Trace32 processor.SolanaPoolCpiRuntimeV1 β)
        (l : List (Entry32 processor.SolanaPoolCpiRuntimeV1)),
        m = .ok a → (do let x ← liftM m; f x) l = f a l := by
      intro α β m a f l hm
      change (do let (x, l') ← plain32 m l; f x l') = f a l
      simp [plain32, hm, bind_ok]
    unfold dispatchTraceAt7S at hDisp
    rw [hStepPlain _ _ _ _ hCut, hStepPlain _ _ _ _ (hArr _), hStepPlain _ _ _ _ hB0,
      ite_eq_right Bool.false_ne_true, hStepPlain _ _ _ _ (hArr _), hStepPlain _ _ _ _ hB1,
      ite_eq_right Bool.false_ne_true, hStepPlain _ _ _ _ (hArr _), hStepPlain _ _ _ _ hB2,
      ite_eq_right Bool.false_ne_true, hStepPlain _ _ _ _ (hArr _), hStepPlain _ _ _ _ hB3,
      ite_eq_right Bool.false_ne_true] at hDisp
    have hR1 : r1 = .Ok (.Err .InvalidInstructionData) := by
      have ⟨hOk, _⟩ := plain32_ok_inv hDisp
      exact (Result.ok_injective hOk).symm
    subst hR1
    obtain ⟨_, _, h⟩ := trace32_lift_bind_inv h
    obtain ⟨_, _, h⟩ := trace32_lift_bind_inv h
    have ⟨hErr, _⟩ := plain32_ok_inv h
    cases Result.ok_injective hErr

/-- **Unconditional rollback of rejected instruction `[0, 0, 0, 0]` under `poolExecRunner`**:
1. Discharges `hNoLoadRej` unconditionally (`¬ ∃ inputs, load_terminal_inputs_v1 ... = .ok (.Ok inputs)`);
2. `stepTx` unconditionally produces `committed = false` and rolls back to `debitFee st payer 5000`. -/
theorem poolExecRunner_rejected_rolls_back
    (pool payer : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (st : PhysicalAccountState) (cRej : TerminalCall Unit)
    (ans : (ShaCall.terminal cRej).Answer) (own : ShaHistory)
    (hData : cRej.data = rejectedPayload) :
    let runner := poolExecRunner pool payer u s v w lp envOf metasOf bodyOf
    let res := stepTx pool runner st ⟨.terminal cRej, ans, own⟩
    (¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cRej.pool cRej.accounts cRej.data = .ok (.Ok inputs)) ∧
    res.1.1.committed = false ∧
    res.2 = debitFee st payer 5000 := by
  intro runner res
  have hNotTerm : ¬ hasTerminalMagic cRej.data := by
    rw [hData]
    intro hT
    have h0 : (0#u8 : U8) = 65#u8 := by
      have := congrArg (fun l => l[0]?) hT
      simp [rejectedPayload] at this
    exact absurd h0 (by decide)
  have hNoLoad : ¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 cRej.pool cRej.accounts cRej.data = .ok (.Ok inputs) := by
    rintro ⟨inputs, hL⟩
    exact hNotTerm (AspisE2E.PoolPoseidonBridge.load_terminal_inputs_magic hL)
  have hComFalse : res.1.1.committed = false := by
    dsimp only [res, stepTx, runner, poolExecRunner]
    rw [ite_eq_right (fun h => hNotTerm h.2)]
    split_ifs with hP
    · rw [decide_eq_false_iff_not]
      rintro ⟨log, hTr⟩
      rw [hData] at hTr
      exact processTraceAt7S_rejectedPayload_not_ok _ _ _ _ hTr
    · rfl
  refine ⟨hNoLoad, hComFalse, ?_⟩
  change res.1.1.after = debitFee st payer 5000
  unfold Transaction21.after
  rw [hComFalse]
  rfl

/-- **Discharged `hNatInit` after a committed `AS8D` deposit under `poolExecRunner`**:
For a 1-transaction prefix `[txDep]` whose sole call `cDep` has `"AS8D"` magic (so
`¬ hasTerminalMagic cDep.data`), `invocation_seq_solvency` + `debit_forces_terminal` proves
`NativeVaultShape ks.pool` and `890880 ≤ copied_lamports` on the post-deposit state `initialState H`
directly from `s0_v6_vault_init` (no extra vault-preservation assumption on `cDep`!). -/
theorem poolExecRunner_deposit_preserves_vault_init
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (ks : PoolWitnessKeys6)
    (masterBytes : Array U8 32#usize) (bumps : Fin 8 → U8)
    (mB : Array U8 384#usize) (pB : Array U8 8256#usize) (mkB : Array U8 208#usize)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E ks.pool ks.token ks.system (cellBytes1 ∘ dc) cellLamports)
    (envOf : Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody ks.pool)
    (H : Bytes → AspisV8R19.SourceDuplexStep.State)
    (cDep : TerminalCall Unit) (ans : (ShaCall.terminal cDep).Answer) (own : ShaHistory)
    (hMagic : cDep.data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
    (hPayerPres : ∀ st (tc : TerminalCall Unit) log,
      (st ks.payer).copied_owner = ks.system →
      tc.pool = ks.pool →
      processTraceAt7S solanaSpec (envOf tc.data) ks.pool tc.accounts tc.data [] = .ok (.Ok (), log) →
      (fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
        (debitFee st ks.payer 5000) log ks.payer).copied_owner = ks.system)
    (rootEnv : Execution21 → InvocationSyscalls7) :
    let runner := poolExecRunner ks.pool ks.payer rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost envOf metasOf bodyOf
    let s0 := s0_v6 ks masterBytes bumps mB pB mkB
    let natives := [trackedVault ks.vault]
    let step := stepTx ks.pool runner s0 ⟨.terminal cDep, ans, own⟩
    AdoptedTxRows ks.pool ks.system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost rootEnv step.1 →
    (step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      AgaveExecutesPoolEntrypointRow ks.pool (rootEnv r) r) →
    (step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = ks.pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) ks.pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    NativeVaultShape ks.pool (step.2 ks.vault) ∧
    890880 ≤ (step.2 ks.vault).copied_lamports.val := by
  intro runner s0 natives step hAdopted hPoolExec hRetAttr hCopyVis
  have hNotTerm : ¬ hasTerminalMagic cDep.data := by
    intro hT
    have hEq := hMagic.symm.trans hT
    have h3 : (68#u8 : U8) = 81#u8 := by
      have := congrArg (fun l => l[3]?) hEq
      simp at this
    exact absurd h3 (by decide)
  have hEv : campaignTxLog ks.pool runner s0 [⟨.terminal cDep, ans, own⟩] = [step.1] := rfl
  have hFin : campaignFinalState ks.pool runner s0 [⟨.terminal cDep, ans, own⟩] = step.2 := rfl
  have hSeq : Transactions13 [step.1] s0 step.2 := by
    rw [← hEv, ← hFin]
    exact campaignTxLog_transactions13 ks.pool runner s0 [⟨.terminal cDep, ans, own⟩]
  have hThreadSucc : step.1.1.committed = true →
      Thread21 step.1.1.instructions step.1.1.entry step.1.1.after ∧
      ∀ r ∈ step.1.1.instructions, r.RootSuccess := by
    exact campaignTxLog_committed_thread_and_success ks.pool runner s0
      [⟨.terminal cDep, ans, own⟩] step.1 (by rw [hEv]; exact List.mem_cons_self ..)
  have hConcrete : ConcreteTx dc lc ks.pool ks.system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost step.1 :=
    concreteTx_of_adopted_and_proposed hAdopted hThreadSucc hPoolExec hRetAttr hCopyVis
  have hPreproc : step.1.1.committed = true → PreprocessFeePayerOwnerRow ks.system step.1.1 := by
    have hInitOwn : (s0 ks.payer).copied_owner = ks.system := by
      dsimp only [s0]; rw [s0_v6_at_payer]
    have hAll := poolExecRunner_all_tx_preprocessing ks.pool ks.system ks.payer
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost envOf metasOf bodyOf
      rows.systemId s0 hInitOwn hPayerPres [⟨.terminal cDep, ans, own⟩]
      step.1 (by rw [hEv]; exact List.mem_cons_self ..)
    exact fun hc => (hAll.1 hc).1
  have hFrameAt : step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = ks.pool →
      terminalRoot ks.pool r → False := by
    intro _ r hr ix infos sg b a ok body hEq _ hTerm
    dsimp only [step, stepTx] at hr
    simp only [List.mem_singleton] at hr
    subst hr
    cases hEq
    have hMag : hasTerminalMagic (vecOfSlice cDep.data).slice := hTerm.2
    rw [vecOfSlice_slice] at hMag
    exact hNotTerm hMag
  let rowsH := rowsAtOracle rows dc lc H
  have hFrameRet : step.1.1.committed = true → ∀ r ∈ step.1.1.instructions,
      frameReturn dc lc H ks.pool r := by
    intro hc r hr
    dsimp only [step, stepTx] at hr
    simp only [List.mem_singleton] at hr
    subst hr
    intro hProg hMag
    have hMag' : hasTerminalMagic cDep.data := by
      have h0 : (vecOfSlice cDep.data).slice = cDep.data := vecOfSlice_slice cDep.data
      rw [h0] at hMag
      exact hMag
    exact False.elim (hNotTerm hMag')
  have hLink := concrete_tx rowsH (concreteTx_at_oracle rows H hConcrete) hFrameRet
  have hInitV := s0_v6_vault_init ks masterBytes bumps mB pB mkB
  obtain ⟨_, _, hS, hR, _, _⟩ :=
    invocation_seq_solvency H rowsH ks.vault 890880 (by decide)
      [step.1] [] s0 step.2 hInitV.1 hInitV.2 hSeq (by
        intro t ht
        simp only [List.mem_singleton] at ht
        subst ht
        refine ⟨hLink.1, ?_, ?_⟩
        · intro hc
          rw [sequence_entry_of_footprint rowsH hSeq
            (fun t' ht' => by simp at ht'; subst ht'; exact hLink.1)
            (fun t' ht' hc' => by
              simp at ht'; subst ht'
              exact balanceFootprint_of_preprocessFeePayerOwnerRow (hPreproc hc') (trackedVault ks.vault))
            (fun t' ht' => by
              simp at ht'; subst ht'
              exact hLink.2.2 (trackedVault ks.vault) List.mem_cons_self)
            hInitV.1 step.1 List.mem_cons_self hc]
        · intro hc e he
          refine ⟨hLink.2.2 (trackedVault ks.vault) List.mem_cons_self hc e he, ?_⟩
          intro shape debit
          have hMagicT : terminalRoot ks.pool e := by
            cases hLink.1 with
            | failed hf _ => exact False.elim (Bool.false_ne_true (hf.symm.trans hc))
            | committed _ _ _ roots => exact debit_forces_terminal rowsH (roots e he) shape debit
          cases e with
          | atom _ _ => exact False.elim hMagicT
          | seq _ _ => exact False.elim hMagicT
          | call ix infos sg b a ok body =>
            exact False.elim (hFrameAt hc _ he ix infos sg b a ok body rfl hMagicT.1 hMagicT))
  exact ⟨hS, hR⟩

/-! ## 3. Real HKDF-SHA256 Wallet Key Derivation Law (`realWalletPhi6 ≠ Phi_ideal`) -/

/-- FIPS 180-4 SHA-256 initial hash values `H0..H7`. -/
def sha256IV : List UInt32 :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- FIPS 180-4 SHA-256 round constants `K0..K63`. -/
def sha256K : List UInt32 :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def be32OfBytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

private def bytesOfBe32 (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

private def bytesOfBe64 (n : UInt64) : List UInt8 :=
  [(n >>> 56).toUInt8, (n >>> 48).toUInt8, (n >>> 40).toUInt8, (n >>> 32).toUInt8,
   (n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]

private def bytesOfLe32 (n : UInt32) : List UInt8 :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

private def le32OfBytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

private def sha256ScheduleStep (w : _root_.Array UInt32) (i : Nat) : UInt32 :=
  let w15 := w.getD (i - 15) 0
  let w2 := w.getD (i - 2) 0
  let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
  let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
  w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1

private def sha256CompressBlock (st : List UInt32) (blk : List UInt8) : List UInt32 :=
  let w0 : _root_.Array UInt32 := (List.range 16).foldl (fun acc j =>
    let k := 4 * j
    acc.push (be32OfBytes (blk.getD k 0) (blk.getD (k + 1) 0) (blk.getD (k + 2) 0) (blk.getD (k + 3) 0)))
    #[]
  let w : _root_.Array UInt32 := (List.range 48).foldl (fun acc idx =>
    acc.push (sha256ScheduleStep acc (16 + idx))) w0
  let h0 := st.getD 0 0; let h1 := st.getD 1 0; let h2 := st.getD 2 0; let h3 := st.getD 3 0
  let h4 := st.getD 4 0; let h5 := st.getD 5 0; let h6 := st.getD 6 0; let h7 := st.getD 7 0
  let (a, b, c, d, e, f, g, h) := (List.range 64).foldl (fun (a, b, c, d, e, f, g, h) i =>
    let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
    let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
    let t1 := h + s1 + ch + sha256K.getD i 0 + w.getD i 0
    let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    (t1 + t2, a, b, c, d + t1, e, f, g)) (h0, h1, h2, h3, h4, h5, h6, h7)
  [h0 + a, h1 + b, h2 + c, h3 + d, h4 + e, h5 + f, h6 + g, h7 + h]

private def sha256Pad (msg : List UInt8) : List UInt8 :=
  let bitLen : UInt64 := UInt64.ofNat (msg.length * 8)
  let rem := (msg.length + 1) % 64
  let zeros := if rem ≤ 56 then 56 - rem else 120 - rem
  msg ++ [0x80] ++ List.replicate zeros 0 ++ bytesOfBe64 bitLen

private def sha256FoldBlocks : Nat → List UInt32 → List UInt8 → List UInt32
  | 0, st, _ => st
  | n + 1, st, bytes =>
    sha256FoldBlocks n (sha256CompressBlock st (bytes.take 64)) (bytes.drop 64)

/-- FIPS 180-4 SHA-256 returning a 32-byte digest. -/
def sha256Bytes (msg : List UInt8) : List UInt8 :=
  let padded := sha256Pad msg
  let nBlocks := padded.length / 64
  (sha256FoldBlocks nBlocks sha256IV padded).flatMap bytesOfBe32

/-- RFC 2104 HMAC-SHA256 returning a 32-byte MAC. -/
def hmacSha256Bytes (key msg : List UInt8) : List UInt8 :=
  let k0 := if key.length > 64 then sha256Bytes key else key
  let kPad := k0 ++ List.replicate (64 - k0.length) 0
  let ipad := kPad.map (· ^^^ 0x36)
  let opad := kPad.map (· ^^^ 0x5c)
  sha256Bytes (opad ++ sha256Bytes (ipad ++ msg))

/-- RFC 5869 HKDF-SHA256 (`L = 32` bytes), matching `crates/aspis-pq-notes/src/kdf.rs:208-218`. -/
def hkdfSha256Expand32 (salt ikm info : List UInt8) : List UInt8 :=
  let prk := hmacSha256Bytes salt ikm
  hmacSha256Bytes prk (info ++ [1])

/-- Counter-mode SHA-256 identity-key derivation into `Key = Fin 8 → M31Exact`, matching
`crates/aspis-pq-notes/src/kdf.rs:316-350` (`derive_legacy_identity_key_v1`). -/
def deriveLegacyIdentityKeyV1 (accountSeed : List UInt8) : Key :=
  let labelBytes := legacyIdentityKeyLabelV1.toUTF8.toList
  let draws : List UInt32 := (List.range 8).flatMap fun ctr =>
    let blk := sha256Bytes (labelBytes ++ accountSeed ++ bytesOfLe32 (UInt32.ofNat ctr))
    (List.range 8).map fun j =>
      let k := 4 * j
      le32OfBytes (blk.getD k 0) (blk.getD (k + 1) 0) (blk.getD (k + 2) 0) (blk.getD (k + 3) 0)
        &&& 0x7fffffff
  let accepted : List UInt32 := draws.filter (fun d => d.toNat < 2147483647)
  fun j =>
    let v := (accepted.getD j.val 0).toNat
    if hv : v < 2147483647 then
      ⟨v, hv⟩
    else
      ⟨0, by decide⟩

/-- Real wallet per-user nullifier-key derivation from a 64-byte Solflare signature and account
index, matching `crates/aspis-pq-notes/src/kdf.rs:208-218, 305-350`. -/
def deriveRealWalletKey (solflareSig : List UInt8) (accountIndex : Nat) : Key :=
  let accountSeed := hkdfSha256Expand32
    solflareSeedHkdfSaltV1.toUTF8.toList
    solflareSig
    (accountSeedInfo accountIndex).toUTF8.toList
  deriveLegacyIdentityKeyV1 accountSeed

/-- Two concrete 64-byte secret Solflare signature samples per user (finite uniform seed law). -/
def seedSigA : List UInt8 := List.replicate 64 0x11
def seedSigB : List UInt8 := List.replicate 64 0x22

def singleUserSigLaw : Law (List UInt8) where
  weights := [(seedSigA, 1 / 2), (seedSigB, 1 / 2)]
  nonnegative := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  normalized := by norm_num

/-- Real wallet two-user key law `realWalletPhi6 : Law (Unit × (Fin 2 → Key))`:
draws independent 64-byte Solflare signatures `(sig0, sig1)` for users `0` and `1`, then
deterministically derives each user's `nullifier_key` via `deriveRealWalletKey`
(HKDF-SHA256 + counter-mode SHA-256). -/
def realWalletPhi6 : Law (Unit × (Fin 2 → Key)) :=
  ManySpend.FiniteLaw.bind singleUserSigLaw (fun s0 =>
    pushLaw singleUserSigLaw (fun s1 =>
      ((), Fin.cons (deriveRealWalletKey s0 0)
             (Fin.cons (deriveRealWalletKey s1 1) Fin.elim0))))

attribute [local irreducible] deriveRealWalletKey uniformKey uniformKeys idealKeyProduct
  Finset.univ Fintype.card

private theorem law_expectation_zero {α : Type} (L : Law α) :
    ManySpend.FiniteLaw.expectation L (fun _ => (0 : ℚ)) = 0 := by
  unfold ManySpend.FiniteLaw.expectation ManySpend.FiniteLaw.listExpect
  have h : ∀ l : List (α × ℚ), (List.map (fun z => z.2 * (0 : ℚ)) l).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, mul_zero, zero_add]; exact ih
  exact h L.weights

private theorem law_expectation_const_mul {α : Type} (L : Law α) (c : ℚ) (f : α → ℚ) :
    ManySpend.FiniteLaw.expectation L (fun x => c * f x) =
      c * ManySpend.FiniteLaw.expectation L f := by
  unfold ManySpend.FiniteLaw.expectation ManySpend.FiniteLaw.listExpect
  have h : ∀ l : List (α × ℚ),
      (List.map (fun z => z.2 * (c * f z.1)) l).sum =
        c * (List.map (fun z => z.2 * f z.1) l).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p rest ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      ring
  exact h L.weights

private theorem law_mass_eq_expectation {α : Type} (L : Law α) (E : α → Prop) :
    L.mass E = ManySpend.FiniteLaw.expectation L (fun x => @ite ℚ (E x) (Classical.propDecidable _) 1 0) := by
  unfold Law.mass ManySpend.FiniteLaw.expectation ManySpend.FiniteLaw.listExpect
  congr 1
  apply List.map_congr_left
  intro z _
  dsimp only
  by_cases h : E z.1
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private theorem uniformKey_point_mass (k0 : Key) :
    uniformKey.mass (fun k => k = k0) = 1 / (Fintype.card Key : ℚ) := by
  rw [uniformKey_mass]
  simp [Finset.sum_ite_eq']

private theorem uniformKeys_two_point_mass (ks : Fin 2 → Key) :
    (uniformKeys 2).mass (fun k => k = ks) =
      (1 / (Fintype.card Key : ℚ)) * (1 / (Fintype.card Key : ℚ)) := by
  have hUnfold : uniformKeys 2 =
      ManySpend.FiniteLaw.bind uniformKey (fun k0 =>
        pushLaw (ManySpend.FiniteLaw.bind uniformKey (fun k1 =>
          pushLaw (point Fin.elim0) (fun rest => Fin.cons k1 rest))) (fun rest => Fin.cons k0 rest)) := by
    simp only [uniformKeys]
  rw [hUnfold, law_mass_eq_expectation, ManySpend.FiniteLaw.expectation_bind]
  have hInner : ∀ k0 : Key,
      ManySpend.FiniteLaw.expectation
        (pushLaw (ManySpend.FiniteLaw.bind uniformKey (fun k1 => pushLaw (point Fin.elim0) (fun rest => Fin.cons k1 rest)))
          (fun rest => Fin.cons k0 rest))
        (fun x => @ite ℚ (x = ks) (Classical.propDecidable _) 1 0) =
      @ite ℚ (k0 = ks 0) (Classical.propDecidable _) (1 / (Fintype.card Key : ℚ)) 0 := by
    intro k0
    rw [expectation_pushLaw, ManySpend.FiniteLaw.expectation_bind]
    have hEq2 : ∀ k1 : Key,
        ManySpend.FiniteLaw.expectation (pushLaw (point Fin.elim0) (fun rest => Fin.cons k1 rest))
          (fun rest => @ite ℚ (Fin.cons k0 rest = ks) (Classical.propDecidable _) (1 : ℚ) 0) =
        @ite ℚ (k0 = ks 0 ∧ k1 = ks 1) (Classical.propDecidable _) 1 0 := by
      intro k1
      rw [expectation_pushLaw, ManySpend.FiniteLaw.expectation_point]
      have hIff : (Fin.cons k0 (Fin.cons k1 Fin.elim0) = ks) ↔ (k0 = ks 0 ∧ k1 = ks 1) := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · rintro ⟨h0, h1'⟩
          funext u
          fin_cases u
          · exact h0
          · exact h1'
      by_cases hc : k0 = ks 0 ∧ k1 = ks 1
      · rw [ite_eq_left (hIff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hIff.mp h)), ite_eq_right hc]
    simp_rw [hEq2]
    by_cases h0 : k0 = ks 0
    · rw [ite_eq_left h0]
      have hFn : (fun k1 => @ite ℚ (k0 = ks 0 ∧ k1 = ks 1) (Classical.propDecidable _) (1 : ℚ) 0) =
          (fun k1 => @ite ℚ (k1 = ks 1) (Classical.propDecidable _) (1 : ℚ) 0) := by
        funext k1
        by_cases h1' : k1 = ks 1
        · rw [ite_eq_left ⟨h0, h1'⟩, ite_eq_left h1']
        · rw [ite_eq_right (fun h => h1' h.2), ite_eq_right h1']
      rw [hFn, ← law_mass_eq_expectation, uniformKey_point_mass]
    · rw [ite_eq_right h0]
      have hFn : (fun k1 => @ite ℚ (k0 = ks 0 ∧ k1 = ks 1) (Classical.propDecidable _) (1 : ℚ) 0) =
          (fun _ => (0 : ℚ)) := by
        funext k1
        rw [ite_eq_right (fun h => h0 h.1)]
      rw [hFn]
      exact law_expectation_zero uniformKey
  simp_rw [hInner]
  have hFn0 : (fun k0 => @ite ℚ (k0 = ks 0) (Classical.propDecidable _) (1 / (Fintype.card Key : ℚ)) 0) =
      (fun k0 => (1 / (Fintype.card Key : ℚ)) * @ite ℚ (k0 = ks 0) (Classical.propDecidable _) 1 0) := by
    funext k0
    by_cases h0 : k0 = ks 0
    · rw [ite_eq_left h0, ite_eq_left h0, mul_one]
    · rw [ite_eq_right h0, ite_eq_right h0, mul_zero]
  rw [hFn0, law_expectation_const_mul, ← law_mass_eq_expectation, uniformKey_point_mass]

/-- **PROVED SYMBOLICALLY (zero kernel reduction of SHA-256)**:
`realWalletPhi6` (derived by HKDF-SHA256 + counter-mode SHA-256) is strictly distinct from the
ideal uniform key product `idealKeyProduct (point ()) 2`. -/
theorem realWalletPhi6_ne_ideal :
    realWalletPhi6 ≠ idealKeyProduct (point ()) 2 := by
  intro hEq
  let i0 : Unit × (Fin 2 → Key) :=
    ((), Fin.cons (deriveRealWalletKey seedSigA 0)
           (Fin.cons (deriveRealWalletKey seedSigA 1) Fin.elim0))
  have hMassEq := congrArg (fun L : Law (Unit × (Fin 2 → Key)) => L.mass (fun i => i = i0)) hEq
  have hRealGe : (1 : ℚ) / 4 ≤ realWalletPhi6.mass (fun i => i = i0) := by
    rw [law_mass_eq_expectation]
    unfold realWalletPhi6
    rw [ManySpend.FiniteLaw.expectation_bind]
    simp_rw [expectation_pushLaw]
    unfold singleUserSigLaw ManySpend.FiniteLaw.expectation ManySpend.FiniteLaw.listExpect
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hEq0 : ((), Fin.cons (deriveRealWalletKey seedSigA 0)
        (Fin.cons (deriveRealWalletKey seedSigA 1) Fin.elim0)) = i0 := rfl
    rw [ite_eq_left hEq0]
    have hNonneg : ∀ (p : Prop) (inst : Decidable p), (0 : ℚ) ≤ @ite ℚ p inst 1 0 := by
      intro p inst
      cases inst with
      | isFalse h => rw [ite_eq_right h]
      | isTrue h => rw [ite_eq_left h]; norm_num
    have hA := hNonneg _ (Classical.propDecidable (((), Fin.cons (deriveRealWalletKey seedSigA 0)
        (Fin.cons (deriveRealWalletKey seedSigB 1) Fin.elim0)) = i0))
    have hB := hNonneg _ (Classical.propDecidable (((), Fin.cons (deriveRealWalletKey seedSigB 0)
        (Fin.cons (deriveRealWalletKey seedSigA 1) Fin.elim0)) = i0))
    have hC := hNonneg _ (Classical.propDecidable (((), Fin.cons (deriveRealWalletKey seedSigB 0)
        (Fin.cons (deriveRealWalletKey seedSigB 1) Fin.elim0)) = i0))
    linarith
  have hIdealEq : (idealKeyProduct (point ()) 2).mass (fun i => i = i0) =
      (1 / (Fintype.card Key : ℚ)) * (1 / (Fintype.card Key : ℚ)) := by
    have hUnf : idealKeyProduct (point ()) 2 =
        ManySpend.FiniteLaw.bind (point ()) (fun b => pushLaw (uniformKeys 2) (fun ks => (b, ks))) := by
      unfold idealKeyProduct; rfl
    rw [hUnf, law_mass_eq_expectation, ManySpend.FiniteLaw.expectation_bind,
      ManySpend.FiniteLaw.expectation_point, expectation_pushLaw]
    have hFn : (fun t : Fin 2 → Key => @ite ℚ (((), t) = i0) (Classical.propDecidable _) (1 : ℚ) 0) =
        (fun t : Fin 2 → Key => @ite ℚ (t = i0.2) (Classical.propDecidable _) (1 : ℚ) 0) := by
      funext t
      have hIff : (((), t) = i0) ↔ (t = i0.2) :=
        ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
      by_cases h : t = i0.2
      · rw [ite_eq_left (hIff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hm => h (hIff.mp hm)), ite_eq_right h]
    rw [hFn, ← law_mass_eq_expectation]
    exact uniformKeys_two_point_mass i0.2
  have hCardGe : (4 : ℚ) ≤ (Fintype.card Key : ℚ) := by
    rw [card_key_q]
    have h248 := AspisE2E.WitnessHardnessN1.two_pow_248_le_two_p8
    have hPow : (8 : ℚ) ≤ (2 : ℚ) ^ 248 := by norm_num
    linarith
  have hCardPos : (0 : ℚ) < (Fintype.card Key : ℚ) := by linarith
  have hDivLe : (1 : ℚ) / (Fintype.card Key : ℚ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hCardPos (by norm_num : (0 : ℚ) < 4)]
    linarith
  have hProdLe : (1 / (Fintype.card Key : ℚ)) * (1 / (Fintype.card Key : ℚ)) ≤ (1 / 4) * (1 / 4) :=
    mul_le_mul hDivLe hDivLe (by positivity) (by norm_num)
  rw [hMassEq, hIdealEq] at hRealGe
  linarith

#print axioms emptyTree12_valid
#print axioms emptyLane12_decode
#print axioms exists_one_leaf_lane
#print axioms s0_v6_sizes
#print axioms s0_v6_vault_init
#print axioms s0_v6_priorMarker_occupied
#print axioms s0_v6_poolTreeStateInv
#print axioms s0_v6_after_fee_poolTreeStateInv
#print axioms poolExecRunner_runtimeFaithful
#print axioms poolExecRunner_agaveExec_nonTerminal
#print axioms poolExecRunner_all_tx_preprocessing
#print axioms poolExecRunner_deposit_commits
#print axioms poolExecRunner_withdrawal_commits
#print axioms processTraceAt7S_rejectedPayload_not_ok
#print axioms poolExecRunner_rejected_rolls_back
#print axioms poolExecRunner_deposit_preserves_vault_init
#print axioms realWalletPhi6_ne_ideal

end AspisE2E.PoolExecWitness
