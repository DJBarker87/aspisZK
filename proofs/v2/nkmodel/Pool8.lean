import nkmodel.ChronoNK
import nkmodel.RedirectNK

/-!
# V2-PIN-8 General Pool Security Theorem (`PoolResult8`, `pool8`, `native_pool8_general`, `spl_pool8_general`)

Mirrors `docs/v2-128/closeout7/Pool7.lean` for the split nullifier key (`NKSPLIT` / `V2-PIN-8`)
circuit (`139` copy links, `8,246` masking draws, `3,346` copy degree bound, separate `sk`
and `nk`). Every security conclusion in `PoolResult8` is proved about the concrete split-key
experiment `G.experiment` (not supplied as a caller field):

- **STARK soundness & chronological conservation**: proved via `ChronoNK.by_stage_nk`,
  `GameNK.starkFailure_le_nk`, `StagesNK.missing_nk`, `BookNK.recoverNK` / `runExtractNK`,
  `TablesNK.ordered_sound_nk` (`copy_linksNK`), and `Extract.readRowsNK_valid`.
- **Pool custody, nullifier markers, and clock check**: proved via `ChronoNK.markers_nk`,
  `ChronoNK.physicalCustody_nk`, and `ChronoNK.pool_clock_enforced_nk` reusing the unchanged
  PIN-7 Pool execution proofs (`as2i_genesis_derives_all`, `physical_custody_w24`,
  `Expiry6.process_instruction_asq2_not_expired`).
- **Wallet, browser, incoming-viewer, and outsider privacy**: proved via
  `GameNK.WalletNK.wallet_privacy` (`PrivacyNK.tapes_close_nk` ← `sectionDNK` ← `RankNK`),
  `GameNK.WalletNK.browser_drive_privacy`, `PrivacyNK.D_NK_le_b3`, and
  `ViewerGames.incoming_viewer_privacy_nk` / `outsider_privacy_nk` (with the STARK
  transcript hybrid step discharged by `W.wallet_privacy`).
- **External and full-viewer redirect resistance**: proved via
  `RedirectNK.external_redirect_of_game_nk` and `full_viewer_redirect_of_game_nk` (with the
  STARK soundness term discharged by `GameNK.starkFailure_le_nk`), plus D1 salt uniqueness,
  unique note consumption, and full-viewer spend detection completeness.
-/

noncomputable section
namespace V2Model.NK.Pool8

open Aeneas Aeneas.Std AspisV2Pool
open PMF V2.ZK V2.KeysProof
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds3.WholeDispatch24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds11 V2.Funds12
open V2.Compose V2.Campaign V2.Redirect2 V2.SimSound3 V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.NKModel.Cost V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2Model.NK.KeyTree V2Model.NK.Viewer V2Model.NK.History
open V2Model.NK.Book V2Model.NK.Stages V2Model.NK.Game V2Model.NK.Chrono V2Model.NK.Redirect
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-! ## 1. Named cryptographic assumptions for redirect and viewer games -/

/-- Named, cited cryptographic assumption bounds for the external and full-viewer redirect
games over `G.experiment.law`. The STARK soundness term is NOT taken as a premise here; it
is proved in `RedirectNK.external_redirect_of_game_nk` and `full_viewer_redirect_of_game_nk`
from `GameNK.starkFailure_le_nk`. -/
structure RedirectAssumptionsNK {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) where
  -- External-attacker redirect target and extracted witness
  extRedirect : V2.Compose.Sample (SeedsNK n) h L → Prop
  extTargetNk : V2.Compose.Sample (SeedsNK n) h L → Digest24
  extTargetSalt : V2.Compose.Sample (SeedsNK n) h L → Digest24
  extWitness : V2.Compose.Sample (SeedsNK n) h L → SpendWitnessNK
  extExtract : ∀ s, extRedirect s → ¬ G.experiment.starkFailure s →
    nullifierNK (extWitness s).nk (extWitness s).salt =
      nullifierNK (extTargetNk s) (extTargetSalt s)
  extGuessAdv : ℝ
  extNfCollAdv : ℝ
  /-- Named Poseidon2 nullifier-key recovery bound at extractor work `workNK n r k U`. -/
  extGuessBound :
    mass G.experiment.law (fun s => (extWitness s).nk = extTargetNk s) ≤ extGuessAdv
  /-- Named Poseidon2 `NullifierCR` bound at extractor work `workNK n r k U`. -/
  extNfCollBound :
    mass G.experiment.law
      (fun s => NullifierCollisionNK (extWitness s).nk (extWitness s).salt
        (extTargetNk s) (extTargetSalt s)) ≤ extNfCollAdv
  -- Full-viewer redirect target and extracted witness
  fvRedirect : V2.Compose.Sample (SeedsNK n) h L → Prop
  fvTargetSk : V2.Compose.Sample (SeedsNK n) h L → Digest24
  fvTargetNk : V2.Compose.Sample (SeedsNK n) h L → Digest24
  fvTargetSalt : V2.Compose.Sample (SeedsNK n) h L → Digest24
  fvTargetVal : V2.Compose.Sample (SeedsNK n) h L → ℕ
  fvTargetAsset : V2.Compose.Sample (SeedsNK n) h L → M24
  fvPub : V2.Compose.Sample (SeedsNK n) h L → PublicPayment24
  fvWitness : V2.Compose.Sample (SeedsNK n) h L → SpendWitnessNK
  fvExtract : ∀ s, fvRedirect s → ¬ G.experiment.starkFailure s →
    inputCommitmentNK (fvPub s) (fvWitness s) =
      modelPoseidon24Ops.noteCommitment
        (splitOwner (authDigest (fvTargetSk s)) (fvTargetNk s))
        (fvTargetVal s) (fvTargetAsset s) (fvTargetSalt s)
  fvNoteCollAdv : ℝ
  fvViewerSpendAdv : ℝ
  /-- Named Poseidon2 note-commitment CR bound (`NoteCommitCollisionNK`). -/
  fvNoteCollBound :
    mass G.experiment.law (fun s =>
      History.NoteCommitCollisionNK (fvWitness s).owner (fvWitness s).inputValue.val
        (fvPub s).assetId (fvWitness s).salt
        (splitOwner (authDigest (fvTargetSk s)) (fvTargetNk s))
        (fvTargetVal s) (fvTargetAsset s) (fvTargetSalt s)) ≤ fvNoteCollAdv
  /-- Named full-viewer spend bound (`HkdfPrf` + `Poseidon2WitnessedOwnerCompCR` +
  `Poseidon2AuthPreimageRes`, via `ViewerGames.full_viewer_cannot_spend_real`). -/
  fvViewerSpendBound :
    mass G.experiment.law (fun s =>
      WitnessedOwnerCompCollision (((fvWitness s).sk, (fvWitness s).nk),
        (fvTargetSk s, fvTargetNk s)) ∨
        authDigest (fvWitness s).sk = authDigest (fvTargetSk s)) ≤ fvViewerSpendAdv

/-- Named cryptographic hybrid assumptions (`HkdfPrf` + `SplitNullifierSaltPR`) for
incoming-viewer and outsider privacy around the real NK experiment `G.experiment.observed`.
The STARK transcript hybrid step (`Close hyb2 ideal (D_NK n r + seedCollisionLossNK)`) is
NOT taken as a premise; it is proved directly from `W.wallet_privacy` via `Close.map`! -/
structure ViewerAssumptionsNK {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletNK G) where
  X : Type
  Y : Type
  proj : X → Y
  T_inc : Set (X → PMF Bool)
  T_out : Set (Y → PMF Bool)
  projClosed : ∀ k ∈ T_out, (fun x => k (proj x)) ∈ T_inc
  /-- Deterministic view map extracting the incoming-viewer transcript from the real/ideal
  wallet execution `(keys, campaignOut, poolExecution)`. -/
  viewMap : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → X
  realInc : PMF X
  hyb1Inc : PMF X
  t_hkdf : ℕ
  c_hkdf : ℕ
  m_hkdf : ℕ
  prAdv : ℝ
  /-- Named `HkdfPrf` branch separation hybrid (`realInc` to `hyb1Inc`). -/
  hkdfStep : AdvLe T_inc realInc hyb1Inc (epsPrf (t_hkdf + c_hkdf) m_hkdf)
  /-- Named `SplitNullifierSaltPR` hybrid (`hyb1Inc` to `G.experiment.observed.map viewMap`). -/
  prStep : AdvLe T_inc hyb1Inc (G.experiment.observed.map viewMap) prAdv

/-- Ideal incoming-viewer distribution induced by `W.ideal` under `VA.viewMap`. -/
def ViewerAssumptionsNK.idealInc {I V : Type} {h m n r L k : ℕ}
    {G : GameNK I V h m n r L k} {W : WalletNK G}
    (VA : ViewerAssumptionsNK G W) : PMF VA.X :=
  W.ideal.map VA.viewMap

/-! ## 2. General V2-PIN-8 Pool Result Bundle (`PoolResult8`) -/

/-- General V2-PIN-8 Pool security result over `G : GameNK I V h m n r L k` and
`W : WalletNK G`, mirroring `V2.Closeout7.PoolResult` and extended with split-key viewer
and redirect guarantees. Every field is a proved conclusion about `G.experiment`. -/
structure PoolResult8 {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletNK G)
    (spec : VaultCustodySpec G.pool.pid)
    (events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24)
    (offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k))
    (external reserveWork U : ℕ)
    (RA : RedirectAssumptionsNK G)
    (VA : ViewerAssumptionsNK G W) : Prop where
  /-- All four split-key masking rank minors (`91, 119, 209, 319`; `8,246` draws). -/
  rankMinors :
    (List.filter inactiveBoolNK (List.range 1024)).length = 809 ∧
    (List.filter (fun j => !inactiveBoolNK j) (List.range 1024)).length = 215 ∧
    (List.filter V2.ZK5.Concrete.common (List.range 1024)).length = 220 ∧
    (List.filter (fun j => !V2.ZK5.Concrete.selected j) (List.range 1024)).length = 744 ∧
    ((algebraMap M F).mapMatrix (V2.ZK5.Packed.matrix 91 Certs.Mask.lhs)).rank = 91 ∧
    (V2.ZK5.Packed.matrix 119 Certs.Trace.lhs).rank = 119 ∧
    ((algebraMap M V2.Sound.G).mapMatrix (V2.ZK5.Packed.matrix 209 Certs.Helper.lhs)).rank = 209 ∧
    ((algebraMap M F).mapMatrix (V2.ZK5.Packed.matrix 319 Certs.D.lhs)).rank = 319
  /-- Nullifier marker uniqueness, monotonic retention, and freshness on `G.experiment.run`. -/
  markers : ∀ s,
    ((G.experiment.spends s).map ident).Nodup ∧
    Keeps G.pool.pid (G.experiment.run s).initial (G.experiment.run s).final ∧
    (∀ q ∈ G.experiment.spends s,
      ¬ Spent G.pool.pid (G.experiment.run s).initial (ident q) ∧
        Spent G.pool.pid (G.experiment.run s).final (ident q))
  /-- Physical vault custody on both native SOL and legacy SPL vaults with NK witness extraction. -/
  physicalCustody : ∀ s,
    spec.invariant (G.experiment.run s).final ∧
    cash G.pool.vault (G.experiment.run s).initial + ((G.experiment.run s).events.map incoming).sum ≤
      cash G.pool.vault (G.experiment.run s).final + ((G.experiment.run s).events.map outgoing).sum ∧
    (cash G.pool.vault (G.experiment.run s).final < cash G.pool.vault (G.experiment.run s).initial →
      ∃ q i, 0 < paid q.withdrawal + paid q.fee ∧
        G.experiment.authorised s q i ∧
        (¬ G.experiment.missed s → ∃ w, G.experiment.extracted s i w)) ∧
    ∀ profile release pool domain lane seq live pay,
      AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain lane seq live pay =
      AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain lane seq live
        (Aeneas.Std.Array.to_slice pay)
  /-- Staged byte-oracle STARK soundness (`≤ errorNK Q k L`) and chronological UTXO + vault
  conservation (`≤ errorNK Q k L + epsP2Coll24Real (external + reserveWork)`). -/
  staged : ∀ Q, (∀ s x, ScheduleFitsNK (G.queries s x) L Q k) →
    mass G.experiment.law G.experiment.starkFailure ≤ (errorNK Q k L : ℝ) ∧
    mass G.experiment.law (chronoFailureNK G.experiment spec events offers) ≤
      (errorNK Q k L : ℝ) + epsP2Coll24Real (external + reserveWork)
  /-- Updated XCOST3 byte-oracle extractor work (`+438 * k` over B3). -/
  extractorWork : workNK n r k U = V2.Campaign.work n r k U + 438 * k
  /-- External-attacker redirect resistance on `G.experiment.law` (STARK term proved). -/
  redirectExternal : ∀ Q, (∀ s x, ScheduleFitsNK (G.queries s x) L Q k) →
    mass G.experiment.law RA.extRedirect ≤
      (errorNK Q k L : ℝ) + RA.extGuessAdv + RA.extNfCollAdv
  /-- Full-viewer redirect resistance on `G.experiment.law` (STARK term proved). -/
  redirectFullViewer : ∀ Q, (∀ s x, ScheduleFitsNK (G.queries s x) L Q k) →
    mass G.experiment.law RA.fvRedirect ≤
      (errorNK Q k L : ℝ) + RA.fvNoteCollAdv + RA.fvViewerSpendAdv
  /-- Wallet transcript privacy on `G.experiment.observed` via `sectionDNK` / `tapes_close_nk`,
  together with the proved comparison `D_NK n r ≤ D_B3 n r`. -/
  privacy : (∀ s, (G.experiment.out s).1.Sublist (G.experiment.trace s)) ∧
    V2.ZK3.Close G.experiment.observed W.ideal (D_NK n r + seedCollisionLossNK) ∧
    D_NK n r ≤ D_B3 n r
  /-- Framed browser-page transcript privacy for any framing map and equivalent browser driver. -/
  browserPrivacy : ∀ {B : Type}
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B)
    (realBrowser : PMF B),
    realBrowser = WalletNK.browserObserved G frame →
    V2.ZK3.Close realBrowser (W.browserIdeal frame) (D_NK n r + seedCollisionLossNK)
  /-- Incoming-viewer privacy (STARK transcript hybrid discharged by `W.wallet_privacy`). -/
  incomingPrivacy :
    AdvLe VA.T_inc VA.realInc VA.idealInc
      (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + (D_NK n r + seedCollisionLossNK))
  /-- Outsider privacy derived from incoming-viewer privacy by projection. -/
  outsiderPrivacy :
    AdvLe VA.T_out (VA.realInc.map VA.proj) (VA.idealInc.map VA.proj)
      (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + (D_NK n r + seedCollisionLossNK))
  /-- Fresh-proof honest acceptance (> 0.9102557) and 8-retry failure (< 4.208e-9) bounds. -/
  fresh : ∀ e : Fin V2.Sound.RO.orderF ≃ F,
    let μ := V2.ZK5.uniformOfFintype V2.ZK5.Honest.Trial.Pool
    let g := V2.ZK5.StrictRank.check e V2.ZK5.Honest.Trial.Domain.node
    9102557 / 10000000 < V2.ZK5.Honest.chance μ (fun i => g i = .inr (some i)) ∧
    V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) < 4208 / 10 ^ 12
  /-- On-chain Pool `Clock` sysvar expiry check on every accepted `ASQ2` instruction. -/
  expiry : ∀ a ix,
    AspisV2Pool.processor.process_instruction G.pool.pid a ix = .ok (.Ok ()) →
    classifyPoolMagic ix = .asq2 →
    V2.Expiry6.NotExpired ix
  /-- D1 salt uniqueness for every valid split-key ledger absent `SaltFamilyCollisionNK`. -/
  d1SaltUnique : ∀ (Ldg : LedgerNK), LedgerValidNK Ldg → ¬ SaltFamilyCollisionNK →
    ∀ o₁ o₂ : NoteOriginNK Ldg, o₁.tag ≠ o₂.tag → o₁.salt ≠ o₂.salt
  /-- Unique note consumption absent `NoteCommitCollisionNK ∨ WitnessedOwnerCompCollision`. -/
  uniqueConsumption : ∀ (Ldg : LedgerNK), LedgerValidNK Ldg → ¬ ConsumptionBreakNK →
    (Ldg.spends.map SpendEntryNK.inputCm).Nodup
  /-- Completeness of full-viewer spend detection without `sk` or change envelopes. -/
  viewerDetection : ∀ (sk0 nk0 salt0 : Digest24) (val0 asset0 : M24)
    (pub : PublicPayment24) (w : SpendWitnessNK),
    SpendRelationNK pub w →
    inputCommitmentNK pub w =
      modelPoseidon24Ops.noteCommitment (splitOwner (authDigest sk0) nk0) val0 asset0 salt0 →
    pub.nullifier = nullifierNK nk0 salt0 ∨
      Viewer.NoteCommitCollisionNK w.owner w.inputValue.val pub.assetId w.salt
        (splitOwner (authDigest sk0) nk0) val0 asset0 salt0 ∨
      WitnessedOwnerCompCollision ((w.sk, w.nk), (sk0, nk0))

/-! ## 3. General Pool Theorems (`pool8`, `native_pool8_general`, `spl_pool8_general`) -/

/-- **General V2-PIN-8 Pool theorem (`pool8`)**: discharges STARK soundness, chronological
UTXO + physical vault conservation, wallet/browser/viewer/outsider privacy, external and
full-viewer redirect resistance, fresh-proof acceptance, and on-chain clock enforcement
directly on `G.experiment`. -/
theorem pool8 {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletNK G)
    {spec : VaultCustodySpec G.pool.pid}
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork U : ℕ}
    (rt : PoolRuntimeNK G spec)
    (ctx : GenesisOrderedNoteContextNK G spec events offers external reserveWork)
    (RA : RedirectAssumptionsNK G)
    (VA : ViewerAssumptionsNK G W) :
    PoolResult8 G W spec events offers external reserveWork U RA VA := by
  have hTranscriptStep :
      V2.ZK3.Close (G.experiment.observed.map VA.viewMap) VA.idealInc
        (D_NK n r + seedCollisionLossNK) :=
    V2.SimSound3.Close.map W.wallet_privacy VA.viewMap
  refine
    { rankMinors := fourMinorsCertifiedNK
      markers := markers_nk G rt
      physicalCustody := physicalCustody_nk G rt
      staged := fun _ fits => by_stage_nk G fits rt ctx
      extractorWork := workNK_eq_b3_plus_overhead n r k U
      redirectExternal := fun _ fits =>
        external_redirect_of_game_nk G fits rt.authorisedOfSpend
          RA.extRedirect RA.extTargetNk RA.extTargetSalt RA.extWitness RA.extExtract
          RA.extGuessBound RA.extNfCollBound
      redirectFullViewer := fun _ fits =>
        full_viewer_redirect_of_game_nk G fits rt.authorisedOfSpend
          RA.fvRedirect RA.fvTargetSk RA.fvTargetNk RA.fvTargetSalt
          RA.fvTargetVal RA.fvTargetAsset RA.fvPub RA.fvWitness RA.fvExtract
          RA.fvNoteCollBound RA.fvViewerSpendBound
      privacy := ⟨W.observe_sublist, W.wallet_privacy, D_NK_le_b3 n r⟩
      browserPrivacy := fun frame realBrowser hEq => W.browser_drive_privacy frame realBrowser hEq
      incomingPrivacy := incoming_viewer_privacy_nk VA.hkdfStep VA.prStep hTranscriptStep
      outsiderPrivacy := outsider_privacy_nk VA.proj VA.projClosed VA.hkdfStep VA.prStep hTranscriptStep
      fresh := fresh_acceptance_nk
      expiry := fun _ _ top magic => pool_clock_enforced_nk top magic
      d1SaltUnique := fun Ldg hv hns o₁ o₂ hne => d1_salt_unique_nk hv hns o₁ o₂ hne
      uniqueConsumption := fun Ldg hv hnb => spent_inputs_nodup_nk hv hnb
      viewerDetection := fun _ _ _ _ _ _ _ hRel hCm => full_viewer_detects_spend hRel hCm }

/-- General V2-PIN-8 native-SOL Pool theorem (`native_pool8_general`). -/
theorem native_pool8_general {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletNK G)
    (vault : PK)
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork U : ℕ}
    (rt : PoolRuntimeNK G (.native vault))
    (ctx : GenesisOrderedNoteContextNK G (.native vault) events offers external reserveWork)
    (RA : RedirectAssumptionsNK G)
    (VA : ViewerAssumptionsNK G W) :
    PoolResult8 G W (.native vault) events offers external reserveWork U RA VA :=
  pool8 G W rt ctx RA VA

/-- General V2-PIN-8 legacy-SPL Pool theorem (`spl_pool8_general`). -/
theorem spl_pool8_general {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletNK G)
    (token system incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork U : ℕ}
    (rt : PoolRuntimeNK G (.spl token system incinerator sv initial))
    (ctx : GenesisOrderedNoteContextNK G (.spl token system incinerator sv initial)
      events offers external reserveWork)
    (RA : RedirectAssumptionsNK G)
    (VA : ViewerAssumptionsNK G W) :
    PoolResult8 G W (.spl token system incinerator sv initial) events offers external reserveWork U RA VA :=
  pool8 G W rt ctx RA VA

#print axioms pool8
#print axioms native_pool8_general
#print axioms spl_pool8_general
end V2Model.NK.Pool8
