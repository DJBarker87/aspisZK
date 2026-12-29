import nkrefine.PoolCodeNK
import nkmodel.Single8

/-!
# V2-PIN-8 Code-Level Headline Theorems (`pool8_code`, `single8_code`, `native_pool8_code`, `spl_pool8_code`)

Connects the merged split-key model proofs (`nkmodel`: `GameNK`, `ChronoNK`, `Pool8`,
`Single8`, `PrivacyNK`, `KeyTreeNK`, `ViewerGames`, `RedirectNK`) to all four pinned
V2-PIN-8 translated crates (`AspisV2Pin8` `a99cc563`, `AspisV2ProverPin8` `4c82b27d`,
`AspisV2ClientPin8` `d9787e0d`, and the unchanged `AspisV2Pool` `25c09b9f`), in the
exact shape of `closeout7/Pool7.lean` and `closeout7/Single7.lean`:

- **`pool8_code`**, **`native_pool8_general_code`**, **`spl_pool8_general_code`**:
  general `n, r, L, k, Q` security results from `WalletCodeNK G` and `PoolCodeRuntimeNK G spec`.
- **`single8_code`**, **`native_pool8_code`**, **`spl_pool8_code`**:
  single-submission (`n = 1, Q = 0, k = 1`, `L ≤ 1,369`, `r ≤ 1,369`) headline results
  proving STARK soundness `< 2^-133` without grinding, chronological UTXO + physical
  vault conservation `< 2^-133 + epsP2Coll24Real (external + reserveWork)`, wallet and
  framed browser transcript privacy `< 2^(-3256/25) = 2^-130.24` (derived directly from
  the translated V2-PIN-8 prover and R16 client via `Wallet7NK.marginal_nk`, without
  retaining `KeyTapeMatchingNK` or `drive_close_tape`), incoming-viewer and
  outsider privacy, external and full-viewer redirect resistance, fresh honest acceptance
  `> 0.9102557` / 8-retry failure `< 4.208e-9`, on-chain `Clock` sysvar expiry checks,
  D1 salt uniqueness, unique note consumption, full-viewer spend detection completeness,
  cross-crate binding parity (`AspisV2Pin8.binding_24 = AspisV2Pool.binding_24`),
  prover–verifier constant/mask parity, and R16 key-tree refinement.

Every `#print axioms` output stays strictly within the 86-name PIN-6 baseline.
-/

noncomputable section
namespace V2.NKRefine.Closeout8

open Aeneas Aeneas.Std AspisV2Pool
open PMF V2.ZK V2.KeysProof
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24 V2.Funds11.Poseidon24Ref
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds3.WholeDispatch24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds11 V2.Funds12
open V2.Compose V2.Campaign V2.Redirect2 V2.SimSound3 V2.Sound V2.Sound.IOP
open V2.NKModel.Cost V2Model V2Model.B3 V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2Model.NK.KeyTree V2Model.NK.Viewer V2Model.NK.History
open V2Model.NK.Book V2Model.NK.Stages V2Model.NK.Game V2Model.NK.Chrono
open V2Model.NK.Redirect V2Model.NK.Pool8
open V2.NKRefine.KeyTree V2.NKRefine.ProverNK V2.NKRefine.WalletCode
open V2.NKRefine.Verifier V2.NKRefine.PoolCode
open V2.Coupling.NK.Seven
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-! ## 1. Code-level redirect assumptions -/

/-- Named, cited cryptographic assumption bounds for the external and full-viewer redirect
games over `G.experiment.law`, conditioned on `¬ codeStarkFailure G s` (discharged by
`PoolCodeNK.starkFailure_code_le`). Mirrors `Pool8.RedirectAssumptionsNK`. -/
structure RedirectAssumptionsCodeNK {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) where
  extRedirect : V2.Compose.Sample (SeedsNK n) h L → Prop
  extTargetNk : V2.Compose.Sample (SeedsNK n) h L → Digest24
  extTargetSalt : V2.Compose.Sample (SeedsNK n) h L → Digest24
  extWitness : V2.Compose.Sample (SeedsNK n) h L → SpendWitnessNK
  extExtract : ∀ s, extRedirect s → ¬ codeStarkFailure G s →
    nullifierNK (extWitness s).nk (extWitness s).salt =
      nullifierNK (extTargetNk s) (extTargetSalt s)
  extGuessAdv : ℝ
  extNfCollAdv : ℝ
  extGuessBound :
    mass G.experiment.law (fun s => (extWitness s).nk = extTargetNk s) ≤ extGuessAdv
  extNfCollBound :
    mass G.experiment.law
      (fun s => NullifierCollisionNK (extWitness s).nk (extWitness s).salt
        (extTargetNk s) (extTargetSalt s)) ≤ extNfCollAdv
  fvRedirect : V2.Compose.Sample (SeedsNK n) h L → Prop
  fvTargetSk : V2.Compose.Sample (SeedsNK n) h L → Digest24
  fvTargetNk : V2.Compose.Sample (SeedsNK n) h L → Digest24
  fvTargetSalt : V2.Compose.Sample (SeedsNK n) h L → Digest24
  fvTargetVal : V2.Compose.Sample (SeedsNK n) h L → ℕ
  fvTargetAsset : V2.Compose.Sample (SeedsNK n) h L → M24
  fvPub : V2.Compose.Sample (SeedsNK n) h L → PublicPayment24
  fvWitness : V2.Compose.Sample (SeedsNK n) h L → SpendWitnessNK
  fvExtract : ∀ s, fvRedirect s → ¬ codeStarkFailure G s →
    inputCommitmentNK (fvPub s) (fvWitness s) =
      modelPoseidon24Ops.noteCommitment
        (splitOwner (authDigest (fvTargetSk s)) (fvTargetNk s))
        (fvTargetVal s) (fvTargetAsset s) (fvTargetSalt s)
  fvNoteCollAdv : ℝ
  fvViewerSpendAdv : ℝ
  fvNoteCollBound :
    mass G.experiment.law (fun s =>
      History.NoteCommitCollisionNK (fvWitness s).owner (fvWitness s).inputValue.val
        (fvPub s).assetId (fvWitness s).salt
        (splitOwner (authDigest (fvTargetSk s)) (fvTargetNk s))
        (fvTargetVal s) (fvTargetAsset s) (fvTargetSalt s)) ≤ fvNoteCollAdv
  fvViewerSpendBound :
    mass G.experiment.law (fun s =>
      WitnessedOwnerCompCollision (((fvWitness s).sk, (fvWitness s).nk),
        (fvTargetSk s, fvTargetNk s)) ∨
        authDigest (fvWitness s).sk = authDigest (fvTargetSk s)) ≤ fvViewerSpendAdv

/-- Named cryptographic hybrid assumptions (`HkdfPrf` + `SplitNullifierSaltPR`) for
incoming-viewer and outsider privacy around the real NK experiment `G.experiment.observed`.
The STARK transcript hybrid step (`Close (G.experiment.observed.map viewMap) idealInc
(distanceNK n r)`) is proved directly from `W.wallet_privacy` via `Close.map`. -/
structure ViewerAssumptionsCodeNK {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) where
  X : Type
  Y : Type
  proj : X → Y
  T_inc : Set (X → PMF Bool)
  T_out : Set (Y → PMF Bool)
  projClosed : ∀ k ∈ T_out, (fun x => k (proj x)) ∈ T_inc
  viewMap : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → X
  realInc : PMF X
  hyb1Inc : PMF X
  t_hkdf : ℕ
  c_hkdf : ℕ
  m_hkdf : ℕ
  prAdv : ℝ
  hkdfStep : AdvLe T_inc realInc hyb1Inc (epsPrf (t_hkdf + c_hkdf) m_hkdf)
  prStep : AdvLe T_inc hyb1Inc (G.experiment.observed.map viewMap) prAdv

/-- Ideal incoming-viewer distribution induced by `WalletCodeNK.ideal G` under `VA.viewMap`. -/
def ViewerAssumptionsCodeNK.idealInc {I V : Type} {h m n r L k : ℕ}
    {G : GameNK I V h m n r L k} (VA : ViewerAssumptionsCodeNK G) : PMF VA.X :=
  (WalletCodeNK.ideal G).map VA.viewMap

/-! ## 2. General code-level V2-PIN-8 Pool result bundle (`PoolCodeResult8`) -/

/-- General code-level V2-PIN-8 Pool security result connecting `WalletCodeNK G` and
`PoolCodeRuntimeNK G spec` to every split-key soundness, conservation, custody, privacy,
redirect, expiry, and key-tree guarantee. -/
structure PoolCodeResult8 {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletCodeNK G)
    (spec : VaultCustodySpec G.pool.pid)
    (events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24)
    (offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k))
    (external reserveWork U : ℕ)
    (RA : RedirectAssumptionsCodeNK G)
    (VA : ViewerAssumptionsCodeNK G) : Prop where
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
  /-- Cross-crate prover–client–verifier parity on domain tags, 139 copy links, and NKSPLIT draws. -/
  proverVerifierParity :
    V2.Refine.bytes AspisV2ProverPin8.f5w24_format.DOMAIN_TAG.val =
      V2.NKRefine.VerifierBlocks.pin8DomainTagBytes ∧
    V2.Refine.bytes AspisV2ClientPin8.f5w24_format.DOMAIN_TAG.val =
      V2.NKRefine.VerifierBlocks.pin8DomainTagBytes ∧
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize ∧
    AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize ∧
    drawsNK = 8246 ∧ V2.ZK3.Pin3.reads drawsNK = 151520000
  /-- Translated client R16 Poseidon2-24 key-tree primitives (`ak`, `owner`, `nf`) refine `KeyTreeNK`. -/
  keyTreeRefines :
    (∀ sk : Array U32 10#usize, DigestCanonical sk →
      ∃ ak, AspisV2ClientPin8.aspis_statement.poseidon24.derive_auth_key_24 sk = .ok ak ∧
        DigestCanonical ak ∧ digest24OfArray ak = authDigest (digest24OfArray sk)) ∧
    (∀ ak nk : Array U32 10#usize, DigestCanonical ak → DigestCanonical nk →
      ∃ o, AspisV2ClientPin8.aspis_statement.poseidon24.split_owner ak nk = .ok o ∧
        DigestCanonical o ∧ digest24OfArray o = splitOwner (digest24OfArray ak) (digest24OfArray nk)) ∧
    (∀ nk salt : Array U32 10#usize, DigestCanonical nk → DigestCanonical salt →
      ∃ nfOut, AspisV2ClientPin8.aspis_statement.poseidon24.derive_nullifier_24 nk salt = .ok nfOut ∧
        DigestCanonical nfOut ∧ digest24OfArray nfOut = nullifierNK (digest24OfArray nk) (digest24OfArray salt))
  /-- Nullifier marker uniqueness, monotonic retention, and freshness on `G.experiment.run`. -/
  markers : ∀ s,
    ((G.experiment.spends s).map ident).Nodup ∧
    Keeps G.pool.pid (G.experiment.run s).initial (G.experiment.run s).final ∧
    (∀ q ∈ G.experiment.spends s,
      ¬ Spent G.pool.pid (G.experiment.run s).initial (ident q) ∧
        Spent G.pool.pid (G.experiment.run s).final (ident q))
  /-- Physical vault custody on both native SOL and legacy SPL vaults with PIN-8 verifier
  authorisation, clean-trace NK witness extraction, and `AspisV2Pin8`↔`AspisV2Pool` binding parity. -/
  physicalCustody : ∀ s,
    spec.invariant (G.experiment.run s).final ∧
    cash G.pool.vault (G.experiment.run s).initial + ((G.experiment.run s).events.map incoming).sum ≤
      cash G.pool.vault (G.experiment.run s).final + ((G.experiment.run s).events.map outgoing).sum ∧
    (cash G.pool.vault (G.experiment.run s).final < cash G.pool.vault (G.experiment.run s).initial →
      ∃ q i, 0 < paid q.withdrawal + paid q.fee ∧
        codeAuthorised G s q i ∧
        (¬ G.experiment.missed s → ∃ w, G.experiment.extracted s i w)) ∧
    ∀ profile release pool domain lane seq live pay,
      AspisV2Pin8.r1_pool_adapter_w24.binding_24 profile release pool domain lane seq live pay =
      AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain lane seq live
        (Aeneas.Std.Array.to_slice pay)
  /-- Code-level STARK soundness (`≤ errorNK Q k L`) and chronological UTXO + vault
  conservation (`≤ errorNK Q k L + epsP2Coll24Real (external + reserveWork)`). -/
  staged : ∀ Q, (∀ s x, ScheduleFitsNK (G.queries s x) L Q k) →
    mass G.experiment.law (codeStarkFailure G) ≤ (errorNK Q k L : ℝ) ∧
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
  /-- Wallet transcript privacy on `G.experiment.observed` derived directly from the translated
  V2-PIN-8 prover (`AspisV2ProverPin8`) and R16 client (`AspisV2ClientPin8`) via `Wallet7NK`. -/
  privacy : (∀ s, (G.experiment.out s).1.Sublist (G.experiment.trace s)) ∧
    V2.ZK3.Close G.experiment.observed (WalletCodeNK.ideal G) (distanceNK n r) ∧
    D_NK n r ≤ D_B3 n r
  /-- Framed browser-page transcript privacy for any framing map and equivalent browser driver. -/
  browserPrivacy : ∀ {B : Type}
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B)
    (realBrowser : PMF B),
    realBrowser = WalletNK.browserObserved G frame →
    V2.ZK3.Close realBrowser (WalletCodeNK.browserIdeal G frame) (distanceNK n r)
  /-- Incoming-viewer privacy (STARK transcript hybrid discharged by `W.wallet_privacy`). -/
  incomingPrivacy :
    AdvLe VA.T_inc VA.realInc VA.idealInc
      (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + distanceNK n r)
  /-- Outsider privacy derived from incoming-viewer privacy by projection. -/
  outsiderPrivacy :
    AdvLe VA.T_out (VA.realInc.map VA.proj) (VA.idealInc.map VA.proj)
      (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + distanceNK n r)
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

/-! ## 3. General code-level theorems (`pool8_code`, `native_pool8_general_code`, `spl_pool8_general_code`) -/

/-- **General code-level V2-PIN-8 Pool theorem (`pool8_code`)**. -/
theorem pool8_code {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletCodeNK G)
    {spec : VaultCustodySpec G.pool.pid}
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork U : ℕ}
    (rt : PoolCodeRuntimeNK G spec)
    (ctx : GenesisOrderedNoteContextCodeNK G spec events offers external reserveWork)
    (RA : RedirectAssumptionsCodeNK G)
    (VA : ViewerAssumptionsCodeNK G) :
    PoolCodeResult8 G W spec events offers external reserveWork U RA VA := by
  have hTranscriptStep :
      V2.ZK3.Close (G.experiment.observed.map VA.viewMap) VA.idealInc (distanceNK n r) :=
    V2.SimSound3.Close.map W.wallet_privacy VA.viewMap
  have hInc : AdvLe VA.T_inc VA.realInc VA.idealInc
      (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + distanceNK n r) := by
    have h3' := advLe_of_close VA.T_inc hTranscriptStep
    simpa only [add_assoc] using (VA.hkdfStep.trans VA.prStep).trans h3'
  have hOut : AdvLe VA.T_out (VA.realInc.map VA.proj) (VA.idealInc.map VA.proj)
      (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + distanceNK n r) := by
    intro k hk
    rw [PMF.bind_map, PMF.bind_map]
    exact hInc (k ∘ VA.proj) (VA.projClosed k hk)
  refine
    { rankMinors := fourMinorsCertifiedNK
      proverVerifierParity := WalletCodeNK.prover_verifier_parity
      keyTreeRefines := ⟨derive_auth_key_24_refines, split_owner_refines, derive_nullifier_24_refines⟩
      markers := markers_code G rt
      physicalCustody := physicalCustody_code G W rt
      staged := fun _ fits => by_stage_code G W fits rt ctx
      extractorWork := workNK_eq_b3_plus_overhead n r k U
      redirectExternal := fun Q fits => by
        have hM : ∀ (P : V2.Compose.Sample (SeedsNK n) h L → Prop),
            V2.Campaign.mass G.experiment.law P =
              V2.ZK.yes (G.experiment.law.map fun a => decide (P a)) := fun _ => rfl
        rw [hM]
        exact external_redirect_bound_nk G.experiment.law Q k L
          RA.extRedirect (codeStarkFailure G) RA.extTargetNk RA.extTargetSalt RA.extWitness
          RA.extExtract
          (by simpa [hM] using starkFailure_code_le G W fits rt)
          (by convert RA.extGuessBound using 3; funext a; exact decide_eq_decide.mpr Iff.rfl)
          (by simpa [hM] using RA.extNfCollBound)
      redirectFullViewer := fun Q fits => by
        have hM : ∀ (P : V2.Compose.Sample (SeedsNK n) h L → Prop),
            V2.Campaign.mass G.experiment.law P =
              V2.ZK.yes (G.experiment.law.map fun a => decide (P a)) := fun _ => rfl
        rw [hM]
        exact full_viewer_redirect_bound_nk G.experiment.law Q k L
          RA.fvRedirect (codeStarkFailure G) RA.fvTargetSk RA.fvTargetNk RA.fvTargetSalt
          RA.fvTargetVal RA.fvTargetAsset RA.fvPub RA.fvWitness
          RA.fvExtract
          (by simpa [hM] using starkFailure_code_le G W fits rt)
          (by simpa [hM] using RA.fvNoteCollBound)
          (by simpa [hM] using RA.fvViewerSpendBound)
      privacy := ⟨W.observe_sublist, W.wallet_privacy, D_NK_le_b3 n r⟩
      browserPrivacy := fun frame realBrowser hEq => W.browser_drive_privacy frame realBrowser hEq
      incomingPrivacy := hInc
      outsiderPrivacy := hOut
      fresh := fresh_acceptance_nk
      expiry := fun _ _ top magic => pool_clock_enforced_nk top magic
      d1SaltUnique := fun Ldg hv hns o₁ o₂ hne => d1_salt_unique_nk hv hns o₁ o₂ hne
      uniqueConsumption := fun Ldg hv hnb => spent_inputs_nodup_nk hv hnb
      viewerDetection := fun _ _ _ _ _ _ _ hRel hCm => full_viewer_detects_spend hRel hCm }

/-- General code-level V2-PIN-8 native-SOL Pool theorem (`native_pool8_general_code`). -/
theorem native_pool8_general_code {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletCodeNK G)
    (vault : PK)
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork U : ℕ}
    (rt : PoolCodeRuntimeNK G (.native vault))
    (ctx : GenesisOrderedNoteContextCodeNK G (.native vault) events offers external reserveWork)
    (RA : RedirectAssumptionsCodeNK G)
    (VA : ViewerAssumptionsCodeNK G) :
    PoolCodeResult8 G W (.native vault) events offers external reserveWork U RA VA :=
  pool8_code G W rt ctx RA VA

/-- General code-level V2-PIN-8 legacy-SPL Pool theorem (`spl_pool8_general_code`). -/
theorem spl_pool8_general_code {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k) (W : WalletCodeNK G)
    (token system incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)
    {events : V2.Compose.Sample (SeedsNK n) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK n) h L → Nat → Option (Fin k)}
    {external reserveWork U : ℕ}
    (rt : PoolCodeRuntimeNK G (.spl token system incinerator sv initial))
    (ctx : GenesisOrderedNoteContextCodeNK G (.spl token system incinerator sv initial)
      events offers external reserveWork)
    (RA : RedirectAssumptionsCodeNK G)
    (VA : ViewerAssumptionsCodeNK G) :
    PoolCodeResult8 G W (.spl token system incinerator sv initial) events offers external reserveWork U RA VA :=
  pool8_code G W rt ctx RA VA

/-! ## 4. Single-submission code-level headlines (`Single8Code`, `single8_code`, `native_pool8_code`, `spl_pool8_code`) -/

/-- One payment, one submission, and no prior queries (`n = 1, Q = 0, k = 1`) for the
code-refined V2-PIN-8 split-key Pool experiment. Exact `Single7` / `Single8` shape. -/
structure Single8Code {I V : Type} {h m r L : ℕ}
    (G : GameNK I V h m 1 r L 1) (W : WalletCodeNK G)
    (spec : VaultCustodySpec G.pool.pid)
    (events : V2.Compose.Sample (SeedsNK 1) h L → List LedgerEvent24)
    (offers : V2.Compose.Sample (SeedsNK 1) h L → Nat → Option (Fin 1))
    (external reserveWork U : ℕ)
    (RA : RedirectAssumptionsCodeNK G)
    (VA : ViewerAssumptionsCodeNK G) : Prop where
  pool : PoolCodeResult8 G W spec events offers external reserveWork U RA VA
  soundness : mass G.experiment.law (codeStarkFailure G) < 1 / (2 : ℝ) ^ 133
  conservation : mass G.experiment.law (chronoFailureNK G.experiment spec events offers) <
    1 / (2 : ℝ) ^ 133 + epsP2Coll24Real (external + reserveWork)
  privacy : V2.ZK3.Close G.experiment.observed (WalletCodeNK.ideal G) privacyLimitWithSeedNK ∧
    privacyLimitWithSeedNK < (2 : ℝ) ^ (-(3256 : ℝ) / 25)
  browserPrivacy : ∀ {B : Type}
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B)
    (realBrowser : PMF B),
    realBrowser = WalletNK.browserObserved G frame →
    V2.ZK3.Close realBrowser (WalletCodeNK.browserIdeal G frame) privacyLimitWithSeedNK
  redirectExternal : mass G.experiment.law RA.extRedirect <
    1 / (2 : ℝ) ^ 133 + RA.extGuessAdv + RA.extNfCollAdv
  redirectFullViewer : mass G.experiment.law RA.fvRedirect <
    1 / (2 : ℝ) ^ 133 + RA.fvNoteCollAdv + RA.fvViewerSpendAdv
  incomingPrivacy : AdvLe VA.T_inc VA.realInc VA.idealInc
    (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + privacyLimitWithSeedNK)
  outsiderPrivacy : AdvLe VA.T_out (VA.realInc.map VA.proj) (VA.idealInc.map VA.proj)
    (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + privacyLimitWithSeedNK)
  fresh : ∀ e : Fin V2.Sound.RO.orderF ≃ F,
    let μ := V2.ZK5.uniformOfFintype V2.ZK5.Honest.Trial.Pool
    let g := V2.ZK5.StrictRank.check e V2.ZK5.Honest.Trial.Domain.node
    9102557 / 10000000 < V2.ZK5.Honest.chance μ (fun i => g i = .inr (some i)) ∧
    V2.ZK5.yes (V2.ZK5.retry μ g V2.ZK5.Honest.noPublication 8 []) < 4208 / 10 ^ 12
  expiry : ∀ a ix,
    AspisV2Pool.processor.process_instruction G.pool.pid a ix = .ok (.Ok ()) →
    classifyPoolMagic ix = .asq2 →
    V2.Expiry6.NotExpired ix

/-- **Single-submission specialisation (`single8_code`)**: derives `L ≤ 1,369` from `fits`
and `r ≤ L` from `W.budget`, sharpening every bound to `< 2^-133` soundness and
`< 2^(-3256/25)` (`< 2^-130.24`) privacy. -/
theorem single8_code {I V : Type} {h m r L : ℕ}
    (G : GameNK I V h m 1 r L 1) (W : WalletCodeNK G)
    {spec : VaultCustodySpec G.pool.pid}
    {events : V2.Compose.Sample (SeedsNK 1) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK 1) h L → Nat → Option (Fin 1)}
    {external reserveWork U : ℕ}
    {RA : RedirectAssumptionsCodeNK G}
    {VA : ViewerAssumptionsCodeNK G}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L 0 1)
    (result : PoolCodeResult8 G W spec events offers external reserveWork U RA VA) :
    Single8Code G W spec events offers external reserveWork U RA VA := by
  have hLen : L ≤ 1369 := by
    have hf := (fits (Classical.arbitrary _) (Classical.arbitrary _)).1
    omega
  have hr : r ≤ 1369 := W.budget.trans hLen
  have hErr : (errorNK 0 1 L : ℝ) < 1 / (2 : ℝ) ^ 133 := by
    have hq := errorNK_single hLen
    have hcast : (errorNK 0 1 L : ℝ) < ((V2.Sound.unit133 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [V2.Sound.unit133, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hcast
  have hPrivLe : distanceNK 1 r ≤ privacyLimitWithSeedNK := distanceNK_single hr
  obtain ⟨hs, hc⟩ := result.staged 0 fits
  have hExt := result.redirectExternal 0 fits
  have hFv := result.redirectFullViewer 0 fits
  refine
    { pool := result
      soundness := hs.trans_lt hErr
      conservation := by linarith
      privacy := ⟨result.privacy.2.1.mono hPrivLe, privacy_bits_nk⟩
      browserPrivacy := fun frame realBrowser hEq =>
        (result.browserPrivacy frame realBrowser hEq).mono hPrivLe
      redirectExternal := by linarith
      redirectFullViewer := by linarith
      incomingPrivacy := result.incomingPrivacy.mono (by linarith)
      outsiderPrivacy := result.outsiderPrivacy.mono (by linarith)
      fresh := result.fresh
      expiry := result.expiry }

/-- **V2-PIN-8 code-level headline native-SOL single-submission theorem (`native_pool8_code`)**. -/
theorem native_pool8_code {I V : Type} {h m r L : ℕ}
    (G : GameNK I V h m 1 r L 1) (W : WalletCodeNK G)
    (vault : PK)
    {events : V2.Compose.Sample (SeedsNK 1) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK 1) h L → Nat → Option (Fin 1)}
    {external reserveWork U : ℕ}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L 0 1)
    (rt : PoolCodeRuntimeNK G (.native vault))
    (ctx : GenesisOrderedNoteContextCodeNK G (.native vault) events offers external reserveWork)
    (RA : RedirectAssumptionsCodeNK G)
    (VA : ViewerAssumptionsCodeNK G) :
    Single8Code G W (.native vault) events offers external reserveWork U RA VA :=
  single8_code G W fits (native_pool8_general_code G W vault rt ctx RA VA)

/-- **V2-PIN-8 code-level headline legacy-SPL single-submission theorem (`spl_pool8_code`)**. -/
theorem spl_pool8_code {I V : Type} {h m r L : ℕ}
    (G : GameNK I V h m 1 r L 1) (W : WalletCodeNK G)
    (token system incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)
    {events : V2.Compose.Sample (SeedsNK 1) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK 1) h L → Nat → Option (Fin 1)}
    {external reserveWork U : ℕ}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L 0 1)
    (rt : PoolCodeRuntimeNK G (.spl token system incinerator sv initial))
    (ctx : GenesisOrderedNoteContextCodeNK G (.spl token system incinerator sv initial)
      events offers external reserveWork)
    (RA : RedirectAssumptionsCodeNK G)
    (VA : ViewerAssumptionsCodeNK G) :
    Single8Code G W (.spl token system incinerator sv initial) events offers external reserveWork U RA VA :=
  single8_code G W fits (spl_pool8_general_code G W token system incinerator sv initial rt ctx RA VA)

#print axioms pool8_code
#print axioms native_pool8_general_code
#print axioms spl_pool8_general_code
#print axioms single8_code
#print axioms native_pool8_code
#print axioms spl_pool8_code

end V2.NKRefine.Closeout8
