import nkmodel.Pool8

/-!
# V2-PIN-8 Single-Submission Security Headlines (`Single8`, `single8`, `native_pool8`, `spl_pool8`)

Mirrors `docs/v2-128/closeout7/Single7.lean` for one payment, one submission, and no prior
queries (`n = 1, Q = 0, k = 1`), deriving `L ≤ 1,369` from `ScheduleFitsNK` and `r ≤ L` from
`WalletNK.budget` (`observe_sublist` + `out_len`). Every headline conclusion is proved about
`G.experiment`:

- `soundness : mass G.experiment.law G.experiment.starkFailure < 1 / 2^133` (no grinding);
- `conservation : mass G.experiment.law (chronoFailureNK ...) < 1 / 2^133 + epsP2Coll24Real (external + reserveWork)`;
- `privacy : ZK3.Close G.experiment.observed W.ideal privacyLimitWithSeedNK ∧ privacyLimitWithSeedNK < 2^(-3256/25)`;
- `browserPrivacy`, `redirectExternal`, `redirectFullViewer`, `incomingPrivacy`,
  `outsiderPrivacy`, `fresh`, and `expiry`.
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

/-- One payment, one submission, and no prior queries (`n = 1, Q = 0, k = 1`) for the
V2-PIN-8 split-key Pool experiment. Mirrors `V2.Closeout7.Single`. -/
structure Single8 {I V : Type} {h m r L : ℕ}
    (G : GameNK I V h m 1 r L 1) (W : WalletNK G)
    (spec : VaultCustodySpec G.pool.pid)
    (events : V2.Compose.Sample (SeedsNK 1) h L → List LedgerEvent24)
    (offers : V2.Compose.Sample (SeedsNK 1) h L → Nat → Option (Fin 1))
    (external reserveWork U : ℕ)
    (RA : RedirectAssumptionsNK G)
    (VA : ViewerAssumptionsNK G W) : Prop where
  /-- Full general V2-PIN-8 Pool security result. -/
  pool : PoolResult8 G W spec events offers external reserveWork U RA VA
  /-- STARK soundness error strictly below `2^-133` without grinding. -/
  soundness : mass G.experiment.law G.experiment.starkFailure < 1 / (2 : ℝ) ^ 133
  /-- Chronological UTXO and physical vault conservation failure strictly below
  `2^-133 + epsP2Coll24Real (external + reserveWork)`. -/
  conservation : mass G.experiment.law (chronoFailureNK G.experiment spec events offers) <
    1 / (2 : ℝ) ^ 133 + epsP2Coll24Real (external + reserveWork)
  /-- Wallet transcript privacy strictly below `2^-130.24` (`2^(-3256/25)`). -/
  privacy : V2.ZK3.Close G.experiment.observed W.ideal privacyLimitWithSeedNK ∧
    privacyLimitWithSeedNK < (2 : ℝ) ^ (-(3256 : ℝ) / 25)
  /-- Framed browser-page transcript privacy strictly below `2^-130.24`. -/
  browserPrivacy : ∀ {B : Type}
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B)
    (realBrowser : PMF B),
    realBrowser = WalletNK.browserObserved G frame →
    V2.ZK3.Close realBrowser (W.browserIdeal frame) privacyLimitWithSeedNK
  /-- External-attacker redirect bound with `< 2^-133` STARK soundness term. -/
  redirectExternal : mass G.experiment.law RA.extRedirect <
    1 / (2 : ℝ) ^ 133 + RA.extGuessAdv + RA.extNfCollAdv
  /-- Full-viewer redirect bound with `< 2^-133` STARK soundness term. -/
  redirectFullViewer : mass G.experiment.law RA.fvRedirect <
    1 / (2 : ℝ) ^ 133 + RA.fvNoteCollAdv + RA.fvViewerSpendAdv
  /-- Incoming-viewer privacy with `< 2^-130.24` transcript term. -/
  incomingPrivacy : AdvLe VA.T_inc VA.realInc VA.idealInc
    (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + privacyLimitWithSeedNK)
  /-- Outsider privacy with `< 2^-130.24` transcript term. -/
  outsiderPrivacy : AdvLe VA.T_out (VA.realInc.map VA.proj) (VA.idealInc.map VA.proj)
    (epsPrf (VA.t_hkdf + VA.c_hkdf) VA.m_hkdf + VA.prAdv + privacyLimitWithSeedNK)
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

/-- **Single-submission specialisation (`single8`)**: derives `L ≤ 1,369` from `fits` and
`r ≤ L` from `W.budget`, then sharpens every bound in `PoolResult8` to the single-submission
`< 2^-133` soundness and `< 2^-130.24` privacy thresholds. -/
theorem single8 {I V : Type} {h m r L : ℕ}
    (G : GameNK I V h m 1 r L 1) (W : WalletNK G)
    {spec : VaultCustodySpec G.pool.pid}
    {events : V2.Compose.Sample (SeedsNK 1) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK 1) h L → Nat → Option (Fin 1)}
    {external reserveWork U : ℕ}
    {RA : RedirectAssumptionsNK G}
    {VA : ViewerAssumptionsNK G W}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L 0 1)
    (result : PoolResult8 G W spec events offers external reserveWork U RA VA) :
    Single8 G W spec events offers external reserveWork U RA VA := by
  have hLen : L ≤ 1369 := by
    have hf := (fits (Classical.arbitrary _) (Classical.arbitrary _)).1
    omega
  have hr : r ≤ 1369 := W.budget.trans hLen
  have hErr : (errorNK 0 1 L : ℝ) < 1 / (2 : ℝ) ^ 133 := by
    have hq := errorNK_single hLen
    have hcast : (errorNK 0 1 L : ℝ) < ((V2.Sound.unit133 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [V2.Sound.unit133, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hcast
  have hPrivLe : D_NK 1 r + seedCollisionLossNK ≤ privacyLimitWithSeedNK := privacy_single_nk hr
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

/-- **V2-PIN-8 headline native-SOL single-submission Pool theorem (`native_pool8`)**. -/
theorem native_pool8 {I V : Type} {h m r L : ℕ}
    (G : GameNK I V h m 1 r L 1) (W : WalletNK G)
    (vault : PK)
    {events : V2.Compose.Sample (SeedsNK 1) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK 1) h L → Nat → Option (Fin 1)}
    {external reserveWork U : ℕ}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L 0 1)
    (rt : PoolRuntimeNK G (.native vault))
    (ctx : GenesisOrderedNoteContextNK G (.native vault) events offers external reserveWork)
    (RA : RedirectAssumptionsNK G)
    (VA : ViewerAssumptionsNK G W) :
    Single8 G W (.native vault) events offers external reserveWork U RA VA :=
  single8 G W fits (native_pool8_general G W vault rt ctx RA VA)

/-- **V2-PIN-8 headline legacy-SPL single-submission Pool theorem (`spl_pool8`)**. -/
theorem spl_pool8 {I V : Type} {h m r L : ℕ}
    (G : GameNK I V h m 1 r L 1) (W : WalletNK G)
    (token system incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)
    {events : V2.Compose.Sample (SeedsNK 1) h L → List LedgerEvent24}
    {offers : V2.Compose.Sample (SeedsNK 1) h L → Nat → Option (Fin 1)}
    {external reserveWork U : ℕ}
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L 0 1)
    (rt : PoolRuntimeNK G (.spl token system incinerator sv initial))
    (ctx : GenesisOrderedNoteContextNK G (.spl token system incinerator sv initial)
      events offers external reserveWork)
    (RA : RedirectAssumptionsNK G)
    (VA : ViewerAssumptionsNK G W) :
    Single8 G W (.spl token system incinerator sv initial) events offers external reserveWork U RA VA :=
  single8 G W fits (spl_pool8_general G W token system incinerator sv initial rt ctx RA VA)

#print axioms single8
#print axioms native_pool8
#print axioms spl_pool8
end V2Model.NK.Pool8
