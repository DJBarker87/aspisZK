import nkrefine.ProverNK
import nkwallet.join.Wallet7NK

/-!
# V2-PIN-8 Prover and Client R16 Wallet Refinement (`WalletCodeNK`)

Derives V2-PIN-8 wallet transcript privacy and framed browser-page privacy directly from
the translated V2-PIN-8 prover (`AspisV2ProverPin8`, `4c82b27d`) and R16 client
(`AspisV2ClientPin8`, `d9787e0d`) via `V2.NKWallet.Join.Wallet7NK.marginal_nk`, in the
exact field-for-field shape of `V2.Closeout7.Wallet` (`docs/v2-128/closeout7/Pool7.lean`):

- **Zero retained tape-matching or coupling premises**: `KeyTapeMatchingNK`, `T`, `enum`,
  `matching`, and `drive_close_tape` are completely eliminated.
- **Same premise kinds as `Closeout7.Wallet`**: honest R16 split-key inputs (`Inputs8NK`),
  named allocation success (`HonestDeviceAllocations10NK`, never an axiom), durable
  publication (`publicationNK`), and the 3-field recorded wallet execution premise
  (`RealWalletExecutionNK`: query coverage, recorded driver equivalence, and visible-log
  sublist).
- **Derived guarantees**: `budget : r ≤ L` (from `wallet_budget_nk`), `marginal_privacy`
  at `distanceNK n r = D_NK n r + R3.cost 0 (8 * n)`, `wallet_privacy` on
  `G.experiment.observed`, `browser_privacy` / `browser_drive_privacy` for any framing map,
  and `prover_verifier_parity` across `AspisV2ProverPin8`, `AspisV2ClientPin8`, and
  `AspisV2Pin8`.
-/

noncomputable section
namespace V2.NKRefine.WalletCode

open PMF Aeneas Aeneas.Std
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded.Online.Wire
open V2.MultiRho3
open V2.Coupling.NK V2.Coupling.NK.Fourteen V2.Coupling.NK.Fifteen V2.Coupling.NK.Seven
open V2.ClientProof V2.ClientProof.NK V2.ClientProof.Runtime.NK V2.ClientProof.RealHooks.NK
open V2.Compose V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2Model
open V2Model.NK V2Model.NK.Privacy V2Model.NK.Game
open V2.NKWallet.Join.Client7NK V2.NKWallet.Join.Wallet7NK
open V2.NKRefine.ProverNK
open AspisV2Prover.f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

set_option genInjectivity false
set_option genSizeOf false

/-! ## 1. Code-level V2-PIN-8 wallet bundle (`WalletCodeNK`, mirroring `Closeout7.Wallet`) -/

/-- Complete V2-PIN-8 code-level wallet bundle mirroring `V2.Closeout7.Wallet`
(`closeout7/Pool7.lean`) field for field: honest R16 split-key inputs, named device
allocations (`HonestDeviceAllocations10NK`, never an axiom), durable publication, and
recorded wallet execution (`RealWalletExecutionNK`). No `KeyTapeMatchingNK` or
`drive_close_tape` premise is retained. -/
structure WalletCodeNK {I V : Type} {h m n r L k : ℕ} (G : GameNK I V h m n r L k) where
  args : Keys h → I → ArgsNK
  honest : Inputs8NK (payOfNK G) args
  lo : SharedLoPoints
  hi : SharedLoPoints
  io : Store.DurableStorage
  mode : AspisV2Client.f5w24_prover.wallet_driver.Selected
  w : AspisV2Client.f5w24_prover.WorkerScratch24
  extra : Keys h → Finset Exchange.Bytes
  plans : ∀ x, MultiRho3.Randomness (gameTableNK G args honest extra x) n →
    I → RO.Digest → Client.Disk → PMF (Fin 8 → Worker.Plan)
  cb : ∀ x, MultiRho3.Randomness (gameTableNK G args honest extra x) n → CallbacksNK I
  exec : RealWalletExecutionNK G (gameTableNK G args honest extra)
    (fun x z => executionNK (gameOracleNK G args honest extra x z) io mode (args x)
      (stOf (payOfNK G) args honest.toInputsR16NK x)
      (trOf (payOfNK G) args honest.toInputsR16NK x)
      (supplyOf w) (plans x z) (cb x z))
    (fun _ => .failedSeed)
  alloc : HonestDeviceAllocations10NK w lo hi
  published : ∀ x z,
    publicationNK (gameOracleNK G args honest extra x z) mode (supplyOf w) (cb x z)

namespace WalletCodeNK
variable {I V : Type} {h m n r L k : ℕ} {G : GameNK I V h m n r L k}

/-- Ideal simulated joint `(key, campaignOut)` distribution for `GameNK`. -/
def simulated (G : GameNK I V h m n r L k) : PMF (Keys h × Live.CampaignOut I V) :=
  simulatedNK G

/-- Ideal observed `(key, campaignOut, poolExecution)` distribution for `GameNK`,
mirroring `V2.Closeout7.ideal`. -/
def ideal (G : GameNK I V h m n r L k) :
    PMF ((Keys h × Live.CampaignOut I V) × V2.Compose.Execution) :=
  idealNK G

/-- Framed browser-page ideal observation induced by `ideal G` under `frame`. -/
def browserIdeal {B : Type} (G : GameNK I V h m n r L k)
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B) : PMF B :=
  (ideal G).map frame

/-- Every visible oracle log observed in `G.experiment` is a sublist of the full byte trace. -/
theorem observe_sublist (W : WalletCodeNK G) :
    ∀ s, (G.experiment.out s).1.Sublist (G.experiment.trace s) :=
  fun s => W.exec.observe_sublist s.1 s.2.1 (G.experiment.trace s)

/-- Proved request-budget inequality `r ≤ L` derived directly from `W.exec`
(`Wallet7NK.wallet_budget_nk`). -/
theorem budget (W : WalletCodeNK G) : r ≤ L :=
  wallet_budget_nk W.exec

/-- Proved joint `(key, out)` privacy derived directly from the translated V2-PIN-8 prover
(`AspisV2ProverPin8`) and R16 client (`AspisV2ClientPin8`) via `Wallet7NK.marginal_nk`. -/
theorem marginal_privacy (W : WalletCodeNK G) :
    V2.ZK3.Close (G.experiment.law.map fun s => (s.2.1, G.experiment.out s))
      (simulated G) (distanceNK n r) :=
  marginal_nk G W.args W.honest W.extra W.lo W.hi (fun _ => .failedSeed)
    W.io W.mode W.w W.plans W.cb W.exec W.alloc W.published

/-- Proved wallet transcript privacy on `G.experiment.observed` at `distanceNK n r`
(`= D_NK n r + R3.cost 0 (8 * n)`). -/
theorem wallet_privacy (W : WalletCodeNK G) :
    V2.ZK3.Close G.experiment.observed (ideal G) (distanceNK n r) := by
  have hmap := V2.SimSound3.Close.map W.marginal_privacy G.experiment.reveal
  rw [PMF.map_comp] at hmap
  exact hmap

/-- Proved framed browser-page transcript privacy derived from `wallet_privacy` via `Close.map`. -/
theorem browser_privacy (W : WalletCodeNK G) {B : Type}
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B) :
    V2.ZK3.Close (WalletNK.browserObserved G frame) (browserIdeal G frame) (distanceNK n r) :=
  V2.SimSound3.Close.map W.wallet_privacy frame

/-- Framed browser driver privacy: any browser driver distribution equal to
`WalletNK.browserObserved G frame` is within `distanceNK n r` of `browserIdeal G frame`. -/
theorem browser_drive_privacy (W : WalletCodeNK G) {B : Type}
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B)
    (realBrowser : PMF B) (hEq : realBrowser = WalletNK.browserObserved G frame) :
    V2.ZK3.Close realBrowser (browserIdeal G frame) (distanceNK n r) := by
  rw [hEq]
  exact W.browser_privacy frame

/-- Cross-crate parity between the PIN-8 prover, R16 client, and PIN-8 verifier tables,
domain tags, and NKSPLIT rank/draw parameters (`215` active, `809` inactive, `139` copy links,
`8,246` relation-free draws, `151,520,000` internal calls). -/
theorem prover_verifier_parity :
    V2.Refine.bytes AspisV2ProverPin8.f5w24_format.DOMAIN_TAG.val =
      V2.NKRefine.VerifierBlocks.pin8DomainTagBytes ∧
    V2.Refine.bytes AspisV2ClientPin8.f5w24_format.DOMAIN_TAG.val =
      V2.NKRefine.VerifierBlocks.pin8DomainTagBytes ∧
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize ∧
    AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize ∧
    drawsNK = 8246 ∧ V2.ZK3.Pin3.reads drawsNK = 151520000 :=
  ⟨prover8_domain_tag_bytes, client8_domain_tag_bytes,
    pin8_circuit_tables_all_crates_eq.1, pin8_circuit_tables_all_crates_eq.2.1,
    prover8_rank_and_draw_counts.2.2.2.2.1, prover8_rank_and_draw_counts.2.2.2.2.2.1⟩

end WalletCodeNK

#print axioms WalletCodeNK.observe_sublist
#print axioms WalletCodeNK.budget
#print axioms WalletCodeNK.marginal_privacy
#print axioms WalletCodeNK.wallet_privacy
#print axioms WalletCodeNK.browser_privacy
#print axioms WalletCodeNK.browser_drive_privacy
#print axioms WalletCodeNK.prover_verifier_parity

end V2.NKRefine.WalletCode
