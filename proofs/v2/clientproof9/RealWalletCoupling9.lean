import compose.Compose
import ClientEightBound15
import ByteRunEquiv9
import WireMatch9

noncomputable section
namespace V2.ClientProof.RealWallet9
open PMF Sound Sound.Geom Sound.IOP Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Coupling Coupling.Twelve Coupling.Fourteen Coupling.Fourteen.Adaptive
open Coupling.Fifteen AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof ByteRun9 WireMatch9
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual
  v2Geometry V2.Cost2.v2EquivF_comp
  Fifteen.table Fourteen.Adaptive.oracle Fifteen.discrepancy Twelve.payment
  Runtime.witness Runtime.input Runtime.execution Client.drive
  V2Model.Live.simCampaign

/-! ## Instantiating `E.Coupling.marginal` from `clientEight` and Removing It from Combined Security

This module imports BOTH `compose.Compose` (ported onto the balanced `B12` rank-guard hierarchy)
AND `ClientEightBound15` (`V2.Coupling.Fifteen.clientEight`) in a single Lean environment with
zero duplicate-declaration collisions.

Using `ByteRunEquiv9` (lazy `byteRun` = `Fourteen.Adaptive.oracle`), `WireMatch9` (`discrepancy = 0`
when every live attempt satisfies `Decision15.arithmetic`), and the explicit `1 / 2^211` attempt-seed
collision loss in `Experiment.privacy` (`privacyLimitWithSeed = 620901 / 10^45 + 1 / 2^211 < dy 130`):
1. `real_wallet_marginal_close`: equates `(E.law.map fun s => (s.2.1, E.out s))` directly with the
   LHS of `clientEight` and bounds its statistical distance to `Live.simCampaign` by
   `privacyLimitWithSeed + Fifteen.discrepancy ...`.
2. `real_wallet_privacy_with_discrepancy`: transfers directly to `Close E.observed E.simulated`.
3. `real_wallet_privacy_of_aligned`: closes `discrepancy = 0` to establish the full `Experiment.privacy`
   conclusion (`Close E.observed E.simulated privacyLimitWithSeed ∧ ... ∧ privacyLimitWithSeed < dy 130`)
   with `E.Coupling` / `E.Coupling.marginal` completely removed.
4. `v2_composed_security_real_wallet`: establishes the full combined theorem `E.Security t`
   (soundness, no-double-spend, conservation, authorisation, redirect resistance, and privacy)
   with `E.Coupling.marginal` removed from the privacy premises. -/

/-- Real-wallet execution contract connecting `Experiment`'s lazy `byteRun` interface to
`Client.drive` on `Fourteen.Adaptive.oracle`:
- `coins_uniform`: master seeds are drawn uniformly from `Fin nMax → Digest`;
- `queries_covered`: every oracle query issued by `E.queries` lies in the finite table `U x`;
- `observe_eq_drive`: on any eager oracle `Fourteen.Adaptive.oracle U x z`, observing `oracleRun`
  matches `Client.drive`;
- `observe_sublist`: observed client ask-trace is a sublist of the full byte trace. -/
structure RealWalletExecution
    {I V : Type} {h m Q k : ℕ}
    (E : Experiment (Fin nMax → Digest) I V h m Q k)
    (U : Keys h → Finset Bytes)
    (hooks : ∀ x, MultiRho3.Randomness (U x) nMax → Client.Hooks I)
    (otherOut : Retry5.Output → Wire.Result) : Prop where
  coins_uniform : E.coins = V2.ZK3.uniformOfFintype (Fin nMax → Digest)
  queries_covered : ∀ s x, CoversUser (U x) (E.queries s x) Q []
  observe_eq_drive : ∀ x z,
    PMF.pure (E.observe z.2 x (oracleRun (E.queries z.2 x) (Fourteen.Adaptive.oracle U (n := nMax) x z) Q [])) =
      Client.drive (Fourteen.Adaptive.oracle U (n := nMax) x z) (hooks x z) otherOut
        (V2.SimSound3.record (E.plan x).client [] []) z.2 []
  observe_sublist : ∀ r x log, (E.observe r x log).1.Sublist log

section RealWallet
variable {I V : Type} {h m Q k : ℕ}
  (E : Experiment (Fin nMax → Digest) I V h m Q k)
  (args : Keys h → I → Args)
  (honest : ClientProof.HonestInputPrecondition (fun x => (E.plan x).family) args Qpriv)
  (extra : Keys h → Finset Bytes)
  (lo hi : SharedLoPoints) (otherOut : Retry5.Output → Wire.Result)
  (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
  (w : AspisV2Client.f5w24_prover.WorkerScratch24)

private abbrev payOf := fun x : Keys h => (Experiment.plan E x).family
private abbrev recClientOf := fun x : Keys h => V2.SimSound3.record (Experiment.plan E x).client [] []
private abbrev trOf := fun x j => Construction.made (args x j) (honest.valid x j)
private abbrev stOf := fun x j => Construction.published (args x j) (honest.valid x j)
private abbrev validOf := fun x =>
  Runtime.witness (fun j => Construction.made (args x j) (honest.valid x j)) v2Geometry
    ((Experiment.plan E x).family)
    (fun j => Construction.validTrace (paymentStatement ((Experiment.plan E x).family j)) v2Geometry
      (args x j) (honest.valid x j)
      (Construction.allFamilies _ (honest.valid x j) _ (honest.fields_match x j) v2Geometry
        (Construction.Auxiliary.families _ (honest.valid x j) _ (honest.fields_match x j) v2Geometry
          (ClientProof.Round.madeBlockEquations (args x j) (honest.valid x j)
            ((Experiment.plan E x).family j) (honest.fields_match x j) (honest.correct_tree x j) v2Geometry)))
      (Construction.includeBalance _ _ (honest.valid x j)
        (Construction.Auxiliary.links _ _ (honest.valid x j)
          (ClientProof.Round.madeBlockLinks (args x j) (honest.valid x j)
            ((Experiment.plan E x).family j) (honest.fields_match x j) (honest.correct_tree x j)))))
private abbrev rustOf := fun x => Runtime.input (stOf E args honest x) (trOf E args honest x)
private abbrev tableOf :=
  Fifteen.table v2EquivF_comp traceOrder v2Geometry (payOf E) (validOf E args honest) (recClientOf E) extra
private abbrev oracleOf :=
  Fourteen.Adaptive.oracle (tableOf E args honest extra) (n := nMax)
private abbrev supplyOf (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) := Workspace.fresh w

/-- Exact marginal distribution equality between `Experiment` (lazy `byteRun`) and `clientEight`
(`Client.drive` on `Fourteen.Adaptive.oracle`), followed by `clientEight`'s distance bound to
`Live.simCampaign`. -/
theorem real_wallet_marginal_close
    (plans : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution E (tableOf E args honest extra)
      (fun x z => Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
        (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations8 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf E args honest extra x z) mode (supplyOf w) (cb x z)) :
    Close (E.law.map fun s => (s.2.1, E.out s))
      (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build)
      (privacyLimitWithSeed +
        Fifteen.discrepancy v2EquivF_comp (V2.ZK.uniformOfFintype (Keys h)) v2Geometry
          (payOf E) (validOf E args honest) (recClientOf E) extra (rustOf E args honest) lo hi) := by
  have hlaw :
      (E.law.map fun s => (s.2.1, E.out s)) =
        (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
          (Coupling.coins (tableOf E args honest extra x) nMax).bind fun z =>
            (Client.drive (oracleOf E args honest extra x z)
              (Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
                (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
              otherOut (recClientOf E x) z.2 []).map fun v => (x, v) := by
    rw [experiment_law_eq_adaptive_oracle E exec.coins_uniform (tableOf E args honest extra) exec.queries_covered]
    apply congrArg (PMF.bind _)
    funext x
    apply congrArg (PMF.bind _)
    funext z
    rw [← exec.observe_eq_drive x z]
    unfold PMF.map
    rw [PMF.pure_bind]
    rfl
  have hsim := live_simCampaign_eq_fourteen_simulation E
  have hc8 := clientEight v2EquivF_comp (V2.ZK.uniformOfFintype (Keys h)) v2Geometry
    (payOf E) args honest (recClientOf E) extra lo hi otherOut io mode w plans cb alloc published
  rw [hlaw, hsim]
  have hadd :
      (620901 / 10 ^ 45 : ℝ) +
        (1 / 2 ^ 211 + Fifteen.discrepancy v2EquivF_comp (V2.ZK.uniformOfFintype (Keys h)) v2Geometry
          (payOf E) (validOf E args honest) (recClientOf E) extra (rustOf E args honest) lo hi) =
      privacyLimitWithSeed +
        Fifteen.discrepancy v2EquivF_comp (V2.ZK.uniformOfFintype (Keys h)) v2Geometry
          (payOf E) (validOf E args honest) (recClientOf E) extra (rustOf E args honest) lo hi := by
    unfold privacyLimitWithSeed seedCollisionLoss
    ring
  rw [← hadd]
  exact hc8

/-- Unconditional real-wallet privacy bound retaining `discrepancy` explicitly, with
`E.Coupling.marginal` completely removed. -/
theorem real_wallet_privacy_with_discrepancy
    (plans : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution E (tableOf E args honest extra)
      (fun x z => Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
        (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations8 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf E args honest extra x z) mode (supplyOf w) (cb x z)) :
    (∀ s, (E.out s).1.Sublist (E.trace s)) ∧
    Close E.observed E.simulated
      (privacyLimitWithSeed +
        Fifteen.discrepancy v2EquivF_comp (V2.ZK.uniformOfFintype (Keys h)) v2Geometry
          (payOf E) (validOf E args honest) (recClientOf E) extra (rustOf E args honest) lo hi) := by
  refine ⟨fun s => exec.observe_sublist s.1 s.2.1 (E.trace s), ?_⟩
  have hmap := V2.SimSound3.Close.map
    (real_wallet_marginal_close E args honest extra lo hi otherOut io mode w plans cb exec alloc published)
    E.reveal
  rw [PMF.map_comp] at hmap
  exact hmap

/-- Real-wallet privacy bound with `discrepancy = 0` (when every live attempt satisfies
`Decision15.arithmetic`), establishing the full `Experiment.privacy` conclusion
(`privacyLimitWithSeed = 620901 / 10^45 + 1 / 2^211 < dy 130`) without `E.Coupling`. -/
theorem real_wallet_privacy_of_aligned
    (plans : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution E (tableOf E args honest extra)
      (fun x z => Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
        (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations8 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf E args honest extra x z) mode (supplyOf w) (cb x z))
    (haligned : ∀ x z,
      Fourteen.Adaptive.sampled v2EquivF_comp MultiRho3.traceOrder
        (oracleOf E args honest extra x z)
        (requests (payOf E x) (Twelve.payment v2EquivF_comp v2Geometry (payOf E) (validOf E args honest) x))
        (recClientOf E x) z.2 →
      aligned v2EquivF_comp lo hi
        (oracleOf E args honest extra x z)
        (requests (payOf E x) (Twelve.payment v2EquivF_comp v2Geometry (payOf E) (validOf E args honest) x))
        (rustOf E args honest x) (recClientOf E x) z.2) :
    (∀ s, (E.out s).1.Sublist (E.trace s)) ∧
    Close E.observed E.simulated privacyLimitWithSeed ∧
    620900 / 10 ^ 45 < privacyLimitWithSeed ∧
    privacyLimitWithSeed < 620902 / 10 ^ 45 ∧
    privacyLimitWithSeed < dy 130 := by
  have hdisc := discrepancy_eq_zero_of_aligned v2EquivF_comp (V2.ZK.uniformOfFintype (Keys h))
    v2Geometry (payOf E) (validOf E args honest) (recClientOf E) extra (rustOf E args honest) lo hi haligned
  have hmarg := real_wallet_marginal_close E args honest extra lo hi otherOut io mode w plans cb
    exec alloc published
  rw [hdisc, add_zero] at hmarg
  exact ⟨fun s => exec.observe_sublist s.1 s.2.1 (E.trace s), E.privacy_of_sim hmarg⟩

/-- Combined V2-PIN-5 security theorem for the real split browser-worker wallet:
derives the full `E.Security t` (soundness, no-double-spend, conservation, authorisation,
redirect resistance, and privacy within `620901 / 10^45 + 1 / 2^211 < dy 130`)
with `E.Coupling` / `E.Coupling.marginal` REMOVED from the premises and instantiated directly
from `V2.Coupling.Fifteen.clientEight`. -/
theorem v2_composed_security_real_wallet {t : ℕ}
    (rt : E.Runtime) (A : E.Reduction t) (crypto : E.CryptoAssumptionsD1 t)
    (plans : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution E (tableOf E args honest extra)
      (fun x z => Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
        (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations8 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf E args honest extra x z) mode (supplyOf w) (cb x z))
    (haligned : ∀ x z,
      Fourteen.Adaptive.sampled v2EquivF_comp MultiRho3.traceOrder
        (oracleOf E args honest extra x z)
        (requests (payOf E x) (Twelve.payment v2EquivF_comp v2Geometry (payOf E) (validOf E args honest) x))
        (recClientOf E x) z.2 →
      aligned v2EquivF_comp lo hi
        (oracleOf E args honest extra x z)
        (requests (payOf E x) (Twelve.payment v2EquivF_comp v2Geometry (payOf E) (validOf E args honest) x))
        (rustOf E args honest x) (recClientOf E x) z.2) :
    E.Security t := by
  have hdisc := discrepancy_eq_zero_of_aligned v2EquivF_comp (V2.ZK.uniformOfFintype (Keys h))
    v2Geometry (payOf E) (validOf E args honest) (recClientOf E) extra (rustOf E args honest) lo hi haligned
  have hmarg := real_wallet_marginal_close E args honest extra lo hi otherOut io mode w plans cb
    exec alloc published
  rw [hdisc, add_zero] at hmarg
  exact v2_composed_security_of_sim_opening E rt A crypto
    (fun s => exec.observe_sublist s.1 s.2.1 (E.trace s)) hmarg

end RealWallet

#print axioms real_wallet_marginal_close
#print axioms real_wallet_privacy_with_discrepancy
#print axioms real_wallet_privacy_of_aligned
#print axioms v2_composed_security_real_wallet
end V2.ClientProof.RealWallet9
