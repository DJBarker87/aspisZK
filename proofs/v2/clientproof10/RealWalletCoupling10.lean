import compose.Compose
import ClientTenBound15
import ByteRunEquiv9

noncomputable section
namespace V2.ClientProof.RealWallet10
open PMF Sound Sound.Geom Sound.IOP Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Coupling Coupling.Twelve Coupling.Fourteen Coupling.Fourteen.Adaptive
open Coupling.Fifteen AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof ByteRun9
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual
  v2Geometry V2.Cost2.v2EquivF_comp
  Fifteen.table Fourteen.Adaptive.oracle Twelve.payment
  Runtime.witness Runtime.input Runtime.execution Client.drive
  V2Model.Live.simCampaign

/-! ## Unconditional Real-Wallet Privacy Coupling and Combined Security (`haligned` Removed)

Using `ClientTenBound15.clientTen` (which proves `Ordered.aligned` and `Ordered.discrepancy = 0`
under `R3.FieldOrder.layout`, discharges `TransitionOK` from `PublicPayment.valid`, and proves
all 13 value-only Rust standard-library contracts unconditionally) together with `ByteRunEquiv9`
(lazy `byteRun` = `Fourteen.Adaptive.oracle`):

1. `real_wallet_marginal_close10`: bounds the statistical distance between
   `(E.law.map fun s => (s.2.1, E.out s))` and `Live.simCampaign` directly by
   `privacyLimitWithSeed = 620901 / 10^45 + 1 / 2^211` with zero discrepancy term.
2. `real_wallet_privacy10`: establishes the full `Experiment.privacy` conclusion
   (`Close E.observed E.simulated privacyLimitWithSeed ∧ ... ∧ privacyLimitWithSeed < dy 130`)
   with `E.Coupling` AND `haligned` completely removed.
3. `v2_composed_security_real_wallet`: establishes the full combined theorem `E.Security t`
   (soundness, no-double-spend, conservation, authorisation, redirect resistance, and privacy)
   with `E.Coupling`, `haligned`, `TransitionOK`, and all 13 value-only stdlib contracts removed. -/

/-- Real-wallet execution contract connecting `Experiment`'s lazy `byteRun` interface to
`Client.drive` on `Fourteen.Adaptive.oracle` (identical to `RealWallet9.RealWalletExecution`).

Two restrictions are part of the statement. The left side of `observe_eq_drive` is
`PMF.pure (...)`, so `Client.drive` (and with it the worker scheduling distribution `plans x z`
seen by the client) must be a point mass for every `(x, z)`. And the coin type of `E` is
fixed to `Fin nMax → Digest` by `coins_uniform`, with no auxiliary randomness, so
`ByteRun9.experiment_law_eq_adaptive_oracle_aux` is not used. `Satisfier10` shows that the
structure is inhabited, and states which instance it uses. -/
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
  (honest : ClientProof.HonestInputPrecondition10 (fun x => (E.plan x).family) args Qpriv)
  (extra : Keys h → Finset Bytes)
  (lo hi : SharedLoPoints) (otherOut : Retry5.Output → Wire.Result)
  (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
  (w : AspisV2Client.f5w24_prover.WorkerScratch24)

abbrev payOf := fun x : Keys h => (Experiment.plan E x).family
abbrev recClientOf := fun x : Keys h => V2.SimSound3.record (Experiment.plan E x).client [] []
abbrev trOf := fun x j => Construction.made (args x j) (honest.valid x j)
abbrev stOf := fun x j => Construction.published (args x j) (honest.valid x j)
abbrev validOf := fun x =>
  Runtime.witness (fun j => Construction.made (args x j) (honest.valid x j)) v2Geometry
    ((Experiment.plan E x).family)
    (fun j => Construction.validTrace (Wire.statement ((Experiment.plan E x).family j)).statement v2Geometry
      (args x j) (honest.valid x j)
      (Construction.allFamilies _ (honest.valid x j) _ (honest.fields_match x j) v2Geometry
        (Construction.Auxiliary.families _ (honest.valid x j) _ (honest.fields_match x j) v2Geometry
          (ClientProof.Round.madeBlockEquations (args x j) (honest.valid x j)
            ((Experiment.plan E x).family j) (honest.fields_match x j) (honest.correct_tree x j) v2Geometry)))
      (Construction.includeBalance _ _ (honest.valid x j)
        (Construction.Auxiliary.links _ _ (honest.valid x j)
          (ClientProof.Round.madeBlockLinks (args x j) (honest.valid x j)
            ((Experiment.plan E x).family j) (honest.fields_match x j) (honest.correct_tree x j)))))
abbrev tableOf :=
  Fifteen.table v2EquivF_comp Coupling.R3.FieldOrder.layout v2Geometry
    (payOf E) (validOf E args honest) (recClientOf E) extra
abbrev oracleOf :=
  Fourteen.Adaptive.oracle (tableOf E args honest extra) (n := nMax)
abbrev supplyOf (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) := Workspace.fresh w

/-- Exact marginal distribution equality between `Experiment` (lazy `byteRun`) and `clientTen`
(`Client.drive` on `Fourteen.Adaptive.oracle` under `R3.FieldOrder.layout`), bounding statistical
distance to `Live.simCampaign` by `privacyLimitWithSeed` with zero discrepancy term. -/
theorem real_wallet_marginal_close10
    (plans : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution E (tableOf E args honest extra)
      (fun x z => Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
        (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf E args honest extra x z) mode (supplyOf w) (cb x z)) :
    Close (E.law.map fun s => (s.2.1, E.out s))
      (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build)
      privacyLimitWithSeed := by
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
  have hc10 := clientTen (V2.ZK.uniformOfFintype (Keys h)) v2Geometry
    (payOf E) args honest (recClientOf E) extra lo hi otherOut io mode w plans cb alloc published
  rw [hlaw, hsim]
  exact hc10

/-- Real-wallet privacy theorem with `E.Coupling`, `haligned`, `TransitionOK`, and all 13
value-only Rust standard-library contracts removed. -/
theorem real_wallet_privacy10
    (plans : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution E (tableOf E args honest extra)
      (fun x z => Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
        (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf E args honest extra x z) mode (supplyOf w) (cb x z)) :
    (∀ s, (E.out s).1.Sublist (E.trace s)) ∧
    Close E.observed E.simulated privacyLimitWithSeed ∧
    620900 / 10 ^ 45 < privacyLimitWithSeed ∧
    privacyLimitWithSeed < 620902 / 10 ^ 45 ∧
    privacyLimitWithSeed < dy 130 := by
  have hmarg := real_wallet_marginal_close10 E args honest extra lo hi otherOut io mode w plans cb
    exec alloc published
  exact ⟨fun s => exec.observe_sublist s.1 s.2.1 (E.trace s), E.privacy_of_sim hmarg⟩

/-- Combined V2-PIN-5 security theorem for the real split browser-worker wallet:
derives the full `E.Security t` (soundness, no-double-spend, conservation, authorisation,
redirect resistance, and privacy within `620901 / 10^45 + 1 / 2^211 < dy 130`)
with `E.Coupling`, `haligned`, `TransitionOK`, and all 13 value-only Rust stdlib
contracts completely removed.

AUDITFIX F8. Before: the reduction premise was `A : E.Reduction t` with
`crypto : E.CryptoAssumptionsD1 t`. After: `A : E.SerialReduction t` with `games : E.GamesFor A`.
`Reduction` is `SerialReduction` plus the field `reads` (the whole 20-limb candidate equals
`opening w`), which no instance in the repository satisfies (`SatisfierSpend10.OpensLiteral`).
`SerialReduction` requires only that the candidate's nullifier equals the submission's on a fresh
match (`serialEq`), which is what the redirect argument uses (`redirect_serial_le`). The earlier
statement is the corollary `v2_composed_security_real_wallet_opening`. -/
theorem v2_composed_security_real_wallet {t : ℕ}
    (rt : E.Runtime) (A : E.SerialReduction t) (games : E.GamesFor A)
    (plans : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution E (tableOf E args honest extra)
      (fun x z => Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
        (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf E args honest extra x z) mode (supplyOf w) (cb x z)) :
    E.Security t := by
  have hmarg := real_wallet_marginal_close10 E args honest extra lo hi otherOut io mode w plans cb
    exec alloc published
  exact v2_composed_security_of_sim E rt A games
    (fun s => exec.observe_sublist s.1 s.2.1 (E.trace s)) hmarg

/-- The earlier statement of `v2_composed_security_real_wallet` (premises `E.Reduction t` and
`E.CryptoAssumptionsD1 t`), kept as a corollary. -/
theorem v2_composed_security_real_wallet_opening {t : ℕ}
    (rt : E.Runtime) (A : E.Reduction t) (crypto : E.CryptoAssumptionsD1 t)
    (plans : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf E args honest extra x) nMax → Runtime.Callbacks I)
    (exec : RealWalletExecution E (tableOf E args honest extra)
      (fun x z => Runtime.execution (oracleOf E args honest extra x z) io mode (args x)
        (stOf E args honest x) (trOf E args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf E args honest extra x z) mode (supplyOf w) (cb x z)) :
    E.Security t :=
  v2_composed_security_real_wallet E args honest extra lo hi otherOut io mode w rt (E.ofOpening A)
    ⟨crypto.pre, crypto.prf, crypto.nullifier⟩ plans cb exec alloc published

end RealWallet

#print axioms real_wallet_marginal_close10
#print axioms real_wallet_privacy10
#print axioms v2_composed_security_real_wallet
#print axioms v2_composed_security_real_wallet_opening
end V2.ClientProof.RealWallet10
