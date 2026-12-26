import Game7
noncomputable section
namespace V2.Closeout7
open PMF Sound Sound.Geom Sound.IOP Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Coupling Coupling.Twelve Coupling.Fourteen Coupling.Fourteen.Adaptive
open Coupling.Fifteen AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof ClientProof.ByteRun9 Coupling.Seven
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual
  v2Geometry V2.Cost2.v2EquivF_comp
  Seven.walletTable Fourteen.Adaptive.oracle Twelve.payment
  Runtime.witness Runtime.input Runtime.execution Client.drive
  V2Model.Live.simCampaign

structure RealWalletExecution
    {I V : Type} {h m n r L k : ℕ}
    (G : Game I V h m n r L k)
    (U : Keys h → Finset Bytes)
    (hooks : ∀ x, MultiRho3.Randomness (U x) n → Client.Hooks I)
    (otherOut : Retry5.Output → Wire.Result) : Prop where
  queries_covered : ∀ s x, CoversUser (U x) (G.queries s x) L []
  observe_eq_drive : ∀ x z,
    PMF.pure (G.observe z.2 x (oracleRun (G.queries z.2 x) (Fourteen.Adaptive.oracle U (n := n) x z) L [])) =
      Client.drive (Fourteen.Adaptive.oracle U (n := n) x z) (hooks x z) otherOut
        (V2.SimSound3.record (G.plan x).client [] []) z.2 []
  observe_sublist : ∀ r x log, (G.observe r x log).1.Sublist log

section RealWallet
variable {I V : Type} {h m n r L k : ℕ}
  (G : Game I V h m n r L k)
  (args : Keys h → I → Args)
  (honest : Inputs G.payOf args)
  (extra : Keys h → Finset Bytes)
  (lo hi : SharedLoPoints) (otherOut : Retry5.Output → Wire.Result)
  (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
  (w : AspisV2Client.f5w24_prover.WorkerScratch24)

abbrev trOf := fun x j => Construction.made (args x j) (honest.valid x j)
abbrev stOf := fun x j => Construction.published (args x j) (honest.valid x j)
abbrev validOf := fun x =>
  Runtime.witness (fun j => Construction.made (args x j) (honest.valid x j)) v2Geometry
    ((G.plan x).family)
    (fun j => Construction.validTrace (Wire.statement ((G.plan x).family j)).statement v2Geometry
      (args x j) (honest.valid x j)
      (Construction.allFamilies _ (honest.valid x j) _ (honest.fields_match x j) v2Geometry
        (Construction.Auxiliary.families _ (honest.valid x j) _ (honest.fields_match x j) v2Geometry
          (ClientProof.Round.madeBlockEquations (args x j) (honest.valid x j)
            ((G.plan x).family j) (honest.fields_match x j) (honest.correct_tree x j) v2Geometry)))
      (Construction.includeBalance _ _ (honest.valid x j)
        (Construction.Auxiliary.links _ _ (honest.valid x j)
          (ClientProof.Round.madeBlockLinks (args x j) (honest.valid x j)
            ((G.plan x).family j) (honest.fields_match x j) (honest.correct_tree x j)))))
abbrev tableOf :=
  Seven.walletTable v2EquivF_comp Coupling.R3.FieldOrder.layout v2Geometry
    G.payOf (validOf G args honest) G.recordedClient extra
abbrev oracleOf :=
  Fourteen.Adaptive.oracle (tableOf G args honest extra) (n := n)
abbrev supplyOf (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) := Workspace.fresh w

variable [Nonempty I]

theorem marginal
    (plans : ∀ x, MultiRho3.Randomness (tableOf G args honest extra x) n →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (tableOf G args honest extra x) n → Runtime.Callbacks I)
    (exec : RealWalletExecution G (tableOf G args honest extra)
      (fun x z => Runtime.execution (oracleOf G args honest extra x z) io mode (args x)
        (stOf G args honest x) (trOf G args honest x) (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : ClientProof.HonestDeviceAllocations10 w lo hi)
    (published : ∀ x z,
      ClientProof.DurablePublicationContract (oracleOf G args honest extra x z) mode (supplyOf w) (cb x z)) :
    Close (G.experiment.law.map fun s => (s.2.1, G.experiment.out s))
      G.simulated
      (distance n r) := by
  have hlaw :
      (G.experiment.law.map fun s => (s.2.1, G.experiment.out s)) =
        (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
          (Coupling.coins (tableOf G args honest extra x) n).bind fun z =>
            (Client.drive (oracleOf G args honest extra x z)
              (Runtime.execution (oracleOf G args honest extra x z) io mode (args x)
                (stOf G args honest x) (trOf G args honest x) (supplyOf w) (plans x z) (cb x z))
              otherOut (G.recordedClient x) z.2 []).map fun v => (x, v) := by
    rw [G.eager (tableOf G args honest extra) exec.queries_covered]
    apply congrArg (PMF.bind _)
    funext x
    apply congrArg (PMF.bind _)
    funext z
    rw [← exec.observe_eq_drive x z]
    unfold PMF.map
    rw [PMF.pure_bind]
    rfl
  have hsim := G.simulation_eq
  have hc10 := client7 (V2.ZK.uniformOfFintype (Keys h)) v2Geometry
    G.payOf args honest G.recordedClient extra lo hi otherOut io mode w plans cb alloc published
  rw [hlaw, hsim]
  exact hc10

end RealWallet
#print axioms marginal
end V2.Closeout7
