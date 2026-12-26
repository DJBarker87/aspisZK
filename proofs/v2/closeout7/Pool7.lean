import Fresh7
import Redirect7
import Browser7
import Scope7
import Sound7
import SettlementExpiry6

noncomputable section
namespace V2.Closeout7
open Aeneas Aeneas.Std
open Sound.Geom Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Honest ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Coupling Coupling.Fifteen Coupling.Seven AspisV2Prover f5w24_prover
open ClientProof Complete
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model
open Funds2.RuntimeRows24 Funds5 Funds11 Funds12 Funds.UtxoConservation24 Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000

set_option genInjectivity false
set_option genSizeOf false

variable {I V : Type} [Nonempty I] {h m n r L k : ℕ} (G : Game I V h m n r L k)

/-- The wallet, its input construction and the execution equations on the
same keys, oracle and submitted calls as the pool. -/
structure Wallet where
  args : Keys h → I → Args
  honest : Inputs G.payOf args
  lo : SharedLoPoints
  hi : SharedLoPoints
  io : Store.DurableStorage
  mode : AspisV2Client.f5w24_prover.wallet_driver.Selected
  w : AspisV2Client.f5w24_prover.WorkerScratch24
  extra : Keys h → Finset Exchange.Bytes
  plans : ∀ x, MultiRho3.Randomness (tableOf G args honest extra x) n →
    I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan)
  cb : ∀ x, MultiRho3.Randomness (tableOf G args honest extra x) n → Runtime.Callbacks I
  exec : RealWalletExecution G (tableOf G args honest extra)
    (fun x z => Runtime.execution (oracleOf G args honest extra x z) io mode (args x)
      (stOf G args honest x) (trOf G args honest x) (supplyOf w) (plans x z) (cb x z))
    (fun _ => .failedSeed)
  alloc : HonestDeviceAllocations10 w lo hi
  published : ∀ x z,
    DurablePublicationContract (oracleOf G args honest extra x z) mode (supplyOf w) (cb x z)

def ideal := G.simulated.map G.experiment.reveal

structure PoolResult (W : Wallet G) (spec : VaultCustodySpec G.pool.pid)
    (cpi : CpiMap (Seeds n) h L) (events : Compose.Sample (Seeds n) h L → List LedgerEvent24)
    (offers : Compose.Sample (Seeds n) h L → Nat → Option (Fin k)) (external reserveWork U : ℕ) : Prop where
  funds : TheoremA5Result G.experiment spec events offers external reserveWork
  staged : ∀ Q, (∀ s x, ScheduleFits (G.queries s x) L Q k) →
    mass G.experiment.law G.experiment.starkFailure ≤ (error Q k L : ℝ) ∧
    mass G.experiment.law (chronoFailure G.experiment spec events offers) ≤
      (error Q k L : ℝ) + epsP2Coll24Real (external + reserveWork)
  resistance : mass G.experiment.law (redirectOn G.experiment cpi) ≤
    distance n r + tapeLoss n r + 2 * level (Campaign.work n r k U)
  privacy : (∀ s, (G.experiment.out s).1.Sublist (G.experiment.trace s)) ∧
    Close G.experiment.observed (ideal G) (distance n r)
  page : Wrap4.PagePrivacy7 n r (V2.ZK.uniformOfFintype (Keys h)) G.payOf
    W.args W.honest W.io W.mode W.w
  fresh : FreshForKey G W.args W.honest W.lo W.hi
  expiry : ∀ a ix, AspisV2Pool.processor.process_instruction G.pool.pid a ix = .ok (.Ok ()) →
    Funds3.WholeDispatch24.classifyPoolMagic ix = .asq2 → Expiry6.NotExpired ix

variable (W : Wallet G) {lmeter : LedgerMeter} {masterKey : PK}
    {events : Compose.Sample (Seeds n) h L → List LedgerEvent24}
    {offers : Compose.Sample (Seeds n) h L → Nat → Option (Fin k)}
    {external reserveWork U : ℕ} {meter : Meter h m k (Live.Tape n r)}
    (paid : accounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter)

include paid pre cr

theorem pool7 {spec : VaultCustodySpec G.pool.pid}
    (rt : GenesisExecutedVisibleRuntime G.ledger spec)
    (ctx : GenesisOrderedNoteContext lmeter G.experiment spec masterKey events offers external reserveWork) :
    PoolResult G W spec rt.cpi events offers external reserveWork U := by
  have cmp := marginal G W.args W.honest W.extra W.lo W.hi (fun _ => .failedSeed)
    W.io W.mode W.w W.plans W.cb W.exec W.alloc W.published
  have asks : ∀ s, (G.experiment.out s).1.Sublist (G.experiment.trace s) :=
    fun s => W.exec.observe_sublist s.1 s.2.1 (G.experiment.trace s)
  have priv := SimSound3.Close.map cmp G.experiment.reveal
  rw [PMF.map_comp] at priv
  have trace := rt.toGenesisExecutedTraceRuntime asks
  exact ⟨v2_theoremA5_pin5 G.ledger trace ctx,
    fun _ fits => by_stage G trace ctx fits,
    redirect_of_wallet G rt.toExecutedVisibleRuntime cmp paid pre cr,
    ⟨asks, priv⟩,
    Wrap4.browser_privacy7 n r (V2.ZK.uniformOfFintype (Keys h)) G.payOf
      W.args W.honest W.lo W.hi W.io W.mode W.w W.alloc,
    fresh_bound G W.args W.honest W.lo W.hi (arithAlloc_of_alloc10 W.alloc) rt.alloc,
    fun _ _ => Expiry6.process_instruction_asq2_not_expired⟩

theorem native_pool7_general (vault : PK)
    (rt : GenesisExecutedVisibleRuntime G.ledger (.native vault))
    (ctx : GenesisOrderedNoteContext lmeter G.experiment (.native vault)
      masterKey events offers external reserveWork) :
    PoolResult G W (.native vault) rt.cpi events offers external reserveWork U :=
  pool7 G W paid pre cr rt ctx

theorem spl_pool7_general (token system incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)
    (rt : GenesisExecutedVisibleRuntime G.ledger (.spl token system incinerator sv initial))
    (ctx : GenesisOrderedNoteContext lmeter G.experiment (.spl token system incinerator sv initial)
      masterKey events offers external reserveWork) :
    PoolResult G W (.spl token system incinerator sv initial) rt.cpi events offers external reserveWork U :=
  pool7 G W paid pre cr rt ctx

#print axioms pool7
#print axioms native_pool7_general
#print axioms spl_pool7_general
end V2.Closeout7
